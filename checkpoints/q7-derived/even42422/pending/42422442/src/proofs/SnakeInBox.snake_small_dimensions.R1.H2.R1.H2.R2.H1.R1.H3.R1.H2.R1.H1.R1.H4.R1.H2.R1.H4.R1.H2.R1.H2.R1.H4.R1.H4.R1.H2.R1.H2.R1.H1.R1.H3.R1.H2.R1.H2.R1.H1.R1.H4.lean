import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s37018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 6493920521460625080328) (lf 57349)) (node (lf 532509) (lf 1080973869248479267) (lf 7305793441184017317910) (lf 532509)) (node (lf 9371810785588483047582) (lf 123155906297886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 891797947766325260) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3391829) (lf 882780302345797640) (lf 1122313)) (node (lf 97318390292621) (lf 8855148807692109463576) (lf 7674638259462424887334) (lf 97318390292621)) (node (lf 57730333745161) (lf 9298059828740921819182) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 1107970730417373204) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288440841) (lf 3506559) (lf 7674638245168773726220) (lf 3288440841)) (node (lf 7583834161) (lf 7896161310237346398232) (lf 1062946277673500720) (lf 7583834161)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202577) (lf 1107976778201088038) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 8560172033800502018062) (lf 118208171532423)) (node (lf 1482905) (lf 131951865233436) (lf 1482905) (lf 1482905)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1130538760359821392) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 3490079) (lf 7674521149379438624776) (lf 1204363)) (node (lf 3557138469) (lf 16913031292) (lf 1107967980296126486) (lf 3557138469)) (node (lf 97926090784102505085681668) (lf 9372080983420424912926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 85221547442188) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3162467) (lf 1098953083654438920) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7527055291976643887128) (lf 8560226090190170095654) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 9371954891426951331886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110016824881924623630630956) (lf 1062934734277804054) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 8560226075896518934540) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 8264852999531353325596) (lf 1062957271447437380) (lf 16308953267)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 1071953478740197424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972893717) (lf 1008913530458210348) (lf 675621316556144660) (lf 5972893717)) (node (lf 1564827) (lf 8264916051025648255006) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 9372081019704308629600) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 1108013062084804712) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9002749773083725561864) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1135030262339436640) (lf 9076590807967389319204) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 9298023798844391161900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1044920335231418382) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3285391) (lf 6124958620587021942796) (lf 112710479093899)) (node (lf 105015240155303) (lf 9297969744653746339864) (lf 7305793455477668479024) (lf 105015240155303)) (node (lf 130305886871749) (lf 139650057355316) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 891802896575283236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 819744752848519196) (lf 7305586271203111387150) (lf 117108525703317)) (node (lf 16443154581) (lf 7084360458003596869660) (lf 1071965570348023878) (lf 16443154581)) (node (lf 103367511432038939215151126) (lf 131954818023496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1062957274601717828) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 1144009973803499566) (lf 8560172037099036901396) (lf 1946329101)) (node (lf 8389107757) (lf 8855247890182446678046) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 882790748243132424) (lf 1826911) (lf 1826911)) (node (lf 1139548160517701820) (lf 138005084897396) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 7674638242969750470664) (lf 1543626759)) (node (lf 15772000427) (lf 85772107743256) (lf 9076734923155465437220) (lf 15772000427)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130500273425743892) (lf 15638257831) (lf 15638257831))) (node (node (lf 86871016292486) (lf 3342711) (lf 675616918509633548) (lf 86871016292486)) (node (lf 3288719405) (lf 7896107267041817853976) (lf 8560226095687728234544) (lf 3288719405)) (node (lf 62128917192781) (lf 7896107283534492270646) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 882796796832153638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 1135014318951071772) (lf 7674593210272011567118) (lf 30238650327059)) (node (lf 12282290327) (lf 8265006121918684200988) (lf 1062977062656868440) (lf 12282290327)) (node (lf 53332287332425) (lf 8855392030659290234956) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549845) (lf 1071965573368102982) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 13087801408) (lf 7305649325995941199894) (lf 999886538786652302)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 8657838169) (lf 1107970729612066824) (lf 8657838169) (lf 8657838169)) (node (lf 70927023841345) (lf 630578723212591112) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 666607517547266056) (lf 286739)) (node (lf 794649) (lf 1008918477656555596) (lf 891795198181949462) (lf 794649)) (node (lf 12953575601) (lf 7896161313535881281566) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 85221547114508) (lf 1990887) (lf 1990887))) (node (node (lf 204809) (lf 3178841) (lf 8707754990291166740488) (lf 204809)) (node (lf 130303739125901) (lf 7084324427007554584600) (lf 8781442903887011250214) (lf 130303739125901)) (node (lf 128107132035271) (lf 8855355985369596788782) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1130494776001740822) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 734173610880778264) (lf 8781442889593360089100) (lf 5436219405)) (node (lf 132503030849709) (lf 9371909843336049639448) (lf 7674737355146901635140) (lf 132503030849709)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 882802294390292528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900690) (lf 783720904101576748) (lf 9076689875064563744782) (lf 7896026205551489900690)) (node (lf 499755) (lf 8265096193911231774748) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 139654889193596) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 129752774836312) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3260711) (lf 8781325793804024987656) (lf 1597587)) (node (lf 125905692565637) (lf 1008922875703066708) (lf 747687704002871332) (lf 125905692565637)) (node (lf 117111747322053) (lf 8855220876281263800364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 738675560569667598) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3211625) (lf 8781695088973470040072) (lf 9597722763)) (node (lf 26941189316623) (lf 8264925054926368129048) (lf 1071947978161979430) (lf 26941189316623)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1098963531296833558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801155093) (lf 1008895936929988632) (lf 1062926485121859596) (lf 46732801155093)) (node (lf 11363464594523139899412) (lf 7084324429206577840156) (lf 8707908145663846449220) (lf 11363464594523139899412)) (node (lf 1098999269653364884) (lf 8855446067257749012544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856721) (lf 1107982275759226928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 1144008874291871788) (lf 8560027921910960783380) (lf 10268893333)) (node (lf 2056371) (lf 7084333437505344225310) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 698136016694919176) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1130534364192292972) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 7231871349203642138632) (lf 10000375941)) (node (lf 2617548809) (lf 1144046257687216240) (lf 882795692824231972) (lf 2617548809)) (node (lf 118210990497927) (lf 112161729380396) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1071941932995690510) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3457393) (lf 7674485122781442850828) (lf 112711552966797)) (node (lf 131403519221903) (lf 7822239225953552613400) (lf 8707746005082144538672) (lf 131403519221903)) (node (lf 114912724033677) (lf 9371900851529957670964) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 936838890701586468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 6125057700878335901710) (lf 117110136348821)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 8781695123058330501190) (lf 30239992635415)) (node (lf 135804116066455) (lf 9298113886230101524552) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1130537660042870852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 954862087988478004) (lf 8560181044298291658772) (lf 846763051944411276)) (node (lf 12953559197) (lf 7379517371482252951582) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 936833943771676680) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 5534653800828964536328) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 8781442887394336833544) (lf 4764917767)) (node (lf 1417261) (lf 8855139800492854706200) (lf 1107975676206186532) (lf 1417261)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 3375485) (lf 738667310608580620) (lf 783713206178758790)) (node (lf 4362477615) (lf 9371846792941266337816) (lf 1044931877553242160) (lf 4362477615)) (node (lf 7583965257) (lf 7896125297933001785398) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 936839992360697894) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546404981246148614) (lf 810737553727979550) (lf 9002758783581515202574) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 7527172387765978988572) (lf 1071986461069115480) (lf 135801968418967)) (node (lf 12691792317210438565912) (lf 9298167931624653324364) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16443416757) (lf 1130538759688732742) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080612377) (lf 1008913531800387648) (lf 8707601875600417259542) (lf 2080612377)) (node (lf 8523341871) (lf 109961766567966) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 698136016963354636) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525345) (lf 7231763262812585050120) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 9002677715489687502856) (lf 1138821)) (node (lf 319523) (lf 1144026466477916236) (lf 1071939182068957206) (lf 319523)) (node (lf 581699) (lf 9371900839435329765406) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1062934733606715404) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3342681) (lf 936823495189987336) (lf 110511187370119)) (node (lf 103915728511117) (lf 7895981166252251250712) (lf 882796792335859750) (lf 103915728511117)) (node (lf 114912455598217) (lf 131953073193006) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1130511268676403222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663601) (lf 819744752580083736) (lf 7305793435686459179020) (lf 663601)) (node (lf 131953275027628) (lf 9298239960631389061144) (lf 8781541999571487998020) (lf 131953275027628)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 936845489918836784) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1071934784022446094) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 8855446047466539712540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 9371954912317672259668) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 138005084799064) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 6493992579054663139336) (lf 1409359877)) (node (lf 1026919682161262724) (lf 1144030864524427348) (lf 7231916400593078714404) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 7084369473998944649260) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130500273023090702) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3178861) (lf 8781713103371979554824) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 6715425574329711493144) (lf 8707908129171172032550) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 112162266251316) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 137998776664086) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237060) (lf 1134996726496591896) (lf 1044912087954685964) (lf 83418980840616371656237060)) (node (lf 12148170917) (lf 7895981168451274506268) (lf 9076861041537218084932) (lf 12148170917)) (node (lf 1761367) (lf 9372026958916594040896) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 891820488761327684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 864786796906020910) (lf 9002758786880050085908) (lf 1269787)) (node (lf 9224227824150015983770) (lf 7822203200455068467230) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 698140414741495816) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 1130538762238869612) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 7046750217) (lf 5829873772398985314328) (lf 891802892078989348) (lf 7046750217)) (node (lf 963880284776317062) (lf 9298077842039919706156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1107970730014720014) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707914) (lf 3277173) (lf 8781289767206029213708) (lf 918828892453707914)) (node (lf 131403384938639) (lf 7379562404179991855128) (lf 891809489148756016) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 9298239976024551850036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834670) (lf 1062939682415673380) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7822230220957885309074) (lf 954852741669879836) (lf 7674584203072756809742) (lf 7822230220957885309074)) (node (lf 11437512784544503578662) (lf 7084369465202851627036) (lf 1098987169320435782) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 9298239987019668127816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724936101522781798484) (lf 138001863671876) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8117414155484147122316) (lf 1144013272338382900) (lf 1107966880113164308) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 7896026205547059920926) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1044920334828765192) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 7231754255613330292744) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 7305793433487435923464) (lf 11208302727)) (node (lf 59926672416781) (lf 6420178589958019465240) (lf 9003056033251550101540) (lf 59926672416781)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 137998642118676) (lf 1908841) (lf 1908841))) (node (node (lf 5435940877) (lf 3473789) (lf 6494001588452941152268) (lf 5435940877)) (node (lf 62126769446959) (lf 8265060162915189489688) (lf 1107982273275953200) (lf 62126769446959)) (node (lf 132506252353741) (lf 123157516910646) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1044926383417786406) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301511) (lf 918823944785068062) (lf 8560081961807954444302) (lf 87421443301511)) (node (lf 12953510069) (lf 112160655638556) (lf 8781713156148537688168) (lf 12953510069)) (node (lf 778333) (lf 117661971955796) (lf 778333) (lf 778333)) (node (lf 69826975162423) (lf 138002668650576) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 253977) (lf 1144019869408149568) (lf 747680010105831446) (lf 253977)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 15101296848) (lf 1130484879725854732) (lf 15101296848) (lf 15101296848)) (node (lf 14167680482238421401696) (lf 8559928836122088685576) (lf 14167680482238421401696) (lf 14167680482238421401696))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 6124994647185017716744) (lf 1138823)) (node (lf 1368227) (lf 15033983072) (lf 1044917585512824854) (lf 1368227)) (node (lf 1728707) (lf 9298167906335885885470) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1098963530625744908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3375457) (lf 936823497874341896) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 9371720692151699734552) (lf 891803991590617126) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 8855392014166615818286) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 85222218203158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 918823944382414872) (lf 891789697939456012) (lf 12013707411)) (node (lf 3691421747) (lf 7084261378811794538524) (lf 8560226106682844512324) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 138551351017536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279995991998988336) (lf 1044931880975925296) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677910025) (lf 13087637548) (lf 1062927585975828494) (lf 1677910025)) (node (lf 1548443) (lf 6420241643651337650206) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 9298167937122211463254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2007273) (lf 1130533264412213352) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 738665111585325064) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144031961552699427) (lf 8560081973902582349860) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 7527136367765052981292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1130512367651176462) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167620109) (lf 3309933) (lf 9076870015751124008968) (lf 5167620109)) (node (lf 91277957943850287122137102) (lf 98966247473176) (lf 9003074048749571244070) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 116560312827956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130494776941264932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 1098955283483230220) (lf 99516339626131)) (node (lf 12685058213) (lf 7084333436405832597532) (lf 8707800060372300988486) (lf 12685058213)) (node (lf 48934106488855) (lf 8855355999663247949896) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367650955440) (lf 107762542116932) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302683) (lf 954870335063883822) (lf 792714906867990548) (lf 1302683)) (node (lf 4094074925) (lf 9371729702649489375262) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 747682759421771784) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 1108016360619688046) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 9076545756577952743432) (lf 1006706695)) (node (lf 7046832137) (lf 6715317487938654404632) (lf 8560226089090658467876) (lf 7046832137)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 738675560972320788) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 3211639) (lf 8707529812508821061644) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 9298023787849274884120) (lf 9002902917461288992816) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 105565330604086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 90170356400164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 9002749776382260445198) (lf 1237015)) (node (lf 12282388647) (lf 7379562406379015110684) (lf 114357799944272) (lf 12282388647)) (node (lf 48934106603593) (lf 131955086458956) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549875) (lf 1044943975603830854) (lf 16980549875) (lf 16980549875))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 9076861015148939018260) (lf 86441664369572064459407374)) (node (lf 9298023808193998979228) (lf 9371765731446508404766) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 1071941932593037320) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 8559919828922833928200) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 7526983234382605828120) (lf 9076861023945032040484) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1130533258775068692) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 401423) (lf 3383707) (lf 8707610877302113878028) (lf 401423)) (node (lf 7583703085) (lf 123155503644696) (lf 9076843016143592292400) (lf 7583703085)) (node (lf 131956429430988) (lf 8855401025763917086774) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 1071947981182058534) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782161559) (lf 13087522846) (lf 792711608333107214) (lf 118209782161559)) (node (lf 1581239) (lf 9298077833243826683932) (lf 9076870070726705397868) (lf 1581239)) (node (lf 614427) (lf 123159664394326) (lf 614427) (lf 614427)) (node (lf 13798700558169410289718) (lf 1130533262801600592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794655) (lf 954873083104755784) (lf 8707655918795945803798) (lf 794655)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 792718755963994124) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 639585922467348488) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7231790284410349322248) (lf 155653)) (node (lf 794653) (lf 1135017068199903304) (lf 8560172038198548529174) (lf 794653)) (node (lf 1581121) (lf 131951999451166) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130512367516958732) (lf 1876163) (lf 1876163))) (node (node (lf 73735) (lf 3424597) (lf 7674737322161552801800) (lf 73735)) (node (lf 130304007577771) (lf 9297870665461944008728) (lf 792724799788285990) (lf 130304007577771)) (node (lf 114912455614661) (lf 9371846805035894243374) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 137998642446356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435924489) (lf 3539327) (lf 792710506137124876) (lf 5435924489)) (node (lf 925745) (lf 8265096191712208519192) (lf 1071953476928258096) (lf 925745)) (node (lf 16309215443) (lf 109964048269376) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202545) (lf 1130538757541249062) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782210711) (lf 1080953531370700830) (lf 7674737325460087685134) (lf 118209782210711)) (node (lf 1581209) (lf 138548935098396) (lf 1581209) (lf 1581209)) (node (lf 2056413) (lf 139653010145376) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 138002668978256) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3195173) (lf 675614716802023432) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 17047249022) (lf 6494001601647080685604) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 137998105575436) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3195235) (lf 1107960283043397640) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 95667712540696) (lf 936839990548758566) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1130533258909286422) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 954852741401444376) (lf 8707800028486463782924) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8855148809891132719132) (lf 1071964470836396100) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 1130534360165761072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945329673) (lf 1080958479508570156) (lf 6125057704176870785044) (lf 48929945329673)) (node (lf 2056383) (lf 8855211861385427648542) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 138002668584987) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 1130538761970434152) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 9076536749378697986056) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 792723702961012772) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1130531059349127182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3309935) (lf 6493893502061884063756) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371756720948718764056) (lf 7674728336952530599984) (lf 97318524477583)) (node (lf 112713566560397) (lf 7896161325630509187124) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 1130512369127571492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136316053) (lf 864780749122306076) (lf 675618015336906766) (lf 117110136316053)) (node (lf 134702322458773) (lf 7379508363183486566428) (lf 1107994367903858758) (lf 134702322458773)) (node (lf 135804116164807) (lf 139651399532616) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 1130533261996294212) (lf 16577880275) (lf 16577880275))) (node (node (lf 4093878293) (lf 819754099167117364) (lf 9076680871163843870740) (lf 4093878293)) (node (lf 8389107741) (lf 9297969747952281223198) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1130511267736879112) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 138005219115126) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 792708307113869320) (lf 2617368583)) (node (lf 11745452171) (lf 7822122132363240767512) (lf 936838891037130788) (lf 11745452171)) (node (lf 48933703852103) (lf 98967723868206) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 882790749048438804) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 3449251) (lf 6125057699778824273932) (lf 95667109314694)) (node (lf 35737416622125) (lf 8265042148516679974936) (lf 8707800048277673082928) (lf 35737416622125)) (node (lf 6510223437) (lf 8265042165009354391606) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 1144003926019784732) (lf 747675609374965774) (lf 47832447049751)) (node (lf 16577388711) (lf 8855301932278463594524) (lf 1071984262045827160) (lf 16577388711)) (node (lf 48933972287513) (lf 9298113888429124780108) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980549813) (lf 1130534361642156102) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 954868685058244672) (lf 7674584207470803320854) (lf 999903581552459926)) (node (lf 8523358271) (lf 8855301933377975222302) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 1130538755527983112) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 6051171642093026263048) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 3457297) (lf 8559955857719852957704) (lf 548883)) (node (lf 6510092313) (lf 1008918479804039244) (lf 936831191771381782) (lf 6510092313)) (node (lf 12953559217) (lf 8265096195010743402526) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 137998105247756) (lf 1892547) (lf 1892547))) (node (node (lf 4899151881) (lf 3211609) (lf 8781541966586139164680) (lf 4899151881)) (node (lf 103915728511141) (lf 7379472332187444281368) (lf 9002803832771928522790) (lf 103915728511141)) (node (lf 114912455614601) (lf 116559910174766) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 792718756635082774) (lf 15906726059) (lf 15906726059))) (node (node (lf 401417) (lf 774708756306296856) (lf 9002803818478277361676) (lf 401417)) (node (lf 132504104607919) (lf 8855446045267516456984) (lf 891820484265033796) (lf 132504104607919)) (node (lf 64327403610181) (lf 8855355995265201438784) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1130511270421233712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026202252887867526) (lf 878297596391964716) (lf 936826793724870670) (lf 7896026202252887867526)) (node (lf 516147) (lf 8855392004271011168284) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 8855401042256591503444) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 138004547862616) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 9076473698983914684424) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 1008922877850550356) (lf 8707610890496253411364) (lf 810742502000967812)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 747682759824424974) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3228009) (lf 9003056017858387312648) (lf 11476770955)) (node (lf 61026184060967) (lf 8855220865286147522584) (lf 1098969576328855590) (lf 61026184060967)) (node (lf 59928551710789) (lf 9371810779537410097204) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 1130537656955863062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 1071933684510818316) (lf 46732801187861)) (node (lf 11363716799950764785700) (lf 7379472334386467536924) (lf 8781695121958818873412) (lf 11363716799950764785700)) (node (lf 1098995421161226388) (lf 9298167925027583557696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856689) (lf 1130538758212337712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893321) (lf 1144021519279570988) (lf 9002749779680795328532) (lf 10268893321)) (node (lf 1400987) (lf 7379481342685233922078) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 1130481580922486792) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 1099008061853302892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 7305658325498614562824) (lf 11074117765)) (node (lf 7046750245) (lf 1144052852273938467) (lf 8707745998485074772004) (lf 7046750245)) (node (lf 127007083520135) (lf 7822338316140471222316) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 1130534357884059662) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3482023) (lf 639588118806249484) (lf 774704907278172292)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 9002893910262034235440) (lf 96218744414351)) (node (lf 130306155323533) (lf 8855446060660679245876) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 1130517866685792292) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283269) (lf 10940022812) (lf 6493992582353198022670) (lf 117110136283269)) (node (lf 34638307581975) (lf 8855247889082935050268) (lf 9076843028238220197958) (lf 34638307581975)) (node (lf 1108007568553951430) (lf 9371900862525073948744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1107993270875504708) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 963869287243235380) (lf 9076689878363098628116) (lf 990878240020267148)) (node (lf 16980123837) (lf 7527091324072197799966) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 1130517864806744072) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227967) (lf 6051162634893771505672) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 9002803816279254106120) (lf 4765048839)) (node (lf 59926403964965) (lf 9297861658262689251352) (lf 90168544133156) (lf 59926403964965)) (node (lf 48933166964745) (lf 7896026214343152943150) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 936833944576983060) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739465) (lf 3391869) (lf 8560027917512914272268) (lf 1006739465)) (node (lf 401455) (lf 112160387203096) (lf 1062946276331159600) (lf 401455)) (node (lf 7584096337) (lf 8265060179407863906358) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374702) (lf 1130517866820010022) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 84023517546408279848181766) (lf 819744752982736926) (lf 747675612059320334) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 109961632350236) (lf 1108015258624950360) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 9371954907919625748556) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9298262528114529304756) (lf 108862054072390) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253981) (lf 1080969474624847936) (lf 9076536757075279380502) (lf 253981)) (node (lf 8523341855) (lf 7896107270340352737310) (lf 8523341855) (lf 8523341855)) (node (lf 15101313244) (lf 1130481581190922252) (lf 15101313244) (lf 15101313244)) (node (lf 70926889525313) (lf 7305550239107557474312) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 9076464691784659927048) (lf 1204357)) (node (lf 352291) (lf 14228676692) (lf 82471962738710) (lf 352291)) (node (lf 1614019) (lf 8265105202209998159902) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130533258238197772) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3391835) (lf 8560226073697495678984) (lf 110511187370117)) (node (lf 130304007577741) (lf 8264916047727113371672) (lf 8707745999584586399782) (lf 130304007577741)) (node (lf 128106595131529) (lf 138550143057966) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 891797948437413910) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457404407816) (lf 864780748853870616) (lf 882782498684698636) (lf 10035389090457404407816)) (node (lf 1080969475564880044) (lf 9372026936926361485336) (lf 9076689904751377694788) (lf 1080969475564880044)) (node (lf 102762974726248130400632900) (lf 117660629778496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084153393) (lf 1130517867491098672) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677910037) (lf 918828892922937388) (lf 1107963581578280974) (lf 1677910037)) (node (lf 1564861) (lf 9298167905236374257692) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 16577896681) (lf 138005219033176) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7231862342004387381256) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1008923977362178134) (lf 7305703376888051138596) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 7527091331768779194412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 882790748645785614) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 9003074032256896827400) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 7084360455804573614104) (lf 9003056034351061729318) (lf 91277957943850287122169894)) (node (lf 59929625468997) (lf 7822338320538517733428) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091597) (lf 747687700647411739) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321931657363) (lf 1135014318682636312) (lf 9076861010750892507148) (lf 86321931657363)) (node (lf 12148170901) (lf 8264916049926136627228) (lf 1107993269063565380) (lf 12148170901)) (node (lf 48934106587159) (lf 9372081002112122585152) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919587504) (lf 1130512371275055172) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 237595) (lf 11678277678) (lf 792714904183635988) (lf 237595)) (node (lf 4362575925) (lf 8264925058224903012382) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 738675560167014408) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 138004548026476) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 8707610875103090622472) (lf 13221798021)) (node (lf 3288637449) (lf 6346382606463792283672) (lf 8560181053094384680996) (lf 3288637449)) (node (lf 1035937878814244998) (lf 9371864818334892130348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 85221681659918) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 5534689831825006821388) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 105563317338136) (lf 8560181059691454447664) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 9372026952319524274228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 1071946881670430756) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230218758660702340) (lf 954870333855924252) (lf 738668410120208398) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 7527091322972686172188) (lf 1107994368575193158) (lf 11437512784544503578646)) (node (lf 1108007568553853078) (lf 9372026963314640552008) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724936101522781667380) (lf 1130517868967493702) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1302559) (lf 864791194952532022) (lf 8707908119275567382548) (lf 1302559)) (node (lf 12684992669) (lf 8264961087021922041886) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130531058946473992) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678942) (lf 7305541231908302716936) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 7674728314962298044424) (lf 13355786375)) (node (lf 59926403915789) (lf 6641539518842936737816) (lf 9076843009546522525732) (lf 59926403915789)) (node (lf 44535120437257) (lf 8855301942174068244526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 1044920335634071572) (lf 7584161865) (lf 7584161865))) (node (node (lf 122889) (lf 3506557) (lf 7674593209172499939340) (lf 122889)) (node (lf 7583703087) (lf 8855355973274968883224) (lf 96765613899824) (lf 7583703087)) (node (lf 132506252353737) (lf 131953610063926) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1130531060959739942) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 918841536971112478) (lf 8707655914397899292686) (lf 100615985504407)) (node (lf 12282405017) (lf 7822338307344378200092) (lf 9076861061328427384936) (lf 12282405017)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1044949473161969744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362330137) (lf 1144021520621748288) (lf 7305703369191469744150) (lf 4362330137)) (node (lf 17114341567) (lf 112160789856286) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 738675560435449868) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 8707502788712033533960) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 6493929528659879837704) (lf 1204359)) (node (lf 1400995) (lf 16107462768) (lf 9076861016248450646038) (lf 1400995)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130537656284774412) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3408225) (lf 1044909887320686600) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 6641611576436974796824) (lf 8560181054193896308774) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 9371900848231422787630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 137998776336406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 8560181039900245147660) (lf 14161191059)) (node (lf 12282405043) (lf 7526983236581629083676) (lf 8707800059272789360708) (lf 12282405043)) (node (lf 134704470319301) (lf 139650862661696) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279994892218925104) (lf 1130531061630828592) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5972893719) (lf 963864884028997667) (lf 6493929535256949604372) (lf 5972893719)) (node (lf 2056381) (lf 7084324430306089467934) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 9371954913417183887446) (lf 1810525) (lf 1810525)) (node (lf 16510779624) (lf 1130534363923857512) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 8560027915313891016712) (lf 2483200005)) (node (lf 127005875364007) (lf 1144031966183538774) (lf 8707655926492527198244) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 105564659515436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 936833944174329870) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 3342701) (lf 1098953084459974664) (lf 5167751181)) (node (lf 97318524510375) (lf 7896017195049270280216) (lf 9076861025044543668262) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 123157382692916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 792723704772952100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 6051198666989325418510) (lf 117108525670547)) (node (lf 12685058197) (lf 95667980976156) (lf 936857582734803014) (lf 12685058197)) (node (lf 65426915254295) (lf 9371864833728054919240) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085497268139327664) (lf 138001863344196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 7305793440084505690132) (lf 1269907)) (node (lf 4094074909) (lf 7084360459103108497438) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1130494775062216712) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 1130538762373087342) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 747672313524437000) (lf 1543577607)) (node (lf 3154485291) (lf 7084252369413516525592) (lf 8707800041680603316260) (lf 3154485291)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 747682760227078164) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3252619) (lf 6051207673089068548108) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 9371810764144247308312) (lf 9076689893756261417008) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 8265006136212335362102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 137999716188196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650343447) (lf 1008913529384468508) (lf 9076536752677232869390) (lf 30238650343447)) (node (lf 12282388631) (lf 7527136358968959959068) (lf 9076843033735778336848) (lf 12282388631)) (node (lf 48934106603545) (lf 138552156323916) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662549) (lf 1130531063107223622) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014031999119) (lf 918841539252813888) (lf 1062930884510711828) (lf 105014031999119)) (node (lf 1564735) (lf 7527136360068471586846) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 1130534357481406472) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 8707493781512778776584) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 8781532959386884407304) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 86871619387416) (lf 1062939680603734052) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 7822320302841473335342) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 1071941933398343700) (lf 15638257865) (lf 15638257865))) (node (node (lf 663567) (lf 3408255) (lf 747674512547692556) (lf 663567)) (node (lf 4362477613) (lf 131951596797976) (lf 1044931879163985968) (lf 4362477613)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 1130534359494672422) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615985488019) (lf 954852741804097566) (lf 7305793436785970806798) (lf 100615985488019)) (node (lf 1499289) (lf 9371864809538799108124) (lf 9076897092324469669996) (lf 1499289)) (node (lf 104576584825608356753915930) (lf 131955757547606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213249465437307715638) (lf 1130534362313244752) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6510092319) (lf 954873085252239432) (lf 9002803823975835500566) (lf 6510092319)) (node (lf 12819226783) (lf 9371864810638310735902) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130500272888872972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 5534689829625983565832) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305577260705321746440) (lf 286725)) (node (lf 6510092317) (lf 13691543628) (lf 882787998927192086) (lf 6510092317)) (node (lf 8657575985) (lf 138549069316126) (lf 8657575985) (lf 8657575985)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131))) (node (node (lf 73733) (lf 3359063) (lf 891787498916200456) (lf 73733)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 8560081975002093977638) (lf 95119232770189)) (node (lf 128106595147973) (lf 112161863598126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 738675561106538518) (lf 1925227) (lf 1925227))) (node (node (lf 401421) (lf 3211649) (lf 8560081960708442816524) (lf 401421)) (node (lf 7583834161) (lf 8855392002071987912728) (lf 1098975074692530224) (lf 7583834161)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 91269868027942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 891790797451083790) (lf 6715326495144419672198)) (node (lf 105565331554456) (lf 139648446742556) (lf 105565331554456) (lf 105565331554456)) (node (lf 1810587) (lf 138554572243056) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 127553751547992) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3326245) (lf 8559964864919107715080) (lf 1597579)) (node (lf 99517413499013) (lf 963886874261880867) (lf 7305658340891777351716) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 95669054717996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 698139315632504846) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3228003) (lf 74775381344264) (lf 2885804043)) (node (lf 1433647) (lf 7822203197156533583896) (lf 1044926379995103270) (lf 1433647)) (node (lf 13758980235) (lf 105565196386356) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 1071941933532561430) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 954870333587488792) (lf 8781587004781436207116) (lf 29139004497941)) (node (lf 1482805) (lf 9297870667660967264284) (lf 1107993268392230980) (lf 1482805)) (node (lf 1098999269653364932) (lf 8265105220901695832128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074417) (lf 1098975076504469552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893705) (lf 1080971124496269356) (lf 6493992585651732906004) (lf 5972893705)) (node (lf 1466539) (lf 9371720695450234617886) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 698134917183275016) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 127553751744616) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 738665114269679624) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1144037461594194016) (lf 7305793448880598712356) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 109962706092076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1062934733740933134) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3375473) (lf 7231763265011608305676) (lf 112710479093893)) (node (lf 131403519221927) (lf 7527091320773662916632) (lf 882802289893998640) (lf 131403519221927)) (node (lf 121510062301381) (lf 8855392017465150701620) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 936838887815544859) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626117) (lf 878307490923020316) (lf 8781325797102559870990) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 108860241805382) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 7896161336625625464904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 1071964473856475204) (lf 16577880243) (lf 16577880243))) (node (node (lf 6241361941) (lf 864790095440904244) (lf 7674737328758622568468) (lf 6241361941)) (node (lf 12953559221) (lf 9371756724247253647390) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 891797947497889800) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 5239505895649074839560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 8560081958509419560968) (lf 4764852231)) (node (lf 15772016811) (lf 7895909108658213191704) (lf 1044925280483475492) (lf 15772016811)) (node (lf 57729796874311) (lf 8264952088618760306734) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1130511268542185492) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988618) (lf 3187075) (lf 6493992581253686394892) (lf 95668115988618)) (node (lf 3288719405) (lf 8855337958876459368472) (lf 9002947953457562779696) (lf 3288719405)) (node (lf 7583965261) (lf 9371846809433940754486) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374758) (lf 891803996086911014) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 84022336846697872777953286) (lf 774708756708950046) (lf 8560036925811680657422) (lf 84022336846697872777953286)) (node (lf 16577388695) (lf 9298023790048298139676) (lf 1108013059601662040) (lf 16577388695)) (node (lf 53332287234073) (lf 8265105227498765598796) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443547861) (lf 1130537660177088582) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 963877535526600768) (lf 738672808166719510) (lf 999903581552459918)) (node (lf 4228309039) (lf 9298023791147809767454) (lf 4228309039) (lf 4228309039)) (node (lf 106390194929471084095537232) (lf 85221279006728) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023743041) (lf 6124958618387998687240) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8707529810309797806088) (lf 77978150488493595035746308)) (node (lf 794689) (lf 1080976073842098252) (lf 936831194455736342) (lf 794689)) (node (lf 106115624304816) (lf 8855392005370522796062) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515))) (node (node (lf 598025) (lf 3277145) (lf 9076689871766028861448) (lf 598025)) (node (lf 97318390243469) (lf 94568200896536) (lf 792724802472640550) (lf 97318390243469)) (node (lf 128106595147913) (lf 117659421818926) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1130500273559961622) (lf 16040943819) (lf 16040943819))) (node (node (lf 663561) (lf 783715955561054232) (lf 9076590794773249785868) (lf 663561)) (node (lf 132504104607917) (lf 9298167903037351002136) (lf 8560181070686570725444) (lf 132504104607917)) (node (lf 48933972254741) (lf 9298077853035035983936) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186161) (lf 891809493645049904) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7896026205551489900678) (lf 810742501865848876) (lf 8560226076996030562318) (lf 7896026205551489900678)) (node (lf 516139) (lf 9298113862040845713436) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9298122900026426048596) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 130852286480472) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3375405) (lf 675614719486377992) (lf 1089541)) (node (lf 1026919682631049378) (lf 1135023665269669972) (lf 9002758795676143108132) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1130494775464869902) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3260777) (lf 9076842994153359736840) (lf 13624254603)) (node (lf 61026184060943) (lf 9297942723055982067736) (lf 1107976775717814310) (lf 61026184060943)) (node (lf 59928820162629) (lf 109963242962996) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1107970730551590934) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980732527781374738436) (lf 1080953530968047640) (lf 76974404599820) (lf 83418980732527781374738436)) (node (lf 11363716799950764785684) (lf 7527046286976412385308) (lf 9076843027138708570180) (lf 11363716799950764785684)) (node (lf 9003002017000365523092) (lf 9371954901322555981888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 96767426166832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876937) (lf 810743601377476654) (lf 738671711339446292) (lf 10268876937)) (node (lf 2056363) (lf 7527055295275178770462) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045)) (node (lf 70926889558125) (lf 1130537662727225452) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7674593206973476683784) (lf 13221601413)) (node (lf 3288653833) (lf 1144052854756982908) (lf 9002893903664964468772) (lf 3288653833)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1098963530759962638) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3178869) (lf 8559928838321111941132) (lf 918820095354028164)) (node (lf 131403384971407) (lf 9297978751853001097240) (lf 882802292578353200) (lf 131403384971407)) (node (lf 130306960629957) (lf 9298167918430513791028) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 90170356072484) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 10469531676) (lf 7231862345302922264590) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 1044943973791891526) (lf 65424633159703)) (node (lf 999917328870719638) (lf 8265105225299742343240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329415253) (lf 1130538759554515012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 990895282651873428) (lf 1008905283517022260) (lf 8707800032884510294036) (lf 990895282651873428)) (node (lf 12685058221) (lf 100066161770526) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 85221278679048) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186634616894) (lf 6124949611188743929864) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9076590792574226530312) (lf 9597689991)) (node (lf 26941055082509) (lf 9371648634557661675544) (lf 8707908128071660404772) (lf 26941055082509)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130517865612050452) (lf 15503777959) (lf 15503777959))) (node (node (lf 122893) (lf 3416479) (lf 8707601870102859120652) (lf 122893)) (node (lf 7583703087) (lf 7822338305145354944536) (lf 1071953475720118320) (lf 7583703087)) (node (lf 123709085556937) (lf 116560447045686) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341934) (lf 91269867700262) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 87421443301523) (lf 864780749256523806) (lf 7674638246268285353998) (lf 87421443301523)) (node (lf 135801968320663) (lf 7822320292945868685340) (lf 129750962896984) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 9298239989218691383372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 138001997889606) (lf 2023543) (lf 2023543))) (node (node (lf 4362330141) (lf 1135012670153392192) (lf 738672810851074070) (lf 4362330141)) (node (lf 12953575607) (lf 8265042151815214858270) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 698139315498287116) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889394241) (lf 7674485120582419595272) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 666607520231620616) (lf 1335429)) (node (lf 417827) (lf 15033720928) (lf 8707908120375079010326) (lf 417827)) (node (lf 1630403) (lf 8855401012569777553438) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1071941932861472780) (lf 1990851) (lf 1990851))) (node (node (lf 83572078723204) (lf 3490139) (lf 8707800026287440527368) (lf 83572078723204)) (node (lf 103915460010125) (lf 8855211858086892765208) (lf 9002893904764476096550) (lf 103915460010125)) (node (lf 128107132035209) (lf 139649654702126) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 1130512368188047382) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675923) (lf 900809545872900120) (lf 8560172032700990390284) (lf 1543675923)) (node (lf 131954281685166) (lf 9372080980121890029592) (lf 891820486949388356) (lf 131954281685166)) (node (lf 102762089264516544363790356) (lf 123158187999296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 96767425839152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 8707908115977032499214) (lf 13745439023113)) (node (lf 1548467) (lf 9371954881531346681884) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 9372026969911710318676) (lf 2056395) (lf 2056395)) (node (lf 2023669) (lf 16845373528) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 7305649318299359805448) (lf 1409392645)) (node (lf 1368103) (lf 1080981571400237142) (lf 7674638258362913259556) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8264961094718503436332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130511268139532302) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3244397) (lf 9076861008551869251592) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 7379508360984463310872) (lf 9076843010646034153510) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 747687708499165220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190675) (lf 1144003925751349272) (lf 1062926486464200716) (lf 99516071190675)) (node (lf 99517816152213) (lf 8855211860285916020764) (lf 936857580050448454) (lf 99517816152213)) (node (lf 52232775720983) (lf 112163608428616) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 936856485035114564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253979) (lf 13087653934) (lf 8560081965106489327636) (lf 253979)) (node (lf 4362575917) (lf 8855220868584682405918) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672121417788) (lf 1099009161364930670) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 8781397851398063046664) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 6420169582758764707864) (lf 9076689887159191650340) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 123156845821996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 698140415546802196) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707908) (lf 3342709) (lf 6493920523659648335884) (lf 918828892453707908)) (node (lf 8781505959783715651750) (lf 8265006119719660945432) (lf 8707755012281399296048) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 1098968479434702884) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230220957683957892) (lf 963856087935901724) (lf 8560027918612425900046) (lf 7822230220957683957892)) (node (lf 11437512780695877238806) (lf 100066027552796) (lf 1044949469739286608) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 116561923440716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 108862053744710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080563215) (lf 1008906383028650038) (lf 9076843000750429503508) (lf 2080563215)) (node (lf 16980091053) (lf 8855256897381701435422) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1062934733338279944) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678910) (lf 7674476113383164837896) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 882780299661443080) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 6715326495137909162008) (lf 1044925282094219300) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 9298023799943902789678) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 1130531059751780372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288457225) (lf 3539325) (lf 747674509863337996) (lf 3288457225)) (node (lf 4362477613) (lf 116558433779736) (lf 8707908134668730171440) (lf 4362477613)) (node (lf 123159329734856) (lf 138550679928886) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084202605) (lf 1062940781927301158) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171548823) (lf 10940039198) (lf 8781442890692871716878) (lf 118208171548823)) (node (lf 1499317) (lf 8265060165114212745244) (lf 1099005861018108008) (lf 1499317)) (node (lf 761883) (lf 131955623329876) (lf 761883) (lf 761883)) (node (lf 13798732086116386390102) (lf 1130531063778312272) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6509813785) (lf 918844288233209928) (lf 792716003695263766) (lf 6509813785)) (node (lf 12819292335) (lf 7896125284738862252062) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 747682759690207244) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 8781289765007005958152) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 7231799291609604079624) (lf 1335431)) (node (lf 1466531) (lf 16107724912) (lf 1062931984022339606) (lf 1466531)) (node (lf 46734412161093) (lf 9298239963929923944478) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1107970729880502284) (lf 7315726437) (lf 7315726437))) (node (node (lf 109961364447366) (lf 3490145) (lf 1062924286098604040) (lf 109961364447366)) (node (lf 8707655931444491223180) (lf 6715398552731947221016) (lf 9076689888258703278118) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 8855446057362144362542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 1044920335768289302) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 10939990040) (lf 9076689873965052117004) (lf 12013723795)) (node (lf 12148170899) (lf 86871887822876) (lf 936856483223175236) (lf 12148170899)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1062946279485440048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 675621313871790100) (lf 48929945346057)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 9298240000213807661152) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 1099005862830047336) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 8707601867903835865096) (lf 4630683653)) (node (lf 819750800901554310) (lf 1080987066810892384) (lf 8781442902787499622436) (lf 819750800901554310)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1130517865209397262) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3162479) (lf 1107960283714732040) (lf 42334217805837)) (node (lf 97318524510351) (lf 8264952076524132401176) (lf 1071947979370119206) (lf 97318524510351)) (node (lf 114912724082885) (lf 131953475846196) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 1130500274499485732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 6051207674188580175886) (lf 86321931657349)) (node (lf 12148056213) (lf 8264925057125391384604) (lf 1044943972181147718) (lf 12148056213)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 1080959579020197934) (lf 7674728321559367811092) (lf 1269899)) (node (lf 8389107765) (lf 98966650126366) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 792718755695558664) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703804) (lf 138004682244206) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 7231916385199915925512) (lf 2617319431)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 8781587017975575740452) (lf 11745468587)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1130494775867523092) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3277175) (lf 6493929530858903093260) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 109961363914776) (lf 891809491833110576) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9298023804341949300790) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 792724804284579878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 738668412804562958) (lf 47830836387863)) (node (lf 12819292327) (lf 105563585773596) (lf 1044949471350030416) (lf 12819292327)) (node (lf 53332287348809) (lf 139651667968076) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662517) (lf 1062958374113345606) (lf 16443662517) (lf 16443662517))) (node (node (lf 122606218043535) (lf 12886237248) (lf 6125057705276382412822) (lf 122606218043535)) (node (lf 4362592311) (lf 105563719991326) (lf 4362592311) (lf 4362592311)) (node (lf 70925010280529) (lf 1098963530357309448) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023841393) (lf 8781280757807751200776) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 9002893888271801679880) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 7822131139562495524888) (lf 1098968477622763556) (lf 90673421238059478307602444)) (node (lf 48933703852041) (lf 8265042160611307880494) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145189) (lf 1098963531162615828) (lf 16175145189) (lf 16175145189))) (node (node (lf 5436219407) (lf 3441023) (lf 7231916387398939181068) (lf 5436219407)) (node (lf 7583703085) (lf 138548666662936) (lf 8781713125362212110384) (lf 7583703085)) (node (lf 14430150867) (lf 8855446061760190873654) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 1098969578946330662) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 963857187447529502) (lf 7674728318260832927758) (lf 118208171532435)) (node (lf 12953493657) (lf 117658213859356) (lf 1108015259296120940) (lf 12953493657)) (node (lf 1827037) (lf 139652339056726) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 1098992668690514000) (lf 17114783987) (lf 17114783987))) (node (node (lf 237593) (lf 963880282359513160) (lf 9076590800270807924758) (lf 237593)) (node (lf 17114325167) (lf 116558836432926) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 6051198663690790535176) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 7674512142180183867400) (lf 548871)) (node (lf 532505) (lf 13691805772) (lf 8560181045397803286550) (lf 532505)) (node (lf 11806492703664705601584) (lf 139648580960286) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925351) (lf 1130517865075179532) (lf 1925351) (lf 1925351))) (node (node (lf 4899020805) (lf 3408215) (lf 8560181037701221892104) (lf 4899020805)) (node (lf 130303739125925) (lf 6715389545532692463640) (lf 8707655927592038826022) (lf 130303739125925)) (node (lf 110514274869385) (lf 8265060175009817395246) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939))) (node (node (lf 663565) (lf 734172511369134104) (lf 8707655913298387664908) (lf 663565)) (node (lf 106114751783085) (lf 9371900836136794882072) (lf 1107982273947287600) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 112163071557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 137999850405926) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7895918115861830975622) (lf 1144003926154002462) (lf 8560181040999756775438) (lf 7895918115861830975622)) (node (lf 516157) (lf 7896161312436369653788) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 139654083887216) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 138004279394392) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8707538817509052563464) (lf 1335443)) (node (lf 125906229502117) (lf 963886881576763476) (lf 7674593222366639472676) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 8264925065921484406828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 698140415144149006) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 3178857) (lf 8707908112678497615880) (lf 5033287691)) (node (lf 61026184060971) (lf 7895990173451506008088) (lf 1062940778773020710) (lf 61026184060971)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 1130534358420930582) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 963877532842246168) (lf 1044912086343942156) (lf 46731190542357)) (node (lf 64324987297813) (lf 6715389547731715719196) (lf 107760730177604) (lf 64324987297813)) (node (lf 990909030104334484) (lf 9298122889031309770816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507191877809) (lf 1130537658700693552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84122774184073) (lf 1135014320024813612) (lf 7674584206371291693076) (lf 84122774184073)) (node (lf 1466523) (lf 6715398556030482104350) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1130480481410842632) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 138004279591016) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 6494001586253917896712) (lf 13221568645)) (node (lf 3288653861) (lf 1135039058432458864) (lf 7674728330355460833316) (lf 3288653861)) (node (lf 127008023060679) (lf 7822320301741961707564) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1130533258372415502) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3408241) (lf 7305550241306580729868) (lf 112711552835717)) (node (lf 105015240155279) (lf 100065759117336) (lf 8560172052492199690288) (lf 105015240155279)) (node (lf 130306155323589) (lf 9298113875234985246772) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 936838892849070116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525670533) (lf 900809546141335580) (lf 9076473702282449567758) (lf 117108525670533)) (node (lf 1499191) (lf 98966515908636) (lf 8707908146763358076998) (lf 1499191)) (node (lf 135804653068487) (lf 8855392028460266979400) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 1130534361507938372) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 13087703092) (lf 891794095985967124) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 7084369466302363254814) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130512367248523272) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 5460866824533992112136) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8707655911099364409352) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 8264843990133075312664) (lf 1062939679261392932) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 891797948303196180) (lf 16040911015) (lf 16040911015))) (node (node (lf 95668115988614) (lf 3219847) (lf 7674584201973245181964) (lf 95668115988614)) (node (lf 62125695688749) (lf 9298059816646293913624) (lf 936845488106897456) (lf 62125695688749)) (node (lf 6510223433) (lf 112162400469046) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 1130512369261789222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 783715955963707422) (lf 8707610878401625505806) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 9371810766343270563868) (lf 127551939608664) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 8855446073854818779212) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443547829) (lf 1107994370387132486) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8560027923010472411158) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 9371810767442782191646) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 137997837139976) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023611969) (lf 6493893499862860808200) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 8781316786604770230280) (lf 1106053)) (node (lf 303139) (lf 1135019269370642508) (lf 1044917583902081046) (lf 303139)) (node (lf 565315) (lf 9298113863140357341214) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891))) (node (node (lf 4899151881) (lf 3293529) (lf 891787501600555016) (lf 4899151881)) (node (lf 130304007577765) (lf 7822194189957278826520) (lf 7305793449980110340134) (lf 130304007577765)) (node (lf 128107132035269) (lf 123156980039726) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 882790749182656534) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219401) (lf 810737553325326360) (lf 792710508821479436) (lf 5436219401)) (node (lf 105564995961004) (lf 9371954879332323426328) (lf 8707755023276515573828) (lf 105564995961004)) (node (lf 64327403610133) (lf 9371864829330008408128) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722499121) (lf 1130512369932877872) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026205551422750854) (lf 819749701120606252) (lf 1044913185855569934) (lf 7896026205551422750854)) (node (lf 417835) (lf 8265105201110486532124) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 9371909876321398472788) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 138004682096728) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 872488965) (lf 3391789) (lf 6125057697579801018376) (lf 872488965)) (node (lf 1026915284114751620) (lf 1135023667417153620) (lf 747687706687225892) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 7896017206044386557996) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 792718756098211854) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3309929) (lf 1044909888931430408) (lf 11476787339)) (node (lf 61026049777679) (lf 9371729699350954491928) (lf 91268055760934) (lf 61026049777679)) (node (lf 44535388872717) (lf 7822320306140008218676) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 85222218530838) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840614172431630340) (lf 1080971123154092056) (lf 8707908114877520871436) (lf 83418980840614172431630340)) (node (lf 11363716799950764670996) (lf 94568469331996) (lf 1044942874280263748) (lf 11363716799950764670996)) (node (lf 1098999269653250196) (lf 9298239982621621616704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132506789224625) (lf 138000521494576) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84122707067016) (lf 819750800632234030) (lf 6494001592850987663380) (lf 84122707067016)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1130484879457419272) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 1108015261108060268) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 747672310840082440) (lf 11074183301)) (node (lf 7046832167) (lf 1144052856904466556) (lf 7674737337554715590692) (lf 7046832167)) (node (lf 1035945575462789314) (lf 8855355984270085161004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1130537656418992142) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3195253) (lf 8707502790911056789516) (lf 918828891447050372)) (node (lf 105015105872015) (lf 9371765728147973521432) (lf 7674737344151785357360) (lf 105015105872015)) (node (lf 130305886822541) (lf 9371954894725486215220) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1044925283906158628) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7305649321597894688782) (lf 7822122132367603810436)) (node (lf 11437260579116744491030) (lf 9371756723147742019612) (lf 9076861042636729712710) (lf 11437260579116744491030)) (node (lf 1108007568553951382) (lf 9371954905720602493000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329169461) (lf 107762542444612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651873420) (lf 1135006073083625524) (lf 1044916484390453268) (lf 990895282651873420)) (node (lf 12685058205) (lf 7822239229252087496734) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 137997836812296) (lf 17114603743) (lf 17114603743)) (node (lf 115457138711704186097745982) (lf 6493884492663606050824) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 792708309798223880) (lf 10134560903)) (node (lf 59926672416805) (lf 6346391613663047041048) (lf 8781695104366632828964) (lf 59926672416805)) (node (lf 48933703852101) (lf 105564793733166) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 85222083985428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288457229) (lf 3441021) (lf 738667313292935180) (lf 3288457229)) (node (lf 4362477615) (lf 7896125281440327368728) (lf 1098975073886994480) (lf 4362477615)) (node (lf 132505178579145) (lf 117659958689846) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144045712696983726) (lf 137999850078246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879251) (lf 878307491057238046) (lf 792711605648752654) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 135248521117784) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 9372081008709192351820) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975260727) (lf 114359611883600) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6509813789) (lf 1135014321366990912) (lf 8560036930209727168534) (lf 6509813789)) (node (lf 12953575599) (lf 9298059819944828796958) (lf 12953575599) (lf 12953575599)) (node (lf 15101313232) (lf 666609718919331852) (lf 15101313232) (lf 15101313232)) (node (lf 70926084087873) (lf 639585919782993928) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 6051207670890045292552) (lf 1597573)) (node (lf 1351843) (lf 15033172035) (lf 9076843001849941131286) (lf 1351843)) (node (lf 1663171) (lf 8855446048566051340318) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130534357749841932) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3318163) (lf 9076734907762302648328) (lf 900803497552822404)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 7674737338654227218470) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 7896161322331974303790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930637) (lf 1130517865746268182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 882782501369053196) (lf 10134659219)) (node (lf 131954281685164) (lf 6346391615862070296604) (lf 936856480538820676) (lf 131954281685164)) (node (lf 102762974726248130400632852) (lf 131954281152576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926083956785) (lf 138000521166896) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 48929945346069) (lf 11544059948) (lf 9076861011850404134926) (lf 48929945346069)) (node (lf 1548459) (lf 9298239962830412316700) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 8855446079352376918102) (lf 1663131) (lf 1663131)) (node (lf 2023657) (lf 1062977065811017832) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 7674584199774221926408) (lf 2483134469)) (node (lf 3691372583) (lf 1135024766928781398) (lf 792723700276658212) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 891797947900542990) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020136461) (lf 3260781) (lf 1062924287440945160) (lf 3020136461)) (node (lf 91277957943850287122169870) (lf 7527082313574408159256) (lf 1044926381605847078) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 8855355988668131672116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 747687706351681572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235091) (lf 734173611149213724) (lf 9076870017950147264524) (lf 117108257235091)) (node (lf 134702322573461) (lf 9371720694350722990108) (lf 8560226107782356140102) (lf 134702322573461)) (node (lf 65426915254343) (lf 7822338331533634011208) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919390896) (lf 1130517868833275972) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1286299) (lf 954858789453594670) (lf 8781442893991406600212) (lf 1286299)) (node (lf 8389140541) (lf 9297942726354516951070) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 747672307484549128) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 1130537662861443182) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3350935) (lf 9002758780282980319240) (lf 1105927)) (node (lf 7046733833) (lf 6641530511643681980440) (lf 936838888352776228) (lf 7046733833)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1130485979774369812) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3162487) (lf 666609716570521612) (lf 1171471)) (node (lf 8781442908838841073806) (lf 8855301930079440338968) (lf 8781541988576371720240) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 7527136373262611120182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 1107975678689460260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309060) (lf 963877533110681628) (lf 8781388847497343172622) (lf 7822230220957885309060)) (node (lf 11437512784544503480342) (lf 8264961085922410414108) (lf 1062963868517204048) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 123158993305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101521842143284) (lf 138001997561926) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 34636696838159) (lf 1144014371850010678) (lf 1044916486001197076) (lf 34636696838159)) (node (lf 16980091037) (lf 9297978755151535980574) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295)) (node (lf 1148555360443547838) (lf 630578720528236552) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7084261376612771282968) (lf 9003074047650059616292) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 9371810776238875213870) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 1062934734143586324) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940873) (lf 3359103) (lf 8560036924712169029644) (lf 5435940873)) (node (lf 401453) (lf 117657945423896) (lf 9003056039848619868208) (lf 401453)) (node (lf 131955422757064) (lf 8265105215404137693238) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 1130533259983028262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879239) (lf 10603749406) (lf 9002803819577788989454) (lf 118207768879239)) (node (lf 12953510041) (lf 8855355975473992138780) (lf 1108013060272865384) (lf 12953510041)) (node (lf 778315) (lf 138552693194836) (lf 778315) (lf 778315)) (node (lf 13798732086116386390070) (lf 1062963871671484496) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 532511) (lf 13423370312) (lf 8560081966206000955414) (lf 532511)) (node (lf 12819292319) (lf 8265060166213724373022) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1130494775330652172) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 9002650693891923230728) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 7305586267904576503816) (lf 1597575)) (node (lf 1351717) (lf 16912769148) (lf 1098960781041369110) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 9372026940224896368670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1130538755796418572) (lf 7852597349) (lf 7852597349))) (node (node (lf 109961364447364) (lf 3514795) (lf 1071931485487562760) (lf 109961364447364)) (node (lf 8707709976289488486540) (lf 7084333434206809341976) (lf 936839987864404006) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 9298167915131978907694) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110016824881924623630630988) (lf 1130531059885998102) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161436819) (lf 10201096216) (lf 936825694213242892) (lf 14161436819)) (node (lf 16308936883) (lf 7822131141761518780444) (lf 1044942872669519940) (lf 16308936883)) (node (lf 134705007206597) (lf 8855392024062220468288) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 1130533260654116912) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677893641) (lf 1008900885470511148) (lf 8559964871516177481748) (lf 1677893641)) (node (lf 1564843) (lf 94568603549726) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 9372026976508780085344) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1130537662458789992) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 8781388844198808289288) (lf 4630814725)) (node (lf 1035927981531652258) (lf 1080987068958376032) (lf 9002803831672416895012) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 8855301941074556616748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 85221681332238) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3244399) (lf 6051171644292049518604) (lf 95118293049483)) (node (lf 131403519221931) (lf 8855247886883911794712) (lf 1098969577134391334) (lf 131403519221931)) (node (lf 130306155323595) (lf 138550545711156) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 882795697320525860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 6493929531958414721038) (lf 99516339658901)) (node (lf 16443154597) (lf 9297942725255005323292) (lf 1062958370959065158) (lf 16443154597)) (node (lf 103366625961301253300994070) (lf 123158724870216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 882786896731209748) (lf 1286173)) (node (lf 4094009373) (lf 8264952079822667284510) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130500272620437512) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 134150821511284) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 7305703361494888349704) (lf 4764803079)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 9002947946860493013028) (lf 11611234443)) (node (lf 57729259987013) (lf 9371954890327439704108) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 792718756500865044) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3309943) (lf 8781325796003048243212) (lf 783713206178758790)) (node (lf 1450033) (lf 7822320290746845429784) (lf 936845485422542896) (lf 1450033)) (node (lf 5436448841) (lf 9371810780636921724982) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 1130500274633703462) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 1134996726765027356) (lf 6494001589552452780046) (lf 47832447000599)) (node (lf 12819292311) (lf 7822284264148849655836) (lf 9076861048134287851600) (lf 12819292311)) (node (lf 48934106505241) (lf 8265096220299510841420) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549861) (lf 1130533262130511942) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 12885450816) (lf 6493992586751244533782) (lf 855771350710796430)) (node (lf 4362592303) (lf 7822284265248361283614) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 1130537656016338952) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841377) (lf 9076428662987640897544) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 9076680864566774104072) (lf 13356032135)) (node (lf 97318390292645) (lf 8264852997332330070040) (lf 7231916401692590342182) (lf 97318390292645)) (node (lf 57729796874249) (lf 8855337970971087274030) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1130537656821645332) (lf 15638241481) (lf 15638241481))) (node (node (lf 106505) (lf 3473791) (lf 7305703363693911605260) (lf 106505)) (node (lf 532529) (lf 139648178307096) (lf 9076861030542101807152) (lf 532529)) (node (lf 16309199059) (lf 9298167919530025418806) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 1130537658029604902) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 882783598196326414) (lf 100615985488007)) (node (lf 1581237) (lf 123155772080156) (lf 1108019657342632052) (lf 1581237)) (node (lf 1810643) (lf 131956428636256) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 1130537660848177232) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509797401) (lf 963880284506996808) (lf 792716006379618326) (lf 6509797401)) (node (lf 17114325151) (lf 117658348077086) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 6124985639985762959368) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f41fc87d6831b010404a8019019d06260c6801b031150a63c394288eef192430f873d0cea229c47288d70eed535e10b804b0455535608b814ca9a713cc2f754d18b5a17a2365c02101824e6a363c6cb0bfe1b1aa67c79f0b5202eca23869d04f653364788833919620caa65cafb09ca2baaa64c25b056d52661049498a98f14742cc54c583fa08245bf54c3a986244c0fb8908a98707c4103896ca98352ec0f8820717c552fe0f894bd840e2f72a5dcad3297307dc53d54b7822e061aa5ac7e3150952ce0fc8a70a9630824a57c1f914f552aea558af8a95b13ac2728d56a95707c460052978c96193494b5481822e054aa3bd47729024324082916ca953081c57c54a78152038aa52c0a901bd528e05480cea9435274a4fd49915f15276106949b84122b4aa4cc2071a29525e9db83b10e8a0c8aa4aca9303e22e82a43c13b290d524ea498b0b03f22a02a49c1f10412305a122c66b0489510ea2181fd14d207ac54044bb87de12eaa48c20114c1523e071825f01520a82a44c209122517c6a2094888bdf17c42be85eea91b0d4ca45c8fd1093238c4245489a912299c0f58a7ea91307c40fe8b20a90f16e49c14a77a90a521c10681f914ed521ea428a7f03ee2b52a42c1f10412081c5f041cf836e073a3e0c7c114b70834104820314b5520e2e885e894a3520c10381f704022942a41d48314b607ac53b548383e207f458c548181f203b4880547f81520332a3ec1bd036e033227fc4ff0e9151ee43888cf91ce233aa3cc0a901c151de07d81070222430aa3ac21b04be00aaa39c01d0c3151c632c844188221102a37c41100d6110a468c8c111a151b610c86670c3151ae00d946980420382a33c25d05a55196477888391c6220aa31c04708711d0e30c87a70e861662a30c0510871517e1ef8406a8bb103c211443f882210faa2dc8e510dd51662c2859709a51ec63cf87b0a8af03fc086810b220151563cf83bd0f61514e207862108e2108aa28c2830761513e0f183ff07f6039a06ac5d707fe1f62068c0d100220352376c3f70dd951362da842909a51e3e3d285d30f1e1f5aa25c68109de1ceaa24c3f30f4a1df43eb544787821a743da41e38372078a2b9c5cf288912ee12e830705b112de25b857309754e462d48697272151163d283f30fb1510e53481f1164551061048da1840607e45284d9f96162c343ee8b0e9a5b367c6968d290fba34aa6cfcda11b3e1f846ce4da18fca1fac6d0543f96162c343f58ad48f831f04533820115a91f060fe820716c11cfe2dd87c082af1e8c3df87c10e7e18dc30c415182a2004c0ab409f842e011431f833f0461027604f800f013950f6037809ca877014421a47f98a0a00a400d854f0a9a19a422947f7801a1fe43fb468d8d1a129aa1cc07d2871501e3d2877d0fae161c3a44007a71a2262000c0070002501aa1cc4150a9250de3348456a86b0ff43ed54338c6610caa18c6350d0550be10c8240a8570864a15542d843219b4120542b86c2090aa14c3f9279d147e39380e68a37146c28f8598a84f08643308240a84b16d426b542380a2054a3fec7fd111a15aaa10c11703151f6e3d287daa83f086411e541d8826085c029802aa83713f42cc54198c7213342195417890a5022407c8e7101d22f647288bc8fff1ffc4694e499c9639242cc54158c82014c21b5413912e21aaa08c72f0629208e44588e71045503e298856aa81b17642b6540b8912502632f9402904b04641d8480390062092409c803102502ce0de80b285770b0415d83b0a80f15ac9e88424a80b23044464451882a1142a01c41508a55006332866d05a94ffe20a866d08a54ff63358242a7f7086412253f9822e06129fbc4ed0bd14e162d99384a7eb0f4c0e64147828e04ec01553f384ba0b620e6c5b903994fc62da8526a7df19a49f6c41508ad4fae20a866d08ad4f5e0db93d6a7d30f2420653e7879610329eac1b727a94f9643493e39182204245ac8db11694f862d784d2a7bf1e8c3e053dd91ce21929edc66d04854f6645a88db10cd221647c8884905f23b441753c9836e4f229ebc5bd27ab0f240e753d3878e4ed29e8c86511ce222a9c3c5bd270d4e262fd938910c54f262df93c8a79f1e943ea53cd90ca239c45453cb837206f407053c987ae073a464c8c90e314f1e42088e311dd4f1633186e4a787097416a53c18c12183c37248f78bfa17fc3724807900e23ca464c8f711f22312402c80511914efe9c688e8a77b0dbc9ddc3a505b94ee606281cea76f086c10e83b0a76b097414f53b38f460f5435f87c2a76301b404c801101c14ebe03a80e091430f7445053ada746101a0f2c0dd03c920fe476883ea757105c20c8598818f031c11282a0a71f4e3c38d53a980fa114a9d3c69904f50c6e18d93a584ba0f341d853a391d6216a9d0c3cf027e4e0a9cfc3cd062a0a7a9cec207040229729cdc1cf03960f3c0a948a186320d4a376c1b902e6078a375c63d0871039e37586070dd90396072801901cd217e48184071013202442f47f58fea22842fd483b919620ea9ccc2b7118a20de47c8836a72f045c0155395837207929c9c4fd0a514e4638c87b5271f231c475c8ed11d52086480889f10414e3647c88f6a7170f3414d538991ca22829c3c1b701924e161e981ce900f201c40e41cd836e05040e65383836e07329c0c4a309a1) (ReplayFast.packedGroup 6 0x548a005d5430106116492c865f082a4ea492c879924be1e5c930873d1146195c92b954301061164033853b069a1de44708857103256248d3800b206e01ccaaa400b88a648d492c879724c2228c1a6865700ce1e6492f873d24ae14ec3bc88e110ae2064aa1865f0106116423b819d248e05a4319800b0d061c94395925d24b618940045589822a065c0b4445391464964aa1865f082a020c22c824d08a640daaa3c5472a8d4ea69d491e2ab0f105403e854908a9228e92c95430cbe105404184591146489aac2c6950ea1560e2da8528aaff197cabec41508a701cc22948a380fe114a004c64f0d0e1de446c88e111ce215c45188190bf600240b45543a4b2493c208954300ae55f481b806f00e2478c91386590f2e1e6492b926124be14e41a6957eab031c94341557f8e7a1de446e88c110ea1112abed24f010611ac92b48b391ce22caaa1d24f0106495c22e924708b211ac81b88db808e026245fc62b0a221d52426c8db117d20a61388627096a5562167c5cf0bd905ae47c884d0721020e92c808300ae0b3c03f807d00e601e491391e3206e454410887970f32495c930925f033a0d3432b853b0e7a1de446e88e11182215c4148819047203640b542cf8106015c92c924f2a8601bc03891e3244e19643cb879924ae498492f85392a221cf41a682ceaaf70fcc2065579822a065c286803d025d550e92c924f206e1e5c92b926324c254f429b886f11ca2224aa142bf857e0ec2abbc3cd0689553603b954c8a5f183c3744083a4b2020c81b95750a5d51869f294628a5f020c81b9259249e1044abb809524ae004ca3095152a02489c0358659088621c447388650a5e1e6492f5461810640dc92c9577012a010c8d39257249e478c034819728c155de9278083206e49640d591e300d20644a305575882a197c2468452aae708649ed5571834e026aab7c7df0acd14be016804729fe491a295c52b0afe14baab6c50d007a15ac445888f11ce225c43288df084a17cc3bc556b8ffe1d52ab1c5372ac65442448c891234e55a60218094aacf0f1c14c55658886558e43788e5111255862b685e124c5224608a850d02d215ac40c88571121557e021809aaaab010c04c554ba3c63b1c8a881df03aa2faaaa4c78d0aa1550602195318342469aa80c5310a6e54040c55529aa1253faa31c039022a14340e0812c8873104c21c4ecb8b72072a63ec5ff0dd1235e01e850d022a10940b488630fab239440a4083a4b21f5432f80830c361e6492f86250c56496c92384852a96439c080946324691f56a94924f00be5182199c413009a5522167c8772a621de2042c33b06660ec2041d5550112021492b879924be020ca30924f0f2e498432f82cf246a1f549138657082a498c46b85ef01e617848a88ecb046e54dc2f0873d2a82222c44788e7112e219446f94ff0eea491c3e3848524ba0b2463e4ecb8f2e49843cc925f0e7a498c92b8acb19c60e0c340848519b633f492387eb2a5d235e3cb926124ae1e6492f87d5244e195c32f84151d963b1c1a3837911ae14c429d845523c61a041af835b2a160c5a3eac65f043250aca86824323c649741a3853b0c9e235a167d26124c6022476582ff049a03d491391510432090412182cf05a20dec1bc87d524ba1f1c56d54618f2e498493192572a2214dc43788e51112550246bc73d0ef2236446b88e711ca21944449460a8c71cac3415461a8c253fca31555da2a203ac873555b90ca1434473888b0add556634386a2a7131a1c9c454a5854a074ca525557822a05a2aaac0ff21cd554e1619426aaa3182c306802aaa9f0b0caa6c0f322a1552e20a8631009a1214aa4c4cf086d551e2a18598aa8b19442205543834a55062f0856c85070af414180af04cd54fe3be8618aa7b017ca88553b890a1a0aa9cc7c70ee954de2988456aa6b215c470553391ce228c2fd54518d821b143dc94508ef7195420894f50a7a21dc3bd9531912e237aa97c0330a1653fc3a887ff8ffe21aaa96c8e511ad54ae43b86d3112e230aa94c1a524ad518e3199246a8c3197ca308485248e103c0199462a8c3105422a940f0a125182a93c6890d89549615586d2aa470d8c1215521881e00cc212551f8d121ba2a10c1a92841547638e865b0dd1546e38e86e8a8c3142c287924728c2469aa8cc2650761545e01994feaa2b1984a1555138432090aa88c4110caa14dc221550d858a509a94bd2972a1a40dc039924f08d2495aa86c0f308da454403c924ea52f496c02b9511206e01cc0378071249e478c94b841124ae14e42218877112e22bca868674aa2303cc8a8807704a2489aa87c3ff0bae078aa86c70724c5542e1488281076154269ee8870aa0721dca818674aa0f162426844238526033c25484cf248e00cc2115505801e006430e925b0c420a4c92384cf019d540e44b88aeaa030d9493054ff881e18aca31c50b0849154e20a848728c515462a885870aa553f603f93fea9f713f42a754f98a1a1092375c4130dd553de208844302ce53a443a4ae1833a14e457054f58caa14f422154f38cd201cc22a54f18082528aa77c06103aa059aa76c013001e0612a75c00f030d113e20a844ea9d3230440b54e780f2114aa72c5ad29c717342f453db80fe4f6aa70c1750baa153aa6fc1410b7214a2a6ec4ed29a1536e2fd87751146239c46c54d98b06)) (q (ReplayFast.packedGroup 6 0x99a3e9c7a50fa51f5e3d287d68f871e943ec423f843208fa253c417094d07260db81c8839706dc0e541d1836e0742119c217046508c610b8230845b085c116422f842e08ba21ac413086910ee209843a8d231ea434847bf8f461efa3dec7a30f791eee3d187ba88ab105422a4323843a0c8a283c4190a0d08ae10b822a83c306e40f041e78372079a0efc1b903bd1e3e3d187c2886f104c21b4433882610ca1b6c07b06d914d633495868a6701eca8a428384360a0a22bc0772aa50d2e1fc878e81ab1e9406a423d882650520b3c5bb27650596032806b2291028626484368017059c11e80a100de05940058671287a02540238496854713f42a5429d82da00aa121c6f10dc9059e0b38191047a028403792572a8202520b3c16724ae08f405081ab00de3b1c005809b2aaa011c02091a7248e439c286847503822b7c7658a5c838706aca1e4167847a070c0b3424180de010c0e2c1a70129059e11e925702ce489c336800b090e491c22c8415014201bc8d3850d2a862194473888b2a6d059e0b3823d0387010c050816500de02520b3c0a128724984005864d02ce08f424392470c42103c92b8459082a01bc8d395432ada21ac298889708ae22bc332867524c649720b3c16502ce469c11e80a100de55a20b3c3470142116411e9257090e491c005816500de1434aa1886511ce222c04a856b0026205a0b2c0a1035608f2096c07104320b0c12040a5853a0e5c15140a1a4ae478c0cd800b23c602940309151014208f410c807100d2493c3368241058648d4168925d0dfe21bc930853b0c92500c22c8487248e188433a88ad11822234ab040a5a3c6066c8f1823d014221bc930853b0432090c9ed834700e20294a798459090e224492340a5814208f410c824327b60d1c038866d10de49848f1853b001606b48d3954f248e121ca0140a1a3c6495c0cd823d23c6489c05291a700860284033824300e60252052c067048608f492b80a100e608f4a3080948143002c0338243047a55742439247081e116492b8073082a19341088ec91d8a06b48d381150a1a550c01e886b10c621a444b88e5118220ac3f9881510220034a31812d0142439c0e281c3014a45440b38165069a50dc930416580ce084411c94a502c9059e298816703a603821a4c07327d9029e3798674814b019c0ea94ef014e02940b285350a660d241a588558af60e4442a8894aabb495c11e955d035a469ca308067048601cc04c5461847a011c0209565248e51848735565847a002c0168047248e53e623a94f8aabb08f4033824300e655741a692612ac719a4a01555d80ce495ca79c24329e608f4039800b2aaa026c8d38047248e553e207862108ea235aa79c415047a14c429d94f324c1498e00586fb24c554dea9b856aaa8700f4a7c553180e654063329402a7ff01cc9ff54358d121b02121c24324ae54c4a1a91e3047a010c037824303220252a1ad2570336090a199c63906654ff618a93a5062d0c6e1fa831a903b20741c88855913e215292fc6ff0ce921be03880828487090c11e81ad0016493c92b84690c96104443791e30a725592437c00b249e495c234823d0486192c208806f022e5404ab248178a62062a121d2570486489c8d3924f047a205c8f181ab24bd205e00584690c96104429c844310de21d447288c11112205c2b595890a1e0d34aa1525f8016493c92b8469234e08f4338806f27fa49843ca925f0a1e50d4a9ac047012950d624b852b15bd4ff600584692ac520661a688188eeb062c01080e28487469c005924f0c9608f4038808324c2495c23485372a2221dc43a8897118222bc46f881704860d1c1b0958923c5090e11e80710106498410c800b0486199c92e92630df61f1c33a85f30ee94ea62e99434903305a43bc9535103140de04a88e18022038a1b6c21906da4ff2211c7f710e108f681b823d00be2384927423d801640dc128922704324ea491a8ec7047a228c03f866d27b6478c120835d0586454492b819d0846077caa6c1d514f5108e81b800b04a2489c11e82c184320dec9ed423da06e495c0d2823d234e002c927864b082240dc23682c10a62110c43888e710ca108c0058671093e40dc927846d04a2489c041855103522b72211c00b206e09442119226847b40dc0058251244e08649d492352a9a478c1b0807b047a0b0c8a880f3206d553681b800b249e192c208846d058214c4221887111ce21941289227022a0654aa68423801e01dc211955caa9b002c927864b082240dc23682c10a62110c43a88c1102e05a41a38251244e08649d49235047a0b0ca77915085830b049d49235001640dc128922700f608641b0954f04790b06005903704a2489caa682c0aa9708641b1866b047d0b068f1800b206e493c2368251244e08649d492350ce2020c930853d24ae127c570837b047a0b04161954aab170864121824106b20aea365c5bd0d95020e10c8082910323b444054f9881e1884a7c5543a4c21e5492f525b8822496aa91c2c3294d541603f93eaa98f046c2cc45218a42531a212c40f08490a0e3458282a52f192c220424580f608641b6824488474ea491a903700160064a828423252d4ea60058259206d228e10c88a2a4b714e422148e180ba238410c9226a4b308641b193da91c3017402d922723c6228e1b093da88a701e49f640838cd6) (q (ReplayFast.packedGroup 6 0x55d29f5c80f270b03ec8cb48e3a7d64aea407c06d101e4cc4a789373270a44cc02380990922041c9af480f80da553c22c959f257654f404a81ad035647649b5921b101e21c4a52886927c6238c899938526e612349a7865924b55296036953d012a06b48ec936b0a1a00f4aa7845910c210949b9862f2b0e49e2407c06d2a7a02540d5921b26d606b48ec954f08b24f7440794a511c644caa9ed59f2576553c22c802d008a010c93c91d90c5e092c9b9848d26d64d3c286953d0849567eaa7845900da115c09682c326e619b4a0f8621269e0d1c1b0921b206e01a420781ad23b24dac29c88d6ab0f0114aa784950c6a4d7c117828d020e44ca098c13110d1553e0368099005a0114021804124f24764899862f2a9e070c9b5921b0a1a238c9f28424aa9f01b4aa7937326d611bc22e935f28164d3aaa7c47526d504c69f181c1026153c602384930131529601e850d08421094254862f29e20a3493c5463891602629c2c0a9008201b49c2809524f20a34a6b80cf01964fee09f83cf0b7a4e0a9c2c06d0496548c95d51eb8592038a8f1d35f26d64cc41259279008a553c8abd1d909b706b404a44d589aa160426d514f8d6e1cd28a6c2d10cce4fea89dc2d123c5130e8f58539294905960b2807128c6130c9f5914e8987518c0b284c308b2002c89d9153229a455c32881ab227a14e4ac3925aa29b50ec873513ba8c6059403884c308b2002c04a802d008e0104021914d217e44ec25781092296489c8ab865122a61434210886328b610fc92d8537270a44f2acec621279a338292dc06924b550de3ac861890a31cf4a7f877910a221a2144c2890d1650daacdc7150dfa48f2accc66b285d565e33a877910a222b2acac2650c31564e29d8778ab2322a433a558d83aa14f45ff555baa061102291c523087550de0558266a3c350dc8f054ef90c24f369e68674a96f0fc420653db8ed21492930c24f24c9456e2de94e6a2b30454a77492b895a514a0b2c4c327b61234a319149229e059432c892a9acb14340cb856a9257130c246914f22a61164005892b227a14e4aad958d088524ae00584c322a6177c249914d091a453c22c806f22b2229485f8039095e24ac0d0913b28420d7ca5b926106ca4e548ad857d0b1214dc2698d64925701bc714958f0a12143489d804324c2045c0a7892912562bc4365802aab1f15bc9e88420a2b306440d3913b007a14342b7888b11124f74a2d94ff2a2245643c9915aab0f5634aadc5df033615b2a79c2a506214f6e9ed946322a54f6eaad84c3092e518c8a4914f29e6059426184590016177cac3913d033614e49ed558da80a21d2ac3c0472b0301bc0d58094a74f544429b93a6aadb16c43dd55658c3e19d2ab0c61d0e1219d2aadd55b001603ec8a4555b8986121c03984590016518c8aa9153229a1934310955b114a42fc67093dd115219d437e954322ad55761ad818aaab706b4aa7913aaaa70d04292554f8bbe0684aa2d55b10c1550e33293ecaa8316b4293553d90c6516c435539b87fe175c9ca4ce180724e6a5f5c62b08492f265e48beb02b633825e4c15f02ba2f22a9bd2370a764902a97c3f703cd54561c9836ea9ef011ca7ac633086d53ce326865924a5539e1e493829d970fc40ef44c3a82a518c8a784c3227a454c29c8ecb1a79533e01e94fea94b14f493451eba3ca14dc8f553db88864e9e43a94050ad93b2e005946327b601cc76593a698d332340b18c68a8e301c404c546381f6002aa30c041013151463cc8528a88f16f40e5543d8b1217a2a1dc071244d50de29c853b24a950ce2e881e0a857229c33a54198a461baaa0ac07308a14f6e8a7846322a54ef60398ecaa773175c0f3524f894a02ca761cec11d861662006d4e900191a361fa93bc8987002c9318041249d02b605684c30d194ece3328454a74f454c23d9154a4df1c54382926ea73712bca2953918c7210da9c2c36d22b5498e0378098a4c3045ca5b818b07ee49762e89394a4af16cc0e5524f81f6041c85f52478b5e17b291ac5870a51489e16291e38cce50ba8d3c5e31a5945463368454a1cf03ec088914a9d97197c22a4ec98c6e514246bc19711ad2b8603494f691f311dca9748ed8f3e4e42472c1b72735238e0d094628ef701a43bd48dd88d62b82465c3c1299d23061e093a68143104c05048a58082025244fc06d0129227632d958090531be44144897882253d2449c79f288d223e2de93b88f6f1e7c3db4223841e088a0e3c1b3038d107e207841e8843103c2104427881e109a0ecc1b503b108e610882388887104422141e587f607923e8c7a10fa11f363d087cc8f671e7c3d94445882211123dac79f0f691f3e3d087ce90c311d4aa1481f90c2207a43ec89f1139215e44f887c9003215c400487b912e223a43bc89710ed202e465880a9083238c420457b91da15ea3fdc8ed0ff5214e476887a908b23e44224851918223723f9c8e50fe517ee45285fa8af7224c2bd439190a20e42427c85307211fee4278390801b1fec00647f38fe60032400c80100193b1e0db8eca9d8b199422748e780ca551244ac5b329052246235953c911b1054a7344ff8f4e13fa435c06b28e11a3620b868c8e7f1e8c39f4865882650ea415c4132831205e2099432902b01eca1548118cc250c23ecc1b7270904860dd81208e931e9c3a442678436) (ReplayFast.packedGroup 6 0x4dec31a872523b21e649b5937d0346567c90d823126f24d7c1c0837f0f7a17742f7943eab3f0a541428011001e47aaac5c16b105a09ea297c6090a5d561e3918682806300c423b8878aaff18fc11655658cb61a0aa9dc6332a7550463209410a6f7013c9bd554f8baa4e52aa6c3b129f31d0419154ef8c82014c031431ba85e0c6ca894343809e18fc1a18230a99f013421a543b8c82014c21d42678bfe099c1d854198d1e099aa0bc33f046150460298438a81b120c05053ff8c66123c050538580a25062050c04d01414d3e319934ea6f718d48f1c33d0461465e03f9416a26701f4a04435d8cbe0d727d8c4a30d210d6632f8682850b000c85a8fb11f5e0a14007835926e64dec899804b24f2092412992bb25fe198422b958b232e102c14891e30e5e0c5a9bdc00301fe42d21aec48911190d660078011000642d4128825904ae4aec97f9279009644cc00190b501d6465c16180e2850b0a141ac913285774de4ac585fd046208bc198827f05760ec41ae941ea6f30a2c19c822aa69f121421b4359800642d47d88faf02064d7c075919724364dcc128825904ae4aec97f927900ee0b0ca0f942f06b20d742fe8231045e0ce4998c27f0761486e00190b51f623ebc90d92ff08ae4aec12492790c6a08c4117828b04fe0cc41d882c70812504290dc003216a3ec47d7824d04a64aec93c807703850a1600190b5050a49e412492bb04a64bfc12b937308ae0a5614a9196a3c703dc9af4295800603cc85a4285800642d414292bb04a2093497f9373051a235a142d379000642d47d88faf052a478c97f825926e618d40e18533046208bc03b921b067a0cc4142919723b20ec415681950702486c55183fb2a99478e14a828d045e535c2fe85ff0662562c15d8019047e099c1ae83b0852b0ce414a48e191c2025a8acc63f0461455e2be854e91c70f349da48d78c6a08ba165c5870bd1000e00182ca90f31434212461b8ed214aa001c00325fe186c93c880f808a560230dc255048e4dcc29992ba8597186c8998041101e4d3c03982cb2a9e4dca14ac29504550b2e407934f00e60b2c29888e30a6221e4a0a42cb80064bfc16591e290f301cc22c88788597203c9a7807324360b2c8cb80610c3644cc020936b22ae11642439331081e188404a9573068e235c0d691d8a2af203c9ff934e901f486c16591970c3644cc020936b101e455ca3892baa2af14e4030804100064bfc32c824f26e6455c43a94e9013a06440d6915923b1455e29c8443281a11749af93310c660282407c00325fe203c9b9915723c7093c95d515788b2486c29c919700c2203c9b9864b088621c49ee8071270a4d7c248933110c2455a407d197092a478a165c61b2266010490d936b00064bfc0368099012a116416592bb00ce50ec9a785390cb2110c438887727ba22bc0d691d9048e203c93c9373013e124c9bd94cf266150ee00192ff091a093c9b942cb80da186c89980410132000c97f82cb269e122c088935e859701b489d93790c3644cc020809908b202a490d936b00063ec47d780690a721944221887110ee4f74457880f26e6124c0e18661266249e4a17862f007e517416584a9019e51fc1e9829aa81b14e42318442901f01b400192ff049e095495d92792276027c9bc937b0dfe559230dc003020a4bfa0e1c6610c6a018ea89942f04620c6c11740358c8208c2006c39f053d000e03192bb00e2000c22c940d2a7a0274998936b08ba0b049a74003901e465ca77913303864dac03192bb00e254f4998800323b253bc8998035101e465ca1d9379001a4d3c473887127ba1434a7c842526e6186c33084950e5e1a0aa9ec04709220262a77c80f232e018c95d943b26f200349a788e710e24f74038800323b2010404c940d092a12449b9936b10c24cc2a06c80f232e478e07d935e88431904117400d80c64aeca1d937900e2000c8ec800d2266010404c8487091a122c998936b26e64d7c32386fd02d31884a77400d80c64aecab9834700e2000c8ec880f232e028c01a84210916454404c809d0a62011c022819102f24cc493c921b081e083c0308115001a05a2210c80f232e070e078935e80c74dac031800323b2478c9b9940d00de53c4998803d0a1a070c24a848d26be4d3c435887127ba1094210861b0c5e12bc93c9133008a518e146822e8387070ca06d1e326e6486ca9e800323b24dac0cb811500c6203c8cb865927d714e40ea8ae0a3c74dac031800323b219341259279013e01149bd850f23c64d3cac0921b032e496c29c87fd8ffa21d2211c115014600d421151e380e6026443cc4870916478a211c4110846496a222c0450455018e22c936b00c64dcc2348475269e4cc403988da80c74dac22c880f232e018c998845d269e01cc04c804101da44ca031d3eb26be1cbc22c880f232e018c108800323b2011c31994f101421a0c039806f226619149a7921b014600d420881150a72200443c8444a7d711649b5847b08c64dccabf934e8007000c9b541c580e20252001c0430006486c03781c480074fac9af800326e6125469ec1ad0139000ea31934f0a7205642a893eb26be203c8cb81d5033611a4325925b15c221c443a887700064f74a0288af1a7a1244998862128ba12a4aba940d09f155d63788674a8c74fac9af804300e6518aaa7c48d013154f69a794a580e6)))) (q (q (ReplayFast.packedGroup 6 0xeac14f89a5132a0e641d5829f037616341d08585037a5994b3496611326262c16a82190056266449d8e152cc6383471087c327be26ac4d387c70f5a38743c98e18927706dc05c893a933359840db893b017238424c5d661131606f40dc80e9037606f4b38821913315986b3996611c2159a6b32899507320eac14f859703760e842c281bd09b2104c015821905aa59b4b38898b2ce659a4708567384da09c47685671ace20ab41548ef8ace3165c2c685850b2638ac1558e48acdb06f40dc80e8accb26541cc83ab053e165c0dd83a10b0a06f40dc8f1d1bf23c8475d967104e61364209802b04320b5476e898b055e03a4717499587320eac14f8597037616140de89951e3a37e4b368ebb04e659c4b3284d8ace33aec13981bb037a264c25884b51e223c24209802b0432181476e8437092259be1248dbcacdb0e641d5829f134959a66fa8de91be60aa4137898a934b06ec0de9668932b26941cc83ab053e06ec0de899504de09c46f99669845e085c301802a932b0e641d5829f2cd1264e0dd81bd13262654015566bacd612c42568dfcacd7381425a8f34acd306ec0de89971333266401556658826265c015565facbe091c1298db8acbf3ad41268db29e9f3d3c12a824f1d693d3e76782471de126961cc83ab053e06ec0de8e11134a00ac10b8ed104da265a4d2c39907560a7c4d28ef52cbe091c76849a58b2e06ec2c281bd043200ac209860309b226947088f4f045e3b427a7c4131e82180c333826d132a12bc7bb82551f2e1c8c1298683092a37524d2c5850b2e104c26c966504de26547a789a52ccf095470649a58b0a165c20984d904de26547a78dfd095a381439189a50e1a38827a7c26f082612d42588f3504aa3cf439189a50e1a3d3ab32c603082659941388995096a08bc75f566387320eac14f8df9037606f4b318219005609543019665845e37cab31cdf9049e37d24c5c1bb037a262c4c4802aacc309bc6f9565f8c0608ba3fec5370ffa5442a77c66d00fe53bab23c20d2c8d597619f822cacb7106420a854ca4db0f5c2df926d27be1d64b29565984360864169461b8b7202c405485990736073a0a5c14b0c35595e9e480492c6159560be81810055594e35786a50c3159461fb85d50306078ab27c3f702e6077ab26c5d502ea0782b25c5d502ea078ab24c63d270a10e406281d084fb163c2c4854e84f309f41c48278ac8f080c0fc8b18ac8b080c4a156438b721d8493656318b7e58c2b20c5bf24db0f5c3df522ba07a49b4128922aabff16fcaff56358b7e58d2b1fc3fd05b71e142e987d685af0b6c1cf82d69d8f050476348938b3e23cc449563d8dbe58e2b1dc5cf2c730ff43e156378b664e82b1ac13f2c6158ce2d882ceac630f5c9c1562f87ae4f24265873eac5b16c49ef562b87de0b52b14c66b047d232e12d82e51195589e09985050241576e1e585b12bb61efab12c8371059588e1e593deac4317342f5961f8afe153a0ecc5cb07d61dcc0ec561d8b6657a2477c077283d1ac635888eeac370fac2e587ceac33210419556178d9a23b2b0ac63b045d207e1df95a90e9e207c47a9600ac2716a43da482185ce57320ecc1630fa220840ec427782d620b413b561180f6507ab07c3b906320884194883104f94c0692193012c1b18ec116560b8f0e1f5a9e3d3c7065558262d695aaac0f18fc31d878eac0b0fbc185840c865f09f4418832eac07096c173827aac031a742d487b6abff0f5c9ef55fd8b52224a417c3b5105e216c203838d071657ee13d9527865a20c64208830905f20bc41f9526abf31d3cadd55c58dbe50a2a93c27b071e0cb2441c6372a4d1ac644185168d4f1ac4353861897d30f8c3e648c7877a1d3c3d94853ab8a2fa22bbc8c90e3215dc42988c6aaf70c34abd55c5ab8a07dc68155e587aa5792afbc301080d57d636787ceabe7162426b55f18c7210e2af7d3ad0f6557b620393a30f6957ae2c784d6abcf16ccaf355e98b9e17aaaf3c7d92706012405f8133005556ee1de95bb0f6557962d895c2abc7199c11f55e180ee0b62aefc50102414a161249284abbb575414c55db87e6173c3ca87d6abb30fcc1e3840d2baf4f242df829327bd575631d8230ab630f1c18395b0aba713f42a64351846e0d42ae8c5b12b5550f6a1e84d6ab9f01dc01555cd8d9e23229dec601277957161c195c4ab9713dc2f755c989ca23b2ae3c2b9109720ec42555c583e22b72ae1c6b527bd23ce479887d0bc9570619e804f046156fe03e93f8919323243e7485390a612e2427c5d10dd90ace18c8237109e20ec15955bd8cd2113aaddd3c7065956e627e8524ab6f05249c14b978d3a2e5aadac7630f7d56ce3b087beab630fbc20655af8b66539aad6c7730f9956ae2e685eaab530ee42d180bd038f04ac0e355a78b5a17aaad2c8f72ac9568e334957cab43215c479559fa31e0754907543f8a5214949c8c05127214ef630786c0a72f013c115537d8c6a08b29bcc5b327a94dce116822b0bfa003ca17536b8b66073a9afc07d08a14bfe286856f280a00f44348878a57718d4022822ea4f312349de521b80ea4e5a8ecc11b0055215627d8854a29b046419150b580ee45325f5c5cf0fad0a5603c9500850b14445f54003852a0a1400190b522764aec12491d924f144ee03b913aa3b30a541428003216a0944126937325fe) (ReplayFast.packedGroup 6 0x249601b8259124a399c01b4925924a06ec0de941d1e2a370423a8dcc9e2b06f40dd941d1e23120423c8f38924b00dc12c89249e13043c0808e049cdf03d40808de8924b24946e64e5f8fae1b92492c037037606f44928e5f1b825074733c2551b65397e12c803693ff0144a6a4925806e09644924957837606dc027814e924b18846d2803904aa093c6d98db9124a2184a7f8dad06863772492c0831bc219242c6859310c64f74a2d88a90cea1bfc6ec8667102a36c42a7925b27da3712215c68928d900de78a80371e3237e449d81bb036e06f42158e671e2227fc7948e6f1d165544784886f035a3b7472f81c1124a00ac20a89570a723c32784c93b006e3c6478a8e671e2206e442981bb037a3c242098415093955466fc842b1cce39bc0dd858d037a596c784c02b006e554478c4e6f835639ba4ffcf19037616342c981bd03721db44ff837b031e152c20a967293ff1db478c81bb0b1a164c0de8e8b0a9e14ec4ff8f092ce700acaa8c21704323aec1258edc9e13064420984151e123c3424e80690ffa06b42868e5e93ff06ec0de89fd13fe00aa733c42b1e2a00dc78c858d0b26554476e80831e5259cc745854f1cce116423491511e19399e29d81b91cce36f404988529ccf399c0dd81bd04ae3aeca0e804f1e12397c01893d11ac959ce0dd858d0b2606e4b30c361031e228c2a5442b806e3c640dd81b90856061c0c2836106ca3b74aa885930b1a152c20a81bb037a00ac492c2172cc110ae78a81bb037a3a2c2158925082659cc01582191db924960dd85850b2606f478495531cbe149c2868197124a248c0155553837606dc2c28593029e554c0a65673806e3c640dd81bd283a59861258eba9e23116423a847b1e123c4431c898a88573c5401b8f191bf210ac76e95518496094475d80451b7910ae2158f0d0cda16342c988dd8106153c9f6442b9d163c640db858d0b2610f432584690a72496c2a6887127ba55446de819d11ba299424e842b01722bbaaa8c04700863c244308e5e9ccf18843118f0900a63aea4c5c4c7086d00de6fc8597037616140de898b006e00ac2098f091cce3c4426984af1e2a3c442c685851e5a179c2ee8a0a9ccf37e44c58d3b127618c43948e670d05516628587fc9ccf12547374b319e2a105478684131e1216342c285930f321e5c79285251e52152c2858537144d00de78a898b1a7624ec3188399036e16341d085850372399c6de80371e1a123434187291e5a179c78885dd12b210344bf81ed13cd00de4c58d3b127618c401b845908c62cc201bce671b7a37e410b8ebb006e262c49d863128b2218caa88f0929fe1e6479255518b0a164c249879908725554294545984323b740358659037606e4a2d925b2a22110c7458f290a620d940c74e67842e3aec10c82491db934ee0dd81bd2aa1262e6fc898b1b7a4f2c0758e2e91f318ac47c4c2f8f8e34ea4c5c98b127630bc78a4c598c0e1b22617cf09008a010c72f839907560a646fc81b70b0a164c2868527185e3c44a2c84af2ce6399a617c6310b1a164c39484950d06197c32e8f0d1e52152c22e85371a892cc67888a918e521a0a4c5c93b1bf20eac1cc80530532262c0238dbd091e040c788498b808e36f402885850b26262c39484c7102e1b1c3b0852893173c54788847d1a8d24ee1d58399053e24ec4c58f1d1bf2598478480471b7a014472f8f150346014c75d8273036e16342c98257049259dc78c8edd010614cc3308f290a9e3a2ca89853b16622a4462c812b06e630bab3bc0471b7a014c75d80510b0a164c29482570f323c62b30c98b1bf23c7449d8597036e16142c9841b096a1364b3082731d76013c72f8f150a4e1434b39c0b716e559ae31f965cacc316142cb841b09b2262c6fc8f1d096a24ec1cc83ab053e399c737c0ff1b79399e0db8b2d0086070472f498b931638440778c43a7963912595cb2b0172310a6a3c1b910a5265612c8f96931724ec1cc83ab053e165c2c2898b2ce6351cb308047008613647338995135659e424a82551e79265613884b5132a03bc9e58e249ccf161402380430b2e13646a382712cee12d44ca8e6f2cd654047335677808e26acb3b967982123cd2b3bc2551e7a59d639184f6acd7165c2c2841b08ba136462156619276262cb39839907560a7c6a393cb1c0303bc6d44995836e26526a3c5970b0a3694023804500861364b308df304aa38346a3966b1bda37f42c285931c12149c2868c4a9a8f37b46fe85850b261254391940b1c02388470485270e1a11742868d46ace704044c582591c1a196c706839907560a7c12682531bea37cca89863506ea08b2b34c2531d9d599625a847928b9555e1d385930106555ab31c8b928265172aabd65d0e91262e0de81b907560e844c5942781c20b624d5c9ab00a6011c6d949ab9b82011475f499386c253b24c5c98b132626ac6d9965f04b250bc3308ece9357264c4c5965f04a60954a1786611ba1266602d81952aad264e4c589931be609541238e0d284e37d24c9c5850b2e24ec02384d907320eac14f898b2cc2011c4cc89931d7d26660238255048e312425a8f3d284e3b824cac1c11659262e2c28597037a06eca0e84d9127601141cc83ab053e262c6d2824d1bea50bc33082591c19262e138898b132712d4624498b9b820934770942f0cc2096479e493b8732)) (q (ReplayFast.packedGroup 6 0x11747c4493b92763e5c6218f411a8e11d47c44c4398863754b4c80989887310cb4780eb1c215a660de81bb283a3b4449d8f97008e095c6ea568f92763e5c4a78f7703725a5c7a0968f0082375423c8852ad1f24ec7cb96991eba10540dd81bd2d1600ac77a82172d1d5a6649d8f9703725a644295697809a5a5ab4cc94f1eee11b422f8dd51e820104b4bc4c928f95a561d58399036e06f406680d100960a6ab49c461088124ee4a78f7712763754a058f5d0372214cb48c46b1f1153c616e83109277165c2c2946112761cbca7884d909ed253e4a780fb1c895a3e1258ed0ad1706ec0de821900fe00aab3bced10492095c77a88dd1f2d253e4a78ed1279601b46ea80772d15265616480e4929f59dc70884dd0b2e06ec2c281bd0096253ca0e8994929f59dc708894f1c8a5a3c07e8f1cad1f012c0db81bd2d1d253eb3b8e11009606dc0de894f1e3a5a3e14680ca929f01b46ea894f049a3bd24cac4d128f9253eb3b8e11009613744a7807100fe01ecb47828d1e3a265431a82311d423d742c685850b264dec19f8e771f5614a47c4854d0a72143c6b84995932a3752b47c04b0b2e06dc2c281bd01a61084268494f837a06ec10b96771c22012c01581b912f206dc4a786031a7608c4a8981ed06e22782b3bd67702063752b46c2571f2d5a0e1619682ad17092477a567781e259dc72249a5837606f44d248dd8a6619842c6859300fe2372b44c07b06c2507ab43d41704620cf429456859dea09447cb5683837a06e403b80e8acef01b49e556718b560f0c3da566d860201cc4a9551d92ea27740fd8a14a85b01fca164f4f9066217279cc07f0cda5472798c0830a9d3c267848edd04b23bc2784c24d04a23c62672c23719c939be00e801f0cb6325a71dc6671cdd38be31886829c0b1e142a54df9806e38146fc80ff01da36f40368e2e9c0b042c08280f91b4a01b46f4498b90a6254e4c5895308be11d47aa498b9e623cf42348f3892a738147ac43018c72011c248898a806f254c01b8f0906023d3c0228e3b006e09546f98105006d3d3e4a98301006e06ec0db81bd037200ac301809505fe3d3c4a281eb12dd509e29c8a269e9f34ec1be83770462544c7a74f09842e08647a74e3b92a6383401b93cb01de3902702c45d1f09254e4a98301006e24ec1d58399074218c439484950d06196c3308d3b05aa0114b3682992ce20eac1d082d5184a0e641d082f905ea103463949539276254c70286671e1238ec7b994272a2538ee18089531c0a199c49d95131c7618ec02289e49c773c2471d8036accf03ec7144f09806e042478454278cce1a242c683a10e3a59da784c03712a6381489d80fd1bd138ee12a800a9c0b3c247028037037a06e407780e11c753c261808953043224ec0dd81bd1e1218ec02282311a7600aca8983711efb06dc0dc8f35929e25e40f689e09e1300dc18089531e6a3c2410c89b507560e6414c85970b0a134c6249427095e3df2a13cf3d04aa3afa784c269124a509c784551d91462372a13c1091efb599c6f94f3592a60eac1d081bd03721984a13942e9e133814136800a9cd71a24a8e49b5837606f420980470055254e4da80371cd6254c08480369cd737d41238df2936b254c1808037075606ec1d081bd042e011401593cb05a604246fa8de9055226d24d2c217008a00aa4a9cee91c0a0c0401b81bb036e16142c981bd049e091c7b9800b042e5074022937b013e00ac79a8e6b1efa14b428881c112a5249602289a4860300dc18089251e123722492c925006e04246d256819e8a39ec142965d1f6939ee769937b1cf559fe3ac87beacf71d643a44e6f8432325a700c7970a9d325e31883a70b261a2430c87990f2e1d22492c3011e1200da180c925060200dc70681011ba10c06180803712760eac1cc86310e52380414c8e6f1b4a325cb3d8dc51bb219440de81bb283a370401c83ab074203bc6e68da92cda0b54a8983472cfe1e5c6f0567f8d06116429b967d90a21e646ee4c979bb206f40dd941d07560e84330865f0cba34ec6dc82d5009e0aac6d68de11b8a37042c685850b2637342a585270a1a14dc64b567b89121a0a700ce6f1c01555e61e8b2903de2e6a737d3cb1cde00da700c3011b4a24ec3948631006e555c361860707560e8470093cb05b250ba700c3ab07420b54b368e00ace70dd4a895557873216143cc87be860324ec344871f060259ccaab5679acf211ac2308f38acf33cc423b8f54acef582c37256738c621b0c32d83990b1a0e842c286e50f7e1e4c3eb555792760c0449280371ba21a2412682531de23b3c10c86670c762694aab8cc3802e1862180c925006e0c0466181011c19559624e8852aaa3196c3724cc38cb624ec344871f0b1a0e843cb8e5e860300dc492893b0d121c7c1cc83ab053218ecaa881bd0376507410b85850b2637046e8865b281637146e683010056186402782251b5a149c28695651b7201ac3cb8dcd1b8a06dc2c685931bc2152c66155659b9a37140db858d0b26544c89d87811b5237842a58065198714dc3fe8cc3024a2e1a180d40b060127961ba82308603005c6e68dc50c761c7c2c6859304621e5c6f0854b0a6e28d4180837f13c955460de81bb283a1164a8095512aca3742aa8c4592aa21184ab28f58aaa31164ab28f3c9e2b3c5423c847f1e693c566e484711b81) (q (ReplayFast.packedGroup 6 0x108c0de863b051e08b4192965d0ffa014c027852b005a003c025821f05be07542c683a10b2637a4b418083244e1f6c2a7862303ae01647208e3f1c4a39347198f1102c2545a0ebce9d1d1e395474c8ead1d521884018850d0e7a55aa0d8c8d10ea9016602c80eb1c11016602c853b1f423d2c7408621006205869f2957880b306c40db81b900b2084c10a899b12aa25f451c83bf03ae1e8413b405980b203ac70e405980b214ac0dc880d1ce639f47318ded1e221924a8b850b10a2103c051886d18120584400480d81d6383470c8dfd1e22545c3f9c73d0ffd188e2c685930a9e00b44d58dcd1b5a36946d88da91bc2103cabc850d022a028c030853b101a28943f941bd83aa262c0de8dd11b66188c0ea8bd12d0636a25e8c1d51b9a37a46d881b712a60a4c49d80d1009201342658dad1b8237946e48f15032e177497f495381da36920dec1d5131606f44a9800f00ee2f44075893b1c19254e0ea898b037a06dc4a98bd101d603dc7068f730526132c0684de9837616342c981b900f60db4b3041bd84ae07544c58de9037a003c0268df301d6254c71441bd84ae07544c58de9082608640dd81bd005601dc5e880eb127637ca6f4c2571d9a12044c5858d0b263ce40dc956498d71434098493b836e06f449d4c699df2092476949a59db20924782498b934a262c6e847ff8ffe22fa5e8ce4104ae38a2570c28f0d8526d607980ff1bd126964d28ef104923b3a4d2c25104ae3ad24c5cdb9049636ca4abc72b0cc238ba4a9c1bd03720b0c06f493b8526032a44ec63b052e08ba0eac58d0b2606e476081ab18d2075410c8083136a153c44e893b22a2262a49dc219037606dc0de81b9012634ec015951306ee3cd2492c1eb03ee251244ec66106030deca8941d59d8206ac2c6859303aa0c047009278860331a40ea8415134a3b040dc889d124a0c0449d848b28c24f2c42984751c1a03b4720493b934a22740dd858d0b0a06f40dc85e91276214c049802b12a6177c77a4953836e06e44a7c95903d625fa49dc46f08ea3dca492cc691d8206ac0d6858d0b0a164c31c8047090e154c69d852908aa1e542a7489d9c8a3b32180c94f1dc1075663493cb18d23b040d583ab0b1a0e840ea89250602024c69d8ed1113a1cac3cb83830fae0c5437282dc913b3b4469d85850b1a17a42c9854d075606dc1d083a7037a0b4c01b951b28fa032c35b86bf0f2e0dbc75287db07062f4477491a71e090c0631883ab0742026402080370e56227418049258c620eac1d084950e52518434180370cb60c061c182dd062907566348ec1035606b40c8895308b2024c635830103aa1ff4492803683ab165c2c685850b2624ec7428e291d9e3b0c72c8ecd1d6a04540ea85390c9a2b8249dc5930b0a149c2c6854d1d42391449d8ef11d0e3b9472d864b022a4faa49dc1b912ae24ec125894f1d3a14340ea8539181131ae0dd81bd092e507473b49539d8206ac2c685930a9a31a40dd81bd037231ac4298953060250740b289571c8a118c7084c699d8206e404888531d8206ac048806d00e201cc634800f035a16142c9966d12a639dcaf8809f0a5131ae0dc8ef11dca3bb4234885298d316342c9854d07560e841d381b91cde1e5c16e836f1d4a2f447808e2b2b1a3b925e8cbd11c6e3d9c7b08f55055e0d3429d8c6a97a316342cb85850b2606e46348fb91c920d3429e81d517a131a60dc8c691c7e394478ec539069a33ba634c2af18d22eba752c58d07560e8416e85930a9a3a647138e871d263a947568537055e3232645c5111915249614b892486b31cac31883589d8316342c285eb1d813bd6708800a9da306ec0de86110c2600aa760c1b7037217c273bce771c2203ec750ce41049638aa73bd667001539167c2824b1dd93846774824b1ee5375633186e892af3d641258ec0929f3afc1258f3c927739cc1258e588ffb0a3cb0a44238372253c7bb893b08b2108c7a087fd1da200fc31789571baa12542458f891f2e3d74325824b1dea3844750925b10e24f7443c8e77008606b4aa94e118356264cac0495792ae020421187fd1da224ec24e824904a63bd478e845701e639124abd6770ffb1ff40228dd5009603fc70847fd9f560d0c49d845912ae3e5c4a78f771f1212247ae84951baa017c7d58e770346108c7a0850d0f261ff40014fab929e3ddc49d89571f2e12546ea84891eba108c7a08f8908b23eaca8b886328b622443cb8fae92af085c2118f411276253c7bb81bb0b1a16142c981bd23c637542458f891eba505c7d585250a165a144ab8091034e00ac750965b284d5a164a78f771276478c6ea8f8908463d042458f5d0c96188410b8459037606f40dc8e77007a21e4431945b24b63a84037802b0c0608c40d583750309505e8f1809f1ba9478e33891e31eba1054b459684a3c7108c0408671127610f424e4c438c7e505a211c94f1eee108cb4b8e108847253c7bb893b09063d742488dd500be123c7cb864b1f1211640dd858d0b0a164c0de8c431da25074029864123c639dcb42807700f63914750854d282e14e42118fab0a52143c51251e398863b446a3c64100a6478a621c94f1eee24ec2488dd5091e5a3249dc93b1a8e310c722807900da5a3a621cc431e82253c7bb969701da3842b47cf5d2d223752621c1b910a6310c6ea84771f11310e49d80731eba) (ReplayFast.packedGroup 6 0x20861f4882091bb1f9446e412f807604ba36ac4810da9377624a94708c3706dc30d4dd988ea5512365c0110d95266e31e899a9b830fa4afa40a78c8e029a6dec05f2d2536e61ea95d690f300f443c4db3823a557251dc3e7147522761e8889c9b6301dca9148c78b4a231a6d6c65f2a75369623b9516850b00f41424d9f878258026cdc5b92b6d33ee2d895e8912f01a444b4cef87e24972447c1b7111d07960dc81e48e2f0f240e6438b8c760e2a19bc3370e2d148e31e852299931054b45442180a6108264bc3cb2c5931ae24994f698d301fc8a84c0987e2592a5e8c5d10bd52cc611e833305312c260e79657019d2b869c181cf0152051a51dc5c72b5928e62e783f90fad26ae2d789a589e2179a4cdc4330b7a59224c9c7690a5125f61e995e692af160c0e849558dbe035249dce0b1c12166246ec3e30d9e0bc446448bf8bae0ffc3eb489d8ec61ef2439d39510a521b616a82d90152573a426c5372285203635f873e90030ff436f93ce8fe71e0ca9f477b87fe175c06a87d70db654fa266c3ff27710e2e025829704650d5e26084cd0b310d561ab838b06a91b4634386d0825f143c193812e8e2f0464a7c46d58c424f34a8b452380a2148a053c61d014d1a160378117034e062a311c6230d0a0964128915e8d0b45c412691648c473f947f3824f1fe117767f282471fc5165e8a5915f04923f9a2c9c00f28050e9e26386c0873301d40c741d78d6e03320eac65f026318c45484061803e51ca01bc4830063131c11e402d884600b4018813103aa016401b8f0900ee01820eac1d51e32095c75d41d584b259a2098c03103aa37e46de8dd100b2399a030c03100c2096407a8e4080c300c478c825700c23aea018c03100c337e402cc04b113900c60ea80310cc201646de8db30a6607546f28db10b1a0e842c285930f321e5c2a78dcd1bba37843eb853b00c21ca438e8dc90bce37642ee87c71b3501860ea8dcd0a7637942c685851c5e01840988dc880c31164244848f1b8a37040348897007e54a202cc1d5006219842cb858d0b0a164c02c8ebb0a663a1402d87990f2e153c7668ed51dae067429d80611c5e11640eb8489091e3b0ca2c8ebe83af3b3476c858d0b0a002c098c5e70e2e17746cb40619d9a3b642c685850e521a0400585e708fa17746a6405984a6018402c83ab0742552caf0808280b30e842c680610f863cb479085331d16083c33082190c620e9c2c98f2911ba1e6432787c71e1a15547928749082214f439e862d00b1018633082191662325a02cd4db14761a1430c4031acbe3b74b378eba805b108c018879900b2018409881d7074216343cb802d0d9a1f6c39589a50bc216141cc87bf134a075c2c68623070617ac0d28d9e8c4716141cc87bf134a16342f58d2c83af3bb41248ecc82631e5c01686cd00c20a3c3fe800f0e560eac1d093cb29e100b6395858d074200b4344865b1cbd00b603080590c623be46348f8d1f7209243fe828f037a39ec016822d1e8a597419284771f6a1fccb40406191ba018431181d512ae04c42cb96830b0a16342c98e4903ae0162311d227003e38ea0ebc0eb1c2901863cb858d0cc2164c0dc8061082a01fcab993ed2d16153c0bc899280c314cc2c9858d0a9601641d086cd0fb601840eb8f551ece3a4c7b5853b033a1f1c67d837b1611075e02c968312ae11643cc806101e639447298e271c9a1f1c39e877a826306dc149893b01a20134265849880c31984b418059068e544c00780610f2e3944075893b1c390186b4185970b1a0d1c330823f058a544c00787fd12ae116402c8631074216142c9876d0fb6018472480eb12763852030c661068e544c03d8057003e55cc03087c70ede3abc327876d1ed6104444b88710cc208641d385930f321d2476c8fbf0c32083c31686852a6501862c685930a9a04c40308f550a7635f2098c58d0b26153474c8e930a6e35f2030c53d1af9016631881d5074e164c02c82192d06255c3308da908b21e5c29987991bc236c43a48de500c204c41a395732a2608fc6e2801f1cde0a9432a88970c32376443986850f8e213436a413183aa1e5c6f080590f32377439e83a10b1a1f5c6f285331b62164c2a7895708b23734098807f1cde37146ec87c70ef504c633093ed1b8a14dca868dd91afa1f1c6f2405983aa01646d88db91b9a16341d083a70b261e5c2a7836f1bc20d3429d8cee80b307546dc813103aa37340dd81b90f2e4dec0d48de11b66195c0eb83470c463704aa98059007e003c0c385312cf9188e0dd81b700a20dd40a641d78b1a164c0dc93f9031201f42a5413183aa373439583990b1a0e842c283a70b2636b409881bd1b661e5c3cc83451bba14a42878327198a37943eb87bf19921f7466341bd80a61ff2098c1d51b821e6402c81d51b9a36b4286803d081e36e4108872b0c62377431594ff10c621a446887971bc2195c39e88bf0ea21fd419387ab0d0a2b846d9405983aa373422c845d06b23712018c42303aa06ec0dc81bd043e18ec3fe828f009e012cb2e800f005a014c116832500b200c44d58dd11b9a36b46ee862108ea21e4286886927c650144689579117e36c439e8de106ca06140c78191281d00c60eb86231ce638347ce8f3d0346143431581310061188e1288f111bea396c77e8ee12a2e068c63541d79f0a05861288eec80b3))))) (q (q (q (ReplayFast.packedGroup 6 0x59f61de8e08acef17fc3775519aa322902750cea105e634a2ad9c5b72b6559be64786cf1afd59b60af960aacd31acc3dd5619ac320e4235cc5bb0d71599e1cb9578acc30354164939aacbf1a4cb11565d84760b7235cc6b92cb71d7c3dd54378b761cfc3df86a90d7250dab2cc65f0c3159263b087baa50b0fdc942562d824a04ac581484190820e42b0ac6930d361cfc5ba4c6da3f231b41f38ca099fb336c3f58cfc993b31c43f58c9cac2706e43d283ff0bae4e6c06a82db03c63e340c5811d07624f9616693e4ac170f9c3b9948d1475580614d95f5809657ce31a823085730c843ad84fe856b0ae41c682b48b1f4fc42c7944cabcf1d943ad8e248b5716ac09595f8abc305b419155df823a0c8aaebc0530069573e19b83b0ab8f004c00d8094ab6f1d9430c55ad853e0a6c8acc04b22b1568601180150199565620c84130a491d5e05b8b7e8ea70fbc18593e68be71d5c2f987529c4b1b847124f2daad63cb4067558d876a09eaac5d06f20c21c44832557985b20b5403b9478aad7006400780ceaacb0104a38555da7360fecaae840c81bb0fec06e555d8592035206ecf8901ba01bc0ef5553896e5684afe5545917a1b4aa56d4ad1afd54fe6ef87ad1bad54ee34e8d66aa53022457c552384c6030492747b1819e0742135c26b0f6138ce7198c3d05fa34a2a8dc15f02b6304a9f8c42927e154664f387e11489543610d821905a953de0709658a9e318ec36147d18ee61f42a3ec7a92a3151ce27e85b5085214920bfc6070d8505ee0bf817b0055518ea15807b05a5516617b830318b550ae16c82d3284f199ca89541b8b763bf2a0cc5b52835505e1ff8ecca81f003c07153eb802202529f2c0af28314f8e0088e509ecf02245654f619ec23d9c07580f72201055e2df81b72bfe055c34480d4941706dc9d585bd141505263b485b902914ee61fc960a984f309c9dc8c70a7b3048cb18414982924e4a2bcc25b25cd12e613d958b106a15e442b84b8a7730bbc1728c3ca75301d40c2538f87d21b3c15b533187e24e52973c3c11b3e53346f952858baa060c0f351f987ca0fa468051e382c615028d3c1b3103945462c885830a4d15de27282f307d21b3c2bb514385fe0c0c6944f21914a01047904fbf9f7e48e494290649f7f3efc1288257244522ae45a88aa82af1e8c45f80d50bae198c0ab505b85fe0bac6385037852e0742198d06f251a09249214287879a0cc41434fbfa062092c8234e27879a089471346e78cce1b9a0c0c5d50302079a7dcc019283d3ed6175830319391d762c480bf01650c7e281877f0eba0c7a7d7d0af04aa41127d5d05b20de093c8574fa1883a4c9a7ced1fb0f5a47e2143c28707613e5e835906f0f5a419a0ebc1d705313e360f18075272905161e68145018607227c4c095114a010c0e44f7791d24e3451d4f6ba94e077a7b3cfe72186040c8b64f619fce3f3c07890609e13010404b4f059e12416a4abc3cd1c9a0a3419e89569c43394c6f280eb1c41231603694a6906f1b3c34b84e5119223b438c85c1071223149ca88371e093d76a8f948e9e9718bc97f4f4580da40da7a0c06f03150d5642483549e7b571c1a84f35abc658a49e74f2d8026062a794d10320c603ac8b74f25a5da4ba437992ea9e4300640664f198f0e22fa78ac5c71b813c461fd93a49c4f030c14c47718b72389a3b7c76f0ee21fd4a154f0d801e507a784d045049642ba774cee919fd3c1606b82b69e031d8cb204efd87a256d277cc6b511393bd634d8d688ef7035436b877a82af4eac0ab4ef1873e0a82776c6b30e7d3ba611b8c9e9dcb01b403a81ae9dc305dc22485509dbb15fc2c784d89d0f08747434ed98afa57ca754c3091d510a763d48261076105c60b8829c9daf01b404c4e8181923a0276ac16d2bbd0e3e4228837046e0e3a18ec1bb063a4e9274ec0dd1d390e3e1a8838f05613b4e277914e9da30894a3f4ecf8e7a1ffa766d39501523942761c5d70dd93b069ca8ebf815e394275ad3d90d4504e609c814500551b4636880a69d5b544c16e4ea990021e0c36f942907fa097473d4ea587be0f845d94ea185de0c1464e4c7d8bfa31f23bac8bf0f0e1dd21d5c3a5072e0eac73b4e9d81b600aa09ac135005533de5658cf702ba2f4a18fc31f0e911ffe3ff82849343267c4d086189d3328f451f86189d271a646264e8f8f0a4ea2745cc171c122fda743c31d00553a1611b915e9d0316f40e84e7d8692003c02393ed093d39ee16a8e6305b1397e9c18e5f039d39de9db9595076139ce1f083dd17a5309e17782fb184d39be02588d69ccf01dc0414e6380ee544a72fc049019d396e0e793830092528a72cc0610c3200940714e55991e03646004e5183c64e5403a80e28da3229c45e86d09c9b0f3419893309c8b013421d47758bae0ffc45f81e3272a1e1403a87749c8300840c54e3f899613e21a4c4a10692125a71dc071283d38de27c94ad25cd38ce18282fb18b538ae45f8dd501a938a619883b08fb7175c1ff87da9c4f05240e84e258dc61862570c5b915c137ce34e8df29c3b09847d84e1987a6032414f4e1584c21a42708c04b28c5366e1e78d9a9c1b1a5c272938f1c131a5cb094e01884208bc02284a09bfb10a4295474d8e9a54ca6fac0a50542097418a478b8f021e2c30c4df3817609ea6f6c3cf270537a636c86dd0c31) (ReplayFast.packedGroup 6 0x3ed479a8e5501ca165a6ead5c71e8134b6022809481bf008400d80de9997018401280de9987598418a4c87988618fc6614b91843a009c00e818706dd20be35d875f0f790ade41780dd16c2321c9cd80d50f82175c37690b507fe078c45f8b911c660adc3cb81ab07023efca6b822d19961ae427c4ccba8ae562a65ace9d1ba9321eb30831298db55fcb0687ba971f047458542b7905e2d8406e82b7105e22fc06a838107fe175c0dc87a527361bb40f193e502da2e3a632c9e913ce3a725c8cd2904022e425c7c3d9292d2c2e3a28322905f0e0c15b432facc20c4215bc7c10be203741f988bf01aa175c9cd8f8d03c65b6419782fd22760adcaae9661078a0d9416d87970316004c1158353812a3efa15bc32f2db203741f985d703c605649cd80d72dae0c4415b840d078a5b6a15bc2fd01aa1b3445f876d04b63c64b6a831907ca0adc41c884906a50cbe5c881fd161503766c180dd171e31b4197880d1b7235fc18287e51c6d0cbe06e8c6d279202d46329631024657fc34996410e9658d45c781f7065e38cc6bf87e5196a321c5d0882f177d321e1eb81b70f460fec9db964b143231542d383b5190d32d618987e52d7d31b6a4f8b8e98cb52a45c747d187ce1dcc3e8948b06a10eeead996a8838f0eec0e34be98996002a2d3d63102665aecb2741c78b4e071a5c7c32f1a291cfe0d981b516410cbe1c18be901ba0f2c19795b10e7e5904aff8db927925b3c7808297081a2aa41f682f32b661e64b54801b283e3e247df473f865e56c45f485f12dae0fa41798379171d0cbea2c80dd17d21cfcb2095ff2c624f24780874b0d26048c05a8c6518da52541978f6698db0f2c1f7840d1e0258c4b2081b70f460de419b83b12b660af4b54811703bd0cbe110832e98cb4f2405a9631024657fc34996410e963c041e58757155252547b38c650c360fb4578c31108191d5e18894b68e7f03745f483cb2db21cfc1bc96d506fe56ccb6d962d0eae583a39fc6932c2a1a6c39f81fd15e1319618c83b92a4e580a5f4c0dd07062fa2609c5b70a492fa61e5949316160fc40fe840d17223c0416f96412bfe36e4b1893c919961d2c3498c5b024602d4b64832f87720cba418c83104f103766c080dd1a5a319453b8b61291a07dc1f183b7182e5a5c203885910b64e344758e8b270e4fec2de8ba1177e1a6446387b528aa302c2b8874b06f605045f4939317a61dcc6094c6581ba34b46bf8c6507f6523410383b7060a2be4b25837b190d319606e8d2d1afe3a8410083e3076e0c14203885b11d638245bf8c6518da4e1c9fa8d5f118e0e0465a4ea181ba34b46388ea1062a5afaa55c6370ed5527e1008b7ea91b037468a4e939a2a33fe0fb8c00999b16f409e96bc96c32d8410081f716412d865b081eb17c1321e1f18cf11af2217e42f8a3a98db34b418996be98cb0374a4f4837876e231c9d1945e81bb35fc06e95b1106e327c1798c6507063a4a632d5b1193e1b3c1f8837919fe3ba46368c6507062c32636ccff06323332632c3e9291a52ac6cc483781ba56c46bf8837190e31b4a94938707061f745548c650d9e0bcc27285a90d2e15dcae4871901da0e249cc5529870617c2643c7dd06ee0dc455485f11f6a1b3c1f4938718ca139434b95c911920ef42e58bbe98cb2fdc0f88af0906f35fc06e95b1078e0fc420682df06f254a49c38c6d07e2321c41b837f18c920de1f887dd106e0dfc65a4c87a70e1f741de95bb190e59bcae455bba70e1f7441b8d56aa5331b41c18b8f87e25b54b6b86cf046e2e3c18c837f2db52e3e5c794ab8baa078c9ca815901ae0d3c42582b4971f2be40fe948d171d03761c180dd29553d9e5df81f115793a4e58681f118312aa65d981f11551186e5e981f11595037606e861a999b0dfc666461b86fe32ea06ecd7f2dba0de46c083c9296e0c4406e83f118aa1f7434c8f6706322be450a8a192a5256ecb368e931ae6186c6bc4f67864a3d9c11090b72c1a4112b6ecb7f03fa2be2b6dcabd03fa2d22b6cca9303fa2ccab6bcb3d03fa2aa2b6acb5703fa2b2a749c6c71d2652b427c90949d030f4c74056d384a24a32b68d47928555b3e6dc94b6ad9b092c849562d971258b45334b89824a2e22b65c5d529f55b261108c5aad8f55fcb0687bcad8b006c0a956c3879656cab60c3b306595afe073966f26053bd67498ef518b9186e2ea84fd0b7a3e340f193950c36051cb2a96bd818a072ab5dd6571d395ae61498312ad6f0edcae456b5809a528ab59c77f0a06152ab58d06320ca11a482f56af8efe1e2435347438cd21d0ab3bc5fd2ced5ab612d83b90ff552de1e494b69c331adc70c56ab8e9e302a3dbc3bd0f6d5aa6b18965702a55a9e06181d0aa770c6425c4d699d2635a462e869b1b393a4ea9d86971d2554eea9d8c5a901b0f54406551baa362be2b3fc3d52cfd53de011801d29ed5a0e521968307aa0ec2b52c231014933f667e8cfead470a6434496a18c761b02b4fc023003a037ab4ed4f92d37008400d80e2ad331e14a7d416787aa1afcad68166ad2f2f841828c16ad270c6419556918fc23602b47c3f5278552361f387d10ee6057ca46568d8a4e14a43b28436ab1f142c01c958ead170fec30686130dca5432b42c60d0c261b92b41c61500520c8ab40c02100260332addc74f0b4a04a4add47d18b8e1f425c4c1291711)) (q (ReplayFast.packedGroup 6 0x4e7e08781091f89349e33686189a4334842ab8d269e53013421b4d299e524e7c7f781012195133e2678d28a8d30db42a5545984ae09249505037879a0cf481b54579e7a3d7683a8f5d21353a2e745909b049e413a9d2c07d03c14e7e07780f51fad4c7e1e8878ea603008400980ce8237046c0a752ed848e094c82650db842e436a768c3cd05363b4414f52658b7e1e3a8f4cfbf196a3c6c6df916184a23b7a3b8c3cf0ee1450ead08298827304e49c1513d809a10e279ecf3d263e118499e50db84360a6a7b3cf3d20ea3d7622f90849e7b11b423c930a8b3f167c2ce8d0892af0bfc4ab4ef58c761b22774c69300593b062df93c901522c22745c24d04b24a9272ac633087139165b380b91a1d3906a349457020e04447e74e37a46e4a0c12490629c671abc359843a9c5338a48278247207138a6129824d2451367605c8b169b3310dc00a861898b317f462c4c23867a308a09ac0490269365e99a935508da42426b3c639086534a631c8e449a4b01cc67ec045013133de05d80b71635332e0228ed6996b0ce47144c9f993e32d41258257209d32d681c82512451327e932909b04924a9264ec0b916512fa617f8be8984708f419f852a97d30bac17b8c2297330ab415492a895530abc9764a4385fe0bac5d44a3d83ea244a4cac2fb05de2e624add10304e648da4abc2f717350d461f28350910716842cf859d1ac520e62ec8a768f6315fc0904195a3ea418c0ca91b28eb7006472044b984b612e23a0c01b001e0552388c75b2b6d1aee2db96488c370e4c3eb439983720da40f3432fac82220caff42cd88425834a6b84d4856f1614b2f802c856b256ca5b411d9b824efc70440dd823a186c06e838114ed037630d9143023a0adc06e82b507f20ff418a80e51caa0e1416695ff2c62290c0d68fe6859b047406e82b507fa186c8a18315065e20e215ac61b2286047415b80dd056a0f4c53b8741270e26541668e37065e20bcb2b82310d7628f2166c61b023a265415a82b7270e2aa46dc832f0c36450c08e8d1503ee0ecc7398c19275a3a2a15ac61b2286047415b80dd062e35fc166839707ae29dca4282b51552327411087b106f633f416d89571a4a33341158a3d29ee1c449e792410dc62fa4169922328d60d341cc91de97d355cc40a92330a7a477a388c4a90f061e5c3be87951cf648e4712923f246e1c1c33987112476002c31c84cb2462563c87247b18c360c5c8a182b724864c041158ccd1ad10b3630d9143056e319418b811d155232741109243132a35fc53b8a3d056a06dc06e87a505b61ec43eb93cf0afa4e0c0d681a92062477c07995372296255c16696408f63186c8a1831724860adc06e87b10f2e349491c85bd0e0e1c440e78be92475327661e81f717412aa665381f7177d28f630d9143023a0adc06e883901ca39547198f3522be06b4b188d96932b047430d837b14ed186e1bf80dd07e60adc1e4840d06f203741f982b7079204740db8995147a0c1c9c38e551e6a52b427c91610706186c11b8aa8947b35fc06e82b7036e04741e483f306f22654632838305b6062451e8f67292a088489e91ed01da03cc07d90db202e002c04e818d099612548f4870723cd3196a6b9397039126563d280e5132a0af4a359497279d0b36a3582cd2a99290e72a93c9021a38fc8b6483981ca20e251ed51b19ed282e2dc81ce93d35a7c6658618930301d40c348399caa45e23d8c7830efa0ff43d28f010f610cbe3a08d1503ee0cba3d8c1b707ae16fcb20875f276e50dc73b8b0b066e008400987b08e8334a40fb8c1686d30da41d8432f8fd6306215ac98103ee27a208ec11d070203741ff85d7023a0adc06a832f296e450c9cd913b117e0ad494687970e824bec128906e856b0adc06e87a5117e03541ff939b0bae1b340ab832f296e450c505811d03c605b41b48a4307a63c640ac80d70eda0ad43708839199a32d46328a410fd628f241ccd250d8e359ca5684f91b3a316c34e92e2856b33f48a18d97193a0ad41aa8838993b327464f4d9799fa3ba411b8c9c948706dc9db83b10d1e290c9f2411d81ba0ffc78c87a5056e175c19794b703c63e340db8b8f023a0e141e7961307624e94760415787fe06dc3d283d7276e055a692c6c71dea13e4a5692e2865f03741978cc2948732d451fc0c3027a0722505ca0b148628fc4f496b7148628fc3f589e8971f0ffc78c82db0315255e6cb8d250fd636621b4c369171d0cbe06e88bf01aa198c1ff85d7056e06dc1e4939b1f1a59844ad832f12ae3d724adc8bf07920ffc2eb81e306ca3e349cd80d5036e1e945c783b127ca542c0e482db28410ade06e82b71e7a1f045b0895b28aa51648a185d70dda03549cd90b5117e0ffc0f18f8d0efa4e7c0088e51291a38929cfc16d0cc605c474e8cb528ea02a4a8f85ff273e5a92a46c2290e82522e3cb8fbea8d3515c7ea810520c1516679e8b6119860372a2ac9590402279a4adc95b040227a279ec2b701ba0fcc1e395b1081a0b7c79e540f8e9e04ac8084f3d86f20e0c1bf96db2daa5b5c2f8831907ca08dc45f80d527361db436680d71e794fae03a9469031d3ed603693eb01c11d16008940e8e8306ac0f146bba9ee09743d587a505360a6434986bb0d5655e401686e307625a0c30c87450e821f5c2be87be9f13004400780e09d430234b584e3381ba) (q (ReplayFast.packedGroup 6 0x14dc6a28a27036319ec30c4037aa6200dcaeb845928224dec4c94037836200dcb6d55878cb6561a269c4d10b2a160cb6f966309b113462ca858309a6016426849938b0616444c95531aa6206c401b8dd31eb611acb6e5531806e06c4a988dc708d2373aa98c46d09023d5a0d8c037008a5bb4af995d7036254c47ad41b1adda575c02295f3036201c4b8197052dc63cfab82c45f08ba3e1ab81c0372dda575c02295f3045606c4036828d2e06117c72180ed1c1d5c0ea988f3eadf71c141558c90addf3c4c1278eeaaddb1164b75c38101395b8e771824f1e1506c60228459013100de22c81b11a4a00dab70c3ad073608ac118863b053d22deb7e82170c82349c351cef3049a3c6a2fcc5950b0606f4b3784d6836306c4b7e96fb1e7e1164a08823d2bae0cfc7cf85910e960cf4ac141b1adf6116423f84810bf219cc12881b129fa3b8a0d8c415087a1ea42ca83af0b16160c10b805308421904aeb90fd047a50441348d270e860c9433284a90a125b8c7818efb1886556477f88b70e7a06c22fdc6870de61a8a2fcd6fb087a116479d95d728221da4b754037adf65bf422c8dd31b86575ca0880370c3e1da46ef4037adfa374cb7780370bf25bec6e1845928221424aeb83252dc222dc4688755067e377a01bc2172df6370c3208d271b76084487e86651bb6162c20a85830f5216541d787431bc6191422c80532dfa374cb768dcb006e5b846eb88b50d0e17ec39e8c431bbd5b8687e86651bb608f4254842104d21904b7e8dd3075a0e6c01b80a1053e375cb709558adf75bec23c845908ea34946e757019b76093c6df56ff9e2e093c77756fbadfa5bec6e984591a495bf610b86352cb15bee23b8f86add31ea43d286652dd25be639386e4adef1b947d456f5806624aa693c7a90f4e1054693474d91661d3434f46958d2a0014a9956f38e2a1bf479156f188be0a121d3c7a90f461bc438a870b1b960e9c6eb56ef9b965bb623d8dcea9e31ea43d180031c3e0a5ca7855218c4211e4a9056eb8c3a187c7d68f7f006e3d92b74c7a9075a0e8c3d28665052a0b4c37756598f521e9c20a9658adcf012c14694a2adbf1cb4b6f56658c423d42017c02f0c3a5992b72c4b528b95b8e7758ee31dce00dc77b56df8f521e8cb6f56e18f521e8c37886f31bae5b7e14794f0adbb3e1c2368dceadb75b6c6e78f5708c23ceab6dd6db1b8611ac79956db88ba11dc6e34b61ac8e2d82b6bc7890a9554c6a98845f08d23ceaa98cf5708ea3cca97fceeb00d63d4a886c1a7290143f63d487a7042e104c3208618a1d7189428584ad083d42fe325864d1dcd3116310861f1e912386a0884ed28750b461e587be81eb13c4393872301a2238488280f501f2433207ac72311c213c406884f301ea3f6439382d109e6332c87b9105048e43aa470c0f52dae13c406880f511c21c7c2799531217e43f4068910d049e311466590e2a21b01b4a9e910d08be11a4889510da22211d488c50fda17e13c406880f511c213c406890fc988b311487c50fd81f2093c86050bf89e613c406880f511c20b4467e825501f242fa861c065252d31161378c44a16b09bc8744cfd80e233f2470c72709e63f3ca9890ff2db61c9c279953121fe1bc4278871f220e187487e90f105a2430c03291030c961bc433a88a728b65444437910c85a301c485a82d101ca213c47050fdadba440ca9890ff0c9a5b7c2ec8675114e516c92d90dd10a617442f585ad2dc2025c21a8191034e43f497f90d4adc3011412590e4adbf01bc86e91032a06496ab6ed53121fe5b6e234910281eb13c406887230e4e03d4085910504a243c2885c63d272503d627880d10e461c9c27986f129fa44ec88590cd01ea4412885c25704b2439487f966b047a192c88590fd0daa440ab6cc75b1ca15b5e27880d10e4e3f3c07c8fc50e463f6489d96d5849e3f32b64c3c903915afe285862b0ea95af619a914cad770cf4a6b56b7878e0c3420656b183c6214aadac3d10b6256d2b52c3f30fad5a7e2e883f103c5088e01d862d0445456619f9158aae301bc0219570aabb5574b4f908e8a8f151cade569fa62a11dc9a2555daaba42942309326aabb117423590809173557445c569780da025ab41c191013959be14684208ad7067429c856aacc70a34737546f8cb251ba414c4b50072598c414566d8fd659263ee8d1aac6b00fc111562d87fe078ab0ac8092bed584e2d795aaab9316bcaf455bb80e6026aadbd05d08ba417aad0d03308ba40d2924c4612491565682287ad2081282e1e48a0aab1f1734ae955798e825552aaed413084d16d62da8524aa9b427485287ad214155262d695b8aa5316b429285870bd5549e1e587bca72716b49c9551b87f6175c9cd81e302da3a72a86c6b30d7547661e58eeca06f0ff49e74fb18442002a76ac65f089d059e12e830902cd1aa63548fb08d63231c3a786b0850f06dc1438583206d1b2e0db86ca905f0f544174137826e3b528b1c5ad17a10ace1f282b290db54344364c6787ce319a71bce291c6d052e3b4959502964f6c8ec852a973341d4238909a95532aa48b19191055645ba554cb9915524a0aa56c3c10f65082e1058908947b07ec51e417982f25522a54cbc714762f9a2b0c55d0ac2289aa4fd06104924a0289ec6332279525631e843aa91b3d8407a80ef01fa3f52a42c4010761) (ReplayFast.packedGroup 6 0x245e3258671005e10f401b87a510e2370c24d805f04a24a5c771887700ee020c89d82c3115e3d347a38c791a861b3c3e396650ce921c6022880f80da125c04c47518f521e9c3d182170c6a186432e86790d82000a315c28d031915ae01c96e4829712b42578e7900b237c2017c7a70f461b9c0a5802f1e7e18ac6e98751087a127401b85830f4616442928f9f0a1636946a4886310d2516ca0288910ad63e8c74f836d1de6093478d96df1f4e1eb47cc402f8c9618ac3a88037005e370c12882591dc63c2c51a96df1e8e3d0c05388a728b6224492d8f4d06da3a42017c7a70f4600bc373c63f06860cfc8a8876a805f052c3a8862b087a12743258621006e1e9c2c185910a4a00bc349863b2dbe57043738ddf144e36bc285824f050a27ec6dd93dd085622a492f8dda8dcf1e8c3d282591e4e142c36a8d4919ca352a017c7510b22160c292814b0c5610f424e8037005e1b9c6ef82591e4d1b9e26987a30a1635243d68de70f5a096479744d39bae096478f402f8ea2192c315802f1f5a375c6d2891710c500be3a885910b0614940a5862b087a1274325802f0dce134c6ef46e7806e16542c187a30a1635243d686e70d321a5c6238ae91a6d1b9e36a8de6805f1d442c885830a4a052c21e849d006e1e8c51a802f1bbe142c6a4953f1bcd00be01b86e71f6e029c45488a727ba516c01788e71c3636c472746e78c961b5437887070de61b9c7de462b813e1d440a585830b2214944388f3f1f3e18ac01b8d531cea21e44349405101e3a7c29c8d6490e31d442c885830a4a011401b864b188a24bc7a4887124b656047554871806e21c49ee88791aa3354c73f492f988a192c3a885910b06149421e80370b1639646a881590a72496c2a6887510ee50144578675125e363412787131e0d36363d187a51e163cbc2858d8f2ade3632497c037188a192c3a8925b10ee22bc33a8875280a21c49ee85390b22160c29296df1aa624bc3838f431aca39e26a8cdbd1cb231142c885830a4a192c0228751006e1ea43d28f03101e3a241278d511aa6395c43093dd115219d405386f1278a3a9a781d5811d213a6e29b8f029cb321bc6dec14b0f35354674696df1d4528d639386e690e7311432595028ea321cc0a5843d1f0e3e4c32587510f2a3e442c885830a4a3cec7c38621006e3e546a88e71050a4f7445486750e0e1c4c51a4d519f0e00dc3d195c10c763e2c38387ad1aa2354c24e47518f2a3e4479d8f87006e36f43a88e591ce2373c19e939704a209647778f170612552a72ccf3b006e160c2c88045013e14947c887511ce2555419e81ad2d891d4637886210ea136f63788f3b1f0e188401b85830b22127404f85251f22354c3a88e709aa7011419e81ad1907571c0a9491b806e19d23a8d3cd05091a56310873d0cea22a49ee88cf2a42109420f87510d2a375a439c8730de219540a580371f0e3cec310891b1d363206a81889692373cec43986f102963e1c6408dcf0066188401b825912363c5ca2e96df0e4e4f747c58f8f127722a4053491b8b2a162c2c1859104a209647778f17102a5b7c2fe8f8b1c2224ea48bd45b1b7921ce48b8c83123600dc2c583a310e6332c2c583a3006e21cc7c78dcf227609447774c839236052c21e80370f4a3cec7c7849d008a027c7c8873d11ee57041188e71064a1ffa640c0451e76188432a80370b06164404f85251f2219d445488a727ba516cb7888971ce23a6c19e910c95d30a3426c40659c8e3d0c03286212ab51b9e3d487a5058a1b9a51acf172dbe3e2a513cdd72dbe36fa48dc43d0296246c48b492f9f823d44b788e8292371db401b87a51f2a1f1c37d8d53093a027c3cd491782963e1a269c2511dfd052e48b8e5909a6246c2c5843d0b221db42a586350f521e9c2c182170d0219ec30c8061004a005caf9814b125e3c2c78b8537144e14342858e6106863c9a497c58b087a16443b6854b125e14dc29e8e9b049a14cc777492f860628d248dc4d3122e396431a87a90f4e085c33d861900c2005caf987972ce63cac1268f0289a7134c39796df122e396431a80370f521e9c10b867b0c32005caf9892f15d2320464180890702246a641c7a30d2e02241c0893299031ea43d296f6925f02241c0892e927712d449d4ae98ca2017c220887127ba2ba43c98c810dea3d0c7c595171f5932067a88f952a2e3f02574c72f00be1e8c27c8a071442176434b808900064e9c7c549179cb25bacb6e86352b0e00dc1d683a30f461e9448b879710220b545748c83190231fc1818ce58fba3cba574c7a52a62354c18180891dbe2ba41bd8ce4aa630bac79587c72a61245e33b8916aa633c1c1268f2e922f18d401b87a90f4e085c30c95312bea02241c08916add7396431a958702163c8cb6ec72f09a613dab31cf23049a3beaa98c6350f520eb43d3839b042e18645488017053e08ba72cd6632a621ca4b6f80590f521e946d396dd2aa236fc31a87a9075a1e9c1d1821701de36ac33d86191cb2005c73d83752be55b766df8635006e0eb41d187a30f4a561c4088ddb1b760b541558c8318fe32043ee8de6aa6354c4b31c045092a5bacaf955318f32377c6e186350f521e9c2c187a30b22085ca988de30cba18646f385251b9e54fc2858a2eaa63377c6e18635087a00dc3d487a70b16160c2c882170eda14946e7854b0a16)))) (q (q (ReplayFast.packedGroup 6 0x12d47bf85830f461644736852d0a22312c6b186990ce921c601b80590c760a3c7898259049e372c775804510de5704b708f81118639b2208c269087e00bc032812d1eea188401b8f7910e23dec34386f30822381c25a88739d6a15aa208c065005e3de40968f7510e23dec3798687087a134421f87511efe18843258411006e0a34789873504b2093c6e58eeb10de3e0439e80a7115254cc24b8a0090e301940178f79087e04b47ba86210c9600dc4388e07051a3c4c12c824f0e16372c775886f0cce3e0440a8c811d2d21c6032802f025a3dd421e87a9075a0e6c3d280b5053e110477582511b9621c40768e3c8ea3188401b87a90f4a18fc4398f13051e38447bc8e07096a15ac43388b52cd609a42fd8f7b08823bac128875090e709643a8c09f1b9504b63cc802f00ca134431a812d051e3c4c02c8e0701de38f43d487a7042e1d4433080772a26186400b89e48ea301940178f7f09a218d4096880f1ef63e0c1478f130d2610fc01b83ad0746160c3d285911dd60b54155937b1cda14b42888c9b18f626e43e38750825b18d4032843f005e10f401b87a9075a1e9c1d185830b22085c7bc812d1ef621cc30c865d0cc23e0477592ff115e381c737828d1e260b54155824d1b96027c9bd8f7f1cda14b464548af8c4e15ac431945b2a223dc2439c065005e3de421f863509a221cc7088e07096a281a439c065005e3e0c032802f1ef2005c46b83ad073621cc14f412d80ca00bc7bc86350f520eb43d3839b042e196c30c801711ae04b4392829f1f0621ce032843f005e160c3d1859126f64564736852d1efe14443d68a2e825b1ea432d87a50dc9019601b87a90f4e1e9410b812d00ca18d432d89170c31203e3d487a30e3a1b02032c43f115e12b425780651f320164707406590e604b421f88af095e203c03280591bf603f46f54065825a21cc21f88af095e203c32584ad14261bc401b806490e704b421f88af095a12bc50986f1005e134401b828f1f32384c70896e70c7e391c43990c2942700bc26887a509363e647098a1311ee3842509c80f0f520eb41d187a50dca039c33382d2901f00bc21e913b10ee012c5098edf04b2203c6dd4a13809600bc21e8251049e203c6df48779bf6093c6fb4441858a199c37741b19c8638c41278e2c825b10fc01784d1006e1ea43d18217025a06c437884411f52016431d86c91c2e12bc43b8f9b0c96567243bc7a708ae19dc35344578d0227d2220c12d087e00dc31384ad0882376c019945d27ba22a422b8877021e3c8a43bc6351c22040c70b44579f36192cab04441887e12b40d8812d005e13442ca858b0b06164422b844101f63922220c4411f35115e37880370f521e9c10b863513f506c6096802f087e134401b87a90f4e085c24d8fa9095a21dc7cd863508ae3c8c3878a0d036234e222bc63509363ea431380371c22385c2b5886328b618d47088e170b2a162c2c1859108ae03c47244457806e115c77d806b1f1e54443cb8fba90ef10fc096802f09a2126c7d484ad0e123562220c671005e10f4438412d805e134421f843d088204b401b887709363e6437e84971a8124be146862b04564e84068449b8f521e8cb50412d805e134421f843d088200dc3d487a70b061e8c2c88217025a016431d86c9125e1a9c4fb8a07093612bcae0809f0a5a052c70d8511142524be21f8059005e1344147863b0ca200dc45784af1bf609641278da71bee570404f80450cd6052c70d82311c3e230e1928ece915f00bc268843d006e22ba328ce0f02123c6a096c6f1005e134421f84410ca200dc39a812d0bfa38444618f992b3a384a461c43f005e134421e8037118504b621f802f09a210f401b812d118712b4457c4971a6904b621f802f09a210f401b8f99115e384c2578ce11a6a218c24d945b218621ac723812d1ded22be3788651005e134401b804b051a528c0324441806e1ea43d382170c6a110430c89f7140e12b425786810f521e8c3608a1d1c261c147088f1e888318d401b87a90f46198433b86c110ee11047088e13095e19ec69a4441875a0e8c16a844090ef12b437b8d5888833bdcb7d8f1e887f00bc26880370f521e9c3d187a5042e10fc79f863508823d0c360871d1e8e3d4445786190cba19e47a687c71a85110621f8f3f005e3cdc3d487a508821bc437b95511e8d11065748f470ca200bc497843f1e7e18d479b84d1006e1ea43d3821713f628d425888c31bfe21dc054886b08823b8c02b805f00d219847318dc31d2234b40b980e095d324bc349843f1e7e18d40178f3709a21ea41d687a70736085c32d8619002e08bc5748dff053e12c43928a0c95d310fc79f8635042e1e9c3d4865b0c32005c118822f22763b8c030802f09a20eb42c18e111e1609346e18d2d27423b4251ac43f1e7e18d40178f3709a200dc3d487a7042e27ec2588dff1c223c2c51a86450cb619847a38ee30d0e549251ac7a90f4e18644fb8681143927ee6ac8d35140e19e430c492f887e3cfc31a802f1e6e38d407e80f11e1638446ff49178dca22be34089f6887f00bc79b84d1006e192c21f8e35218621dc45789171e160a3cab08f42851f1ea43d1863b051e1b2248bc03704b21c546e1809f188a19d221fc64b005e3cdc01b89171e16096412787151b863b8c036809f010631147a68675114e516c21f85371e75) (q (ReplayFast.packedGroup 6 0x38d4b7381071bfd08a636982a5055e50b47714005806e0004269863f0012191c1148037000200142f985910b0614949ee88611aa117ce3a190ea800b000425686470c3a00dc7c88005083e15569ee8228800b12b420786470c3a1bdc3438037014e22a49ee874d000a24aa096c6f70d9a1a4c26e85830b223c2c39a8f27095a04b478b44d38012011400086f70d9a1a4c26e84d1045e12cc1468f0b0e6a12b46ac44b3808a08bc134861d000200dc2598dff0962029c45585fa8967011411782690c8e18740008037095a17ec459822991525582004c04500021bdc3438693006e3cfc31384ad00123c6c114822f1c2209a44398e0e845318fc7cf80011e7e12b437b86cd0d26137426885830b223e1c292850b0e62358210ac5df1abd002679f86cd0002137426885830b220b7c39a8f87001218fc7cf812d8a4a142c6b04009806e000426e84d11a720b7c36683a3042e349c7008ef327860aac6444001805e04b40008009042a12cc7ad42158c6a5bf46e384952b0e134c7b14009800204b4114802f006e1ea43d385830f46164410b80091e663d6c20786270c6a4dec2088e690a5a3d94142851110c6084c30c876f145d084e322865b0cba19847b18f691dce1a1c39e82110fe9002609682292dfa00040048f9b0d0e3cfc31384111f3e3e1c6d2850b10ce21a445a88d11f4e1bd43d6869f0d4217cc25a8269064a535c707400980025bf479f8033025a08a43138415006e1ea43d387a5042e19943bb86190dca3c6c31f86f11f3e3e1c7d387ad29fe23e443385f705ee22d43504001825a00bc00080091e663d1c10987771b8609647854009800204b411486d500121c2c10a82131bb61ddc6df421584520024383802f1ed9002600482131bb61ddc6df855504290026114861d005e00dc6e3800927ba22a433a8649217e21bc7b446d58ce204b4114802f006e020436a84111eca160c3d185911eae1274292850b0ede352236ac001025a08a420887af1f6e1b543838fbc8dab1f2477d864d0da91f26ab983631f76192436ac6d51f1d1ebe3bb85550f3b09648b047778f521e9433296f8800304b4000879d0eee191c11486f30c3a00dc3d788a927ba1f2420885550ffe370c6ef856b050a369c3e58dae8fff10449ee82290c3a00dc1288ee31dfe15ac1428df71cba1f2e14696ba8f9336fc2aa91608f5f08a430e891a8f3b191c11486f30c3a00bc01b8f331e1e4f3401b856b1c060a348ac94d71eca0cf41428e688eef08a430e802f006e084c7998f0f1eae029c45493dd119e15ac4308e031cd20a341a194d71eca0c9428585f30edf1eb47b64743a7ba24ea269c0450d9a00dc1d683a319fa3b5c7738e3905ba0abc63c4001825a000410984d304b2370a2aac58b0b223ce2269c12d000208a4379861d0d2600dc41482591b4e45646ef840f0c8e00dc6e7850b0d2a378c12792591b7501c615282ab285a36ea004c02f1e6600dc2c18591013e3d941428e690a4a354a000c02f045200dc30e8f331052380c025840f0de61a1c2c585830f4a164412782591dce371c437809f2b0201c47b48f651d2a15547ab8525114a1cf429d850b0322363c0008a250ede0022114c02f006e08a47998f5f0c765b7c78784d31eb61d0c6e3804504620c943bb8f630dfe027c19e8f6500ca39a23bbc0591c06134c7ad96df1e1e03bc71c913b0ea3093c773474389a63d6cb6f86e784b23c3a269d6df1e1e0164701863b0e52134c0808dc68beb55447b144d39e1e00dc1d683a3008a12546ee95871dce3d8c16a82ab18fe1c0c7b64229842e5bf41148f990c765b7c6938f1b1de60934259c2131ba508a620a87a90f4e1e9410b82290cca1864372863b0e4e12cca7e96e8845308a4b6f8f431f52191cb6f82131bae00cc01b87a90f4e085c1288ef70cda55cc40a8c87068e0d8c7518fad00063e2c29d88508453085c1148d270c7653f4259c48b09a508a610a8edf04a2084c5134215849e09646dd821389163492096c02f042e13447a996fd1eea04b47bc863b051e349cb77412d805e3d4cb7e8f7508223dfc09682691e6e18846d180370f3a08a4775957300fe228c1a383631d2e3e0439e864904263dec9138f130e1619d4453952d0ef214ec7b842138c921cf4310840f0d0e1bcc05387771152229c3e587c911664f74a99952d0bf61a841098005042a1de425584b30f5e21542124229805e3d4c2088f7f025a3cdc2fa82290dce5bf47ba82511b9601cc26d46e78bea5bf47ba864d0c4200dc3d28e6d050a4f744548675014e1bc447b8f7a8beb5bf47ba864d042218842078415006e1ea42ca87a7075e162c2c182170e86570430c8f811cda199439e828527123dea208c7a70f461b9a096c4d1025a381c21f8f79082259ac7bf443f8f521e8c77a44119e6e12d4208874b1e6e160c3d185911ee214942858d6288231eb47c1412d805e3d4cb7e8f751e6e00dc02c804b29ae3de411783250c7e3dfc19e8e6d00ca1c1c7c140658c420a143ff93dd0bea5642017c037005e134421f8065025a3dd432586210ea23dfc4388f79082222bc703804b29ae08bc19e8e6d2de2218c9ee945b1152230c789870b0ce9230e32580370f4a5b9c71e88e71ef655d447b48af805e134421f8065025a3dd43a88f7f10e210447bc864b006e22bc19e9396915f18842b593dd1152) (ReplayFast.packedGroup 6 0x50c4c940ef9b8e36fc6ed8dbb0d0e0aaca95886a80e31a4c26e800100e2011400090fd0cee000426e90fd2bae1cd43338009021e3c6a038c0810d26137400090fd00e204b445b814b0362127c07741b18b16164432e86610a9606c41268f171e1e3cac29b8d7a8363162c2c8854b1dce3bbc74d8d7a82971c3c37b8f1b0cb63c8a096c00109ba01162fc804480e31a4c26e807101df000432085950b06164411e941109ae4564053d5c12b0501c6338808109ba0004aeb8641042e127c69380712cde0022038c0010b06165426e869309ae0116a1d80010c82014c2c185912d0d00beae08528801302041d683af074609648f440058e121bdc7cd400180021374002808100125bf401784a129f900be00280092dfa00bc3ce86a2807b0934779402f805e0024b7e80050002137426880f70206390cb738e0e805f001401782511dc500be000802f000a137426884ad04a21044038402f800a020400496fd0002137425080092dfa001400084dd09a200bc1478f9904a253f477b402f805e0024b7e8005042e3c6c78f82510c76349c76f402f80125bf420a80050002137426887a7042e09641268f991de6126c21f866d0d4d0026002800109ba134401780091eb600f47af828f0dcd00f60178f3300123d6c0008005006e1ea43d296f527ba096412888a91e1e3b9c22080a71ec50026002802f1e6600cc040800109ba134401b87a90f4e085c31a803d1ebe189c256945d10ce22d40048269008a3d8c32d8619093227d2022c6f72ab100260178f33000200f47af84ad000a00cc01b862728ba218c31a840f0f521e9c10b937d11ae005c30c8213067e3d92002c00109ba134401780370f521e9c10b80050c6a5bf47998009007a3d7c25689fa807b00bcb7e8f330c6a000426e84d1006e1ea43d387a5042e016424d880f1c063d8c2578f6d08ae186432e8679185e3da2004c02f000a5bf40048f0f0002137426886f10e1e126c7af4009800a00bcb7e8dc7257609a479986350002137426880370f521e9410b828f1c223d7c7018627095a15ac43388b500121bc437b85f480131ea43d395591ec6196c3928a0d0c310016000802f000a371c00481071c0500260048045000213742688583125d00260178f5b1e1e1d440178f5b000200bc79980091ebe00dc208886f1eca3da4324841f1ead00260178f330c42000426e84d1006e0164147849b1c063c3c3788ce127ba22a40778e390ea244ec7b186470ce9001600084dd09a2085c0028009007a375c31d828f1a4e5c02032c24f1b7500f600084dd00e604b40d88fa90cca00f478f824f1dee12c41a493b2807b04b410a81b10452384c12182170f4e1ea420a8fa90cca186431f8fad0c4201cc022800109ba134401b92270c560a3477b822b01a200f4192813f00ca052a121c0450002137426885830e2a24bc78f4229825a08540d887a91f52199431080010f4a33849ee88a9048601cc01b86750c9a12cc77b41b1882a000426e84d10f521e9c10b863b051e349c30c86650361085620a87a90f4e085c7a18f470c76199430c412d800213742688217025a3d0c31d828f1a4e5b8a096c0370c8e000437e86210cea22a49ee8ce100e6011420a84dd09a2085c09680590c760a3c6938876825b0e6c2c18e13045203ec7234009800a000426e84d11f3201641478650800b105400084dd09a21ea43d385830b22085c0028009025a3cfc7cd84ad0cca186431f8f9f1f0e14942858f8709ba162c2c185e9042904b60968f47042e1e9c3d484150cca186431f8f4900021c2430e80370b06164479d852509a63b8c3268675115a501400080371aa639942ef850f034215ba269c2170f4e1ea420a86650c3218fc79d8f4900021c2430e8073006e55cc1a388a301063a447a686490e7a14ecacb412d825a01cc259c66d27da12c62c5859111463cc2096c001095a1c24349841509ba134401b87a90f4e160c2c88217025a06c433286190c7e12c477f8eef0a4a142c39d8d60896319341278f271e2e107e2aa90ea83633bec1278f22825b04b400084dd09a203ec0838e4b2dce385a096c001095a1c2430e841509ba13443d487a7042e199430c863f007a01c677f85830f4616442928eef0a16358c3d68f06807b193410b87a70f52105433286190c7e000401b803d279a514a01ec037007a4f3401b841f0a1201c42858d5080e3354c7384009800a105400080370f521e9c10b8dd31bb6370c33286190c7e377c004956111524f748758dce8013374c32686491b7649646f14005800200dc0028dd31b86191c0048dbf00e2369c2aa8ce080e300046e180371c2218fc6ef85f31b9d002600080051b8612b42078dd30c8e187437b86cd0d26105426e84d1006e0eb41d187a30752164416f807110521cd46448da71ada06c416a804b00f2228c041886d082204846f18ddf067a1a543a78cb6800b000437b86cd0d26105426e84d1006e0e6c2c18217008a01cc004861d000a0b7c39a812d095a20a40d882290966382c31f85f31c3506c616f86cd075a0e8c16c942d19120ab40d8412d85be01cc37b86cd082a0eb41cd83a30b0604b411482d9285a093c7714229815251fc04a802b02664e0a096c2df0d260eb41cd829f1bfe12c41388c4e800b002432380010dee1a1c26e84d1006e134c31f812d000a029c45388bd0452))) (q (ReplayFast.packedGroup 6 0x104c7ae436386c6107a220c243146d10fe20984191825107e301860b08b2104c20a8f670d06426a1d3ca2f083a283a1b1c6030c16116420a836308ba0e9a1b1c413082a1164305860320e241d4234868320ed0b462b08a330ab228aa121c5d30485011620984590c16180c168836308ba11a423590770d06104c168836308d61174109846920ee1cbc82e84f10826007c00b80f9020a3fa40228fd0882341c4207c475210d0d8e1b182d10426103c20a8413090211dc986872f02164b02207c41508260b44109836320e211d4843872f20be1054278801f002e03e40828feb1fa60116022947e86c70b44209841508b2182c301836320e20e9e23a8683210d0d8e1688413082a11643058603090211dc341930c85a3104c20a96db05a20c6c1b1841508260e9c79e8459081e1cbc08592d0881f103cae58415099603fc88c440f882a007c20b84130832572c2d7859909b21744a3c80f323090e9e2098017004a11841d385af0b66033407f9112874f105c20c85990ba20e9a1d7ca1d14461f944f043a788c2007c209802501c203cc8bf4363882a104c7b3909b0636116430586030d06007c00b80250e5e13c48318037020a3f5c02280cc86371054209831b20ea421422d909086371054209831b08ce11cc985431b882a104c98b846126690b4620a84132cf23732109c213082a104c168907108c641ca168c46f08ba420a109c47704250a3e18488e2850f0fec0f14243882a10647024229878a103210ac7a50b9e4eaa109c415082611f4235930882cf005c03086b720c6059c81c95f31df2104c83a833f26f6428429590092a9a14445174167882a42146e78dcd0d6e087c714942f0636544c1b188150f32059c85190230aa2553429e8a368363018407141698d0202620a5d2f10a7a47d20a1cce108e24f3209ac64908ea05a2081c5fd0c0e1b12077c1ab1e8101c684d903904aa418a032c3c92c0901162d98bd128f100de01b810b01f23fba01bd16f01e6418a017c3c10d3216843da40098b620b42002c05300023324a774001800a00247b880012bae0c9487e8641084200dc2c18591067e57047bf85291cda50ec28785f91e2600bc7ba861f008a3dec37f914f0702068458240458cca199c3318f5325fe01c47c0402f8002575c19f86412b82160c2c88529282219ec87e40098002575c19f80012bae108432095c10b06164429488e128763a041bf83810f8100160028009000219042c18591013e00ba002c04500021904004855309ba50ec2fc90fd00ca19ac3d484130f4e51b42c585910a965bcc21094110ce23b4c6bd80ef0f4a361c00295d7020608ec6798773021253c2081ce3b19220ba41b88d1681df3c3c79585371e2d019626e8001287617e4320800928220114338842100ca5bcc76980ef1e2e35d404f95c11e4e143c73040ef80021084a0880450ce21374a1d85f900ca3b4cb7986410012093c777809f2b823bfc0a18e5c80cb1374000943b0bf20114b7f80010c821374a1d85f9008a019407795c1020504b63b9800280cb162c00086410012154c2c890fd0cc6152c26e943b0bf2011400286452bae0c942108037013e0192077c00100121374a1d85f9008a143c04f80ee820739841278e5c81df3c9c1278efe80cb03bc7d68f270d6e0192077c61f01de1c5403286750d6e229c7af8ef70006516c035951081df3c3c76f8f2b014f01ac038c73d2a2251ec3aa40658e2a362c1278e9b1dcd01160048005000243f4aeb86410842162c1d185830b22052c02284931f323d6c7c38059037a383c04f95c1050e3e7c2948e752876143c35b806500e2198c7d1854b0a6e07045c340719de63c6c1d683a305aa3e6c38282ab193101967c38f5b0b1616443358fa30a9614dc6b840458002504411e80090c82164404f80a680130014000800900ca011403896fd116e06f47cc4071800243f47af8f5b037a1984787824d1dcd01160328001001200140228f5f037a1b9a022c4dd0002011410b80010c82349c33880ef00cb000400480050c82085c6eb8dc7037a5bf40324009825a10f426e800121fa575c32085830b220024330849f28220cfc017403d8f8e361a004c00121fa190403880091b7e0e9c3828dd30cb6376a004c07100121c543829663000200f487e400980e2000487e95d70206002478d41038cb63c8c3808f2e80e3001400090fd006e01c409a81b11e3e01640818dfa836300dc00090fd00e206c409a403d8cb600f20d8c005049a3bdc02c81031bed04d61d683a31b7e36ec6e9865b05aa376c1558c790cf23242077c0092bad01c633880012bae0024b8040058002190410b8071025a03bc0028065026a371a032cdbf1ba6349c0324135825a01c407780051ba636fc032843d01de01c40028dd30e120004349812d09ba190420980370f521e9ca368735093e3502002c0ef000204b487e814b000a199c09a8f5b0ea23c3a09ac00121fa00143318667025a052c029858b0b22152cac0811107460ea41b78f171dbe3cac78e8e8c800b00042108693075a0e6c096829f01de13741d180050e6a04d416c8c9105d603ec71841358002575c02984130752164410b8134829700042438d248287143c6ba413580da02a4a3c8095283a05c409a812081df0004096807121fa1914aeb80370ce25bf432d8661029603bc2499411013a) (q (ReplayFast.packedGroup 6 0x18bc7ca845d10f2218ca2d83a31e0e0ea4a3743a380c23db40e88fa71f2a1c6c74180011db601a47a8862f08ba21e4431945b0a22379c28685910b06149c29983a310de3ac43878d448a2322443cb8fc280d3005c0308f6d03a23e9c31987971f86195438d8e8300023b6c3d487a70b1616447ca854b0a6e144403489fd10ea1864a7486611e0e09240358de7008e498c758834d2b1114467ca81d11f4e18cc38d80611eda160c2c8846b1bce011ca28843887531e5c7e185371f290e8e2c585910a661532034d46f08863c1c03485331d6107461d180611eda3e547e1853708d216442c5854b00023b6c1cd85830e36092c12b8e831e0e379cab28e2303a207045b743a380023b6c12582571e0e21bc6f3406180023b6c0308fa704961d0a030c71b1d0601847e180011db60e6c2c187a30752164432f87991f820d1419383a31ea214b42888cc7139259643188fb31f2a1cf431696bf11aa19f44018cc50d3258d21d1c0171d06000476d8fc1064e0ea41cd83450f521e9c2c185910c6618647ca85290a1e2722030c58b074614d4b58874d1f4e3e5433495630f521e9c03980611bce18cc23b8f508e9b19a43a6957d1bcd1d3600082571db51d0ea7e8f068e37005c0008edb0f521e9c2c585830b2234f46f3825704923e9c78382190a66198475886190f3218cc7e08f511f2a14943cb850b08ee3f0c2a7853b1a8900d6029842111c600d20f6c71b2aae2ccc0f68ba084f3088413c4735802653aa38dc71b03de07ec594471b962e08145cd462b876657da00bc017143208343154715860a1c6a387c53d1f851c262e787d2828718840a1462b8c562782382c5830b1617b237ec5d728891bde17983e92b991b9e2e28dc08dab0fbc18393c28da70fc4b5b46a39e0a092412b92b68d4336cc1d8469f87e64f3a315c383002e18ac50c46958d36208233cd09904924a8a333c00b25da527a328c253048e0954828463f80020a62315c20912410eee1eb83ba8c3f3c04b544615a48649d4127922e883f0c1c20f4611873a50aa305cb8f2c590eee78083ba8c070ffc16d45f9a4fa4c1412392be8bef1e5c39d45f5ad865aa22f9c6b52bfd17a635995fe8ad716fc1eb95ff1dda15aa2efc3d50d6a1ef22cac3d52b8515ae35a8b088acb1ad4b1145618d02026a194c841065115561eb81d08aa70ffcb2544d3a47e48b4126904089a30ffc7284441876e57ba20cc3bd275a231a1d7c72701a9085637884f8800f001c2f240178882005c34083ae805316342f54017802e16c42f585d112f207c40fb892107062782012c0251fba03cc868402581fe03b47fa401f97a2214a00bc5ef0052572401482150c22180c3608017004a03341d784f7092a106425784ad003e12ce25980ff0216441a259d067020a3f6a257c0ed01e63f6a256cff301fe433a00fc01f004a03848f580d4883328745108697140d105e9e589b512a636a210ac1b70b66085220ac30727a500a650e802914421f7451140299442184430184af0d8217bc1d78671005227dc50384950d2e4db485b81a50216248470683b7077a27841be89c6882717342a543af888212cc25684150826125c20b8a1d075e278427686110c061b0420c8a2314420f8c1db8a0709633824b0a88f4883313b4510830509ba0edc7be8201042a16cc25889492c2e03521d7c4ad09661054209849709da105c50e8419036e16cc10a83ae8833184430186c1002e0094066841913b627bc4a286970fba02e489789f3124a1c4c4b78cc3220d10663f5820112c1105e25685b10f46105c20c89e11efa07dc2cc85d112f112ce01485ef09e627da258c01f004a03845108017004a0334258869712e607ac4a444b1a26a03b48cc44af8bde13b422044ad882a007c00b84130882127424dc383012911c612a82472549052e0a592d088af17342a64441805227da21fc3f12a9d107e1f79466882317441d3c5b30bd50d8e969847525810c6e1fd964a84db15f49c14029802e007c22c80990051084e22f92c482cf0f1cabd406384da44a2014c4590c16180c20a8413042600a402286830e5e0c6c031825306c5018e1098413082a00a402284590c06182c341872f0636059cb3c96db003e005c03183a708c2093494c43a788260934948436382ce00a420a84132492494218dc167005210542098243a58a1184968416788261054014804508b2182c3018683005211dc2358413082a0114b3c82132db6007c00b872f25820934129928f03864912022cf3d08d6120423b930c8053059c3d583630de2084c3018029002e104c121804520ea107c394872f0e4657fc44e909d20c6427c11881550c4e1a1c81c900904de1a8445d88032c6a0c9c3cc90a0808b0c6c3cc804486371054209841105a311742349076808b01140b3824305a20d8c109841508321ca43dd857d0f2e152a121c761087d059e0228a19082a104caae81670fbe288c18d83f304860e9c2ae85650706249a1d3c3630426107c39487232a9a1e4c9e7431b882a104caae87ed13c1059e20a84132aba059c4f787e7149e0c6c2ae844086371054209955d06c6084c20f872f080a418a0b3c3630426184430586030c2a0c6c20f872f20c60e9c0b382f7134d0e9e20f841320ea00a400b8419074e0e0c3cc837f0a5614942dc814c863715941c189328427084c18d441f882a) (ReplayFast.packedGroup 6 0x181400a8439004e054c30b876b0432085c4878931124624543a7892d1232107483e929504924932496c9150c1a00742d784f129ce500c4a2812b120d076e06789470c0a185c49d88f50ed624d400a802702a6076c487892312621d3c10c8217125a16bca738907281e04ac4a9d1ab049246c2496c92d1262184c3028219042e1b0448c8697257249dc12490b2926b005400e809483b7033c4a388f5002a009c0a981da923b06840d28ffd2016092c7ff41db802a00740118095123a06e42e883f103b639442f5968b0b06102c9db491d8e9a0074013837903091d363a6891d0332067c8ce491d8e9a40240c9902291eb033cad385d1123a07c44ba474d834206940cd8ffa83af0f1c00a821b042e008c18681d721b50e3647888f510662024ac6838d080d16aea6986130c1a181430b85ef09e225cc4288015003a025ca6185d103b60e9c2d5874d1262244c49a87e12ab9251e067891d040e2772305c5d1003a008ca1981e307f6038a2d5c20703fa250a257c6130c1a16aa0edc01d004e174430540cf927612bc067838303b6251c0d584170b9e24cca2780d4928f251c0ed838306f6033c49d86130c1a181400a8617042e008c4d1893317a2458c2d789a70ed61b0406681af0f3602940ba83152cc21e424a3c1db070612bc49d86130c1a1e5c20b85cf0b571f5c4b087d2882f251c4a98a1e83b70e0c1bd80cf0bde24ec30686050432005410d801d004e185c10e82170046534c27889730132033420b85ab0afe15f42c185ad134e1dac0d7895d0e5e2a443cb80a50a960f640c783b107f6076c5f4859701e603b47e7495d8c1a185c3cd893302ea25bc3c84933926626d44b645ab895e0e0c067893b2bd22f44499896d130a1f844c340cf895e24ec0df85b32c3a2f4406783830b5607dc4a3c9ed13d61f744f845ab92da25f44c240cf802a17bc278860529a610dc00e8099004616cc5e885eb01c21834ad593ed0b1658740db821b043a007c04680cf07a60ec44a3830d0b55251e0468219042e436c01b87292b42194475045ab86120dec20040cf8432005410d80231cbe033c1c983c90b560c3c39382dc8b57086410d821705a62fa47e780ed0b2d12be3028015003a16ac2f784af29a613c44b98099086e557400f85b3128d12be2d5893b0432005400e8217138e12bcb0e899705ee0e0c4c983171256026419844af8c2618143618217127e25742578939044249ea4e3c5ab129624ec9c3961d0706264a4d1c219042e0c5c4ee89a31f7d264e4ee81f7143e0bfc50d83b71326261c508884f1c124e8c4e34993876e0f8cafb885b11d6264a4e9c5af287916ae100893b0b560e0c4f645ab8b560e0c4e245ab83d60dec1c189d312da0c648b185ab13c5272e3098605270e0f4c36090da93470bec18289a2938f275c4dcc3dd080d26d6100893693671a644b244af92be1a6449c44ad895e12b24d3c015004e16b42d9815492df25bc9cd499d8b5a57a24c9ce09140925f63f589532c3a25724bcc5e712e7183400e84f3280525be00e802312aa038a4b0c3fd0dd1254e3f087eb149125260fe893e928b25144a491c508e646ea4a4c46108ce46f24a2d0052006116c803493b8b62086400e802312760f5caff869312922f44af485eb0bde073c2e084dd099625140708b092d0a36e416b838312a6260c4c3896711ba25b24a9c38303ee27724a4c93b2c86009cb544945802a008caf28eed019d24ee4a2893b129207a448e4949928a241c0f8893a928b0e0c499893a8987130c8f09250927716c45e88974926707dc0f58942925f174cb4c492b89da17ba493c1b70f460f5c9db492592ea03644d94921931a242c092893892370fbca7b49178d4a245c3e1857d0b124f7c1cb8690922f0e4c1cf93df0b021a42080cf61291a4e7c7f68101219123e605d80b9166d239e2758afa91c72344a1548d785a241c2468c019001e03322bdc79f0b4a15ea354c3fb24b9099613286a889a3175c26848c38f061b8c81b401787f6005a45ec2e328bd22ee1e485b326d622ec9c147f3a72a3e343f945058a0a05f42a748bbad3e21cc67748b78b9e5a9245ac52913fe14920f2c5d103c922ce2e987d2802f174492e801703c522be2d995aa9157173c0734891933a08844e548798126024401548778f7e15f42c287d7276e1f2a439c0a90092005a438c3d52cfe20bc9ef86ab0c3121b63c38a3890d701e422848698d12199430c42a38b9a0a8a433c5cd09fa5b5a431d2352b4d1e3e02684cf087618f43c74017802e486a42ac0172a35214600b8d988273005c09c4841802e3a1a388c0170e2105ee00b817a82e3005c0b84829802e5aba410c017286d169e00b85a6902b005c7124803802e579a3ffc0171d391fd600b8e768757005c1d5477b802e1dea3f9c01715c11f2e00b87f28857005c21547c9802e25f2353c0170d4d1ed600b8de88f17005c3c547af802e59523d4c01724d91e9e00b9652828f005c0a3479d802e51d230cc0170c3100ae00b802a8edf500c30384a68ea3174c3c287d28e9b4e7456881fd16b11d0e27d86b18b4a1ac238dc04708691c3e26393908b23017c23593a68a5b096400082551b6914460d69382875300fc42843a3848e094c6dd41d180023b7c75e82491b7d01a66be8c8d0d9e35ea030c0011db601847b681d11f4e1c6c74180691ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253c38b837f136e26fc3028617135a1dac3a781fe869f0b7c4a4834f1362081c106880f921a254c4dd434f85be2524407834f12b316cc1a78bd129850d3e1a7948913cd203e16f821b21b61a4c01686b70c0a08644ac951d07f64edc16a8f07101e093c7d3495985be25244a9d637019d252686d86b70436085c8a1493385d624d416f89cb12b224cc4a48303137925264e589489267254c49981e92d1525661e383cd05be272c428c0cf10a1254e2aa89b092a3086c10e87a507e60ec24a7c06503ad252610c86d51292075c3d29684926b0b7c0658934926324c448642ab84320aac4a7928d04964bea4a7c24704aa4ada48cc919019524fe49f951c87b7253c1ed493f93d613ac1fd83ff127d253e47a820d1429251e18c96c087b70f6c4ee4851a8aa0834b2242a78432086c15343db91ea008c42883db1192249e4a2894e919347641e585bf0aca397a1edc8f510a2251c49380dd07de0fcc1ed85bf03f2261c4b389830b8a1b3c3f184eb05e6597c464494987de0c1c48c494790a223d44a78851128b080c0fc8936927f27c44d889eb1277171437b41f5927607d44f5493b8fde1f8c4f8493585fe0bdc4c8493192ce056c4d7492187ea0dba48ac71f0e5a0b5a47ad5b5019d21460dc87a311e9211e2aa89dc903b412c1259086854f0ff4153481b8fbe28ea39fc37b172112be2e6801d004e180c0c2854f0aa215fc4bc84ae8c2b184c30686050c2e16b4adc94e309e621422fcc21d042e55da014c58500511556100894a878b173cb1e439b849636ea1a7c207041a24a20f4c1b903d10ade2dd9668854f1b7c16a41f58fce29220f7c7ed0fce29320f4c7a507fe4eda0d8c5bf0aa9032e1bf81e90f3e06c406583ef07e60fc41ed80cf069e07bc4d4898d12ca26244cf83bd063206d42e585a10fbe08dc3d9839b11d24e340b582a70f9d07be1a780cb07de0fcc0f781f513a107be0f483c1069e033c0d880cb07de07bc4d689bb063208849e382b683df0d3c06781e9046e07bc4e687df05c20e6e10c928c869f033c0f480cb07de0fb41f98217131e275c4e189af13aa0b8411087df24850cae3ee8dc0856f16843ef94ac83d3032c1f783ed07e207a44b2896912d607bc4b341e981960fbc1f683f303d227444d489d703eb27040f7c219042e0b8411b8221244507a606583ef03d226fc1c183ef121a07d449d89ba83d3009c0f489cf019e0e0cb6189cd2d5224520f4c7a10362032c1f683db019e0e0c0f481ef06320ada0f7c1ef133d0ade12d82b683d307a44ea42b7877206d40b5883d04420caa0f4c1f5122106c60f481f9036107be0fa890a83d3032c1f88974836306c406780cb07de0fb41f983f107b6267c522897f13aa26ec4e68a410e9e28a418c81b50f425ab442381e912b21c5c494815b046e0d3a0f4c1e9070624a20d8c0cf0e96032c1f783ed07e60fc41ed83932d861efcb2085bb0362267c52289d5137627344ac873f145228243d0831904b60ee440e95a883631d2cb2080150046032c1c987bf0b76034c01396c302aa0fbc1f683f307e20f6c0d881ef13a2275c4c389c11422258c51883b9063206d412d95a9017a04ac40d8def02d507be15b896903de24fa15bc7a107720adc4b8897b12d6259c49b95a90632096c8d342b783de0e0c0fa89068363032c1f8896503de24e2065c0cb07361032065c21b043a032c1e582b70761032e0d880ca83ff086410b85f88197032c0ff840c84df43c47e7824921c907fe1e483c5002a009c0ff8383029a033c10c821703b61e647df86511d1618540d089290bc20aaa0ffc1ff0706248413787ad139e257c092893084df086410b8935121e0cc4193894483ff00540138383019e053413781fe928b4114126922e84df086410b826f0f5a273c11091a5234609347fe426fa35a09bc8dc4935926a09bc0cf9044926b067c83744d3849e40ea0edc4d303b64a2c124906a922b245449f41ff9272267c0ff890a925b498491446158432085c8d291a3049e46a2155c219042e18520d8c015003a126a065c02d276e0f2400a80230196086410b82ab036212cc883923b250e041c07692e322e624b412592f4925b005424a8ed683634edc1e480150046032c30986050d8624b408380ed126a005401180cb28ee184c30286c30c2618343028617004606c410c9281042e002c10d82d50e3a092c97049358432086c00e821700461ca438f82d501c6452c8af824b22e124b610c821721ca43c44968729124524b6309860d0c0a086410d8617004651dc49682d5036124b610c90f1042e439438e892384964412155c02d276e0f141e480cf002a008c06586130c0a041408880f912461b0c49682ab0e3a448410c824f21e50aae0888219020a43cc10d82d505564492496c2190436007401187290e3e0b5407190c1049e4332491c1050432085c876824721f10aae15589bb040624f248cc21b043a0f1c86d8ee9076123d61f888f4922b07fc48748f587964eda0edc253048e415a067c605002a009c30b893b019e251c47a876b02a624d40ed94d3122a56bc49189191291248e4a38015004e033c47a81532b5e24ec30286170ed624d40ed94d3122a28b44e489f912a2023c0928219042e404480a8ffd1ffe1eb4123900d20021cb42f74919825224642b1808f2011246610c821714061d3c4a99010922b) (ReplayFast.packedGroup 6 0x26c7df82ab2aaa534c0f7409b825e026c011849b0432005400e8027042e1e643cb86812aaa0cc40f780cf0b9a26ac1ba8615030a053c2a885b312f104be09780cf01360e04a61412f8c1a00749f6809b0046126c10c8217025e3efc0d6820a825f008c24d860d0c0a086410b87990f2e034c493868324864a3419880e925ba07fc98392f308b2196424983470a6e0ea496640d38046126c10c801d042e1a04aaa8331142a287c3f689dc8137008c04d80d301d2543c30581ee81d3126c10c82170662019c0d6838481a7126c10c821d06ea3c641fb80cf06de07bc3cb82aa8137008c24d8219002a0074013821703522e3c04d837506be0d940c1814d019e07bc797924305560cc4983880f24f2224497980a78a6e4b7204dc027003a008c0d48b8f002a50841c285d50682019c0fa81ef1356104430a814e80cf0d04192849b0432007410b9243251a0aac198879703fe18b4aaa8493091a4c1c9798459259a4b7428580a68047126c10c801d004e085c01d80670136249c0f7834b00460e4c16d818f031622fc0d5948a80470d2c24d82a7003a009c0f48185003a008c074849b0432085c0d580bd924a165a04dc0670076126c10c821b003a009c10b80cf07020dd40c285d1171e07d420889ab0aaa026c2fc83cd0f320a644528fbe8137126c3098605002a008c36480d3017a264449c910680cf019c10b821909363efc00a801d0136033c1c08094813700ec0f7950f2a39019e24d8219042e019c8d99237250647d41249063025e1e6422c8493091a4bbc96292d1050a1e5c97840678076126c10c8015003a085c03391a5235e092480087990f2e05a430d40678936085c04d91df00ce076e3cc923e80cf065c08a8797042e126c10c922300ce54dc92086570e7a206204dc03b0936086410b881311a6026c3cc81da81371d2c193821d042e235404d8847121d026e1c088f501352356494891291a7065c0d1901a8c37087410b8927082e033c2e7861b0689204e01d821d042e04bc24988130e960c9c287852b1392278c423c345079e1552409c12f0926116424d87990d0247ec9658847032e3d2a097c015003a026204dc9c5139e1fb44e6403b8936086400a801d042e46e492182ab066200ec3cc879703fe4c1c97983270a1e18b439e875511aa234c40994131216026c931819123fe0454097490b88b2124ca7f92cc8417082c48543f98b66538a1a5c3f9069524fe24d821b042e559c065493da45624f49588249214d24f612b824b20a524a61c089c48417082c494897e927327b434e89d89253242c51e81f3125124de33c800a91eb033cb1b85548e7f096c9c741f583ea23d420b434b86961e1c78c873e83eb184c30686050c2e07d44f38a450fca3a622d5c5ab0c2618343028617148a29043ee8e98924f184c30686050c2e211c4f38a410fd63a62105ca3d0415242e4b68a3d13cd02f64c88943017a2762484d2af24d6092485249079fc209cc85b46a38d463c14917825124e923ce2e689aa908f211c4f587e913d9211e3f687ef148d203e0db83d3276d07be0f795188b5716ac52687e3148d16ae3f487df1491126e4078847124e126c49b81fd1212033c1be85aa8937126c2d5830b108e242c4a286170c0a184c30689e9061a086410b81f103d60364483893906ee23cc4a08911846e4522485c93d03d6259a407c49b0b56211c185890b12ce07e40f8880e9217126c2d588470c2e1814309860d061a24444b281f903e226844a9890a922324442d5849b108e0c2c1bc896b046e24942d583c9036e126c30b86050c260c2c30689e9043238b420493b6922316ac24d88470c2e1814309830b0c1a27a410c821703f207c406c837911e6452411b89d512a62442479c5ab044225741bf89cc908f16ac24d830b07e206e400e802301c6394492e858b276e0f2450a8203129516ae2d5820d13b91b0e2d088f3118d16ae50a849b07b616ac1c080ce8937286c24d83db143d126e24d884707b6126c361898f0c2618140db83d3270e1b044ac80dd041a03744ec86971f6624fc9db4959819e58dc4ac498f8fd62772361c3170937102c4c984090936185c30286130d8618340dc89e91326249472946c3931e0f6c3098605060e1b0c4cb81b91366108a4cbc4091326126e24d93b6931f07e44c749938fd2263e06e895d86fe033a24dc219002a0074783895d0492126c6f3498d8ba226920f7c1ef13e21f7c4f64989aae651a24c3c3cb10412616af196290fa5210639c86890e750dae112884086cf0dac1b383b0930712149c2426d84da078a4bec5fd086d16de0238073090e026227fc5b70ec21aec35786a50f7e1e6c1ca867709fe18624bdc69d2aa525d627885ee92e70c249da497187ae499244bc013001e062a142c8972a120a124b7c7e70fbe2b62174c3e505d118760dc8f1085a311ac16845fb8c3a17ea0e1c00103851b9e3f186e68a0b17542824223864e088a1d5c39f075525a63568e1c92c7000475c4961800236d24afc0011d7925760008eda805f1fa4017438f8eb63cb2174c2e9071d04e61e78138929f0f046f949498002393215dc00105750eb60008cb487570eb41d5493587e60b6a499cecd1d8d214612e8e188e7f086439f434f87b60bac49a8933069e0f1c1e983cd10a10d3e16f8949069e253cad8890d921a07c4a5b8966929f)) (q (ReplayFast.packedGroup 6 0x80c5ae4945840608345ae49438bbe16543ca961e8db75944604843f07e224d447782030412296452a8a6d046e5adc53486cf0fc6039c95e469f8036003c0a941ef83de1b6c34f49418086320a3fac5bf0fe90466b2b85bf29ce1e8cb618f0102325aa408b8eca889719ec22549218476248249fc3d52b6517761ea86b50bba177a48bc6df122e58f42be88010f061df449880e92cb5070e0e182d6927320bc0f7493183de40da30fd6430c3d24be061802a91fb20bc06a8501117d1fd649383fd07ae06dc3d18f0111fa5904aff87590ebe040c10b87f528520cdc1919301036123f61eb96410d72086c3ac88fc924f20bc1a5967f11fb085c3c190368a031df410b413b8a0204ea335c66b0f211d761fd825d07a624b4136861303fe05c43ae939484db05b4099826c86ab0d5447e491991a251e2476c8ed0706344c1008d13124e2df42088918924f249c6bc820d1a2524b61e98a3e9183533446049298fbe138c34b893a924f0e0c4764925abae136248fc27f05160ec248dc57d1cb51ba637487da91db23b457b40178b66005a48cc1f717fd23b6103871885070a0ca9947f785061fda43cc28329b51c6657b887903fa2df21c4c5a50e9e1eda1c3c6cf0d2e139417988ed0e320e241c3939892270b9412d894e859f16bc27682ce90f321e4487c1f117fd243624b890b8cd20d2247ad4cf10ca495a43cc8790556344a428c30910a1237e0ff952291ab0c641a8487990f235e2464c089060641ba45dc30b296d05ee9eb888f290e03040bd86129123138c449487b853a0e64b4d832290f3082457b487391de507c03d8eca90e30fec35481e302da07fa1b7d63106de4f222b2c5bf0ac9112e225849c827704ec9f847878cd21e1a3dec3d5101a10cc6b3863d0f7921a631e843290ab1abca934787a7da50e403c84cc86431e1c9dc858706425364a1486db0dae03a4b2d806686430c84b3d43d18f463bf444e83d10ec615fc2be86af0d4a21dc0f7839d0e921f4c36d80e8908f1e243bf8066905305d4497480f87e21754407843e902b17540a381e68b5710a42d544cf87ae20544cd84cf0361031606080c5005520860e683932c95206605481af1dca0104015481580a24e14af88970899f133c4b848138baa10fc1f893c92c62203e1b781e290073b349eb47ff861a52da3f9c6db0ea1144e28994651b3d1f260a081cd199a3b1c1ca80c1026e05c401583931dca077a309c3fb03fe077a141c2830706184c50b820d13bd0a0e3e4891e823352dc1f883c9036e57fcb6788c905060c441d8811903fd1f2610487c8855b0f241f882ac8f1f0f5c2df878f03620144291843b0c7225c23ecc17b0d091f2e1bf82b48f93184c50b47b98946019a3dac5cd29f51ebe3ac81d68dd7013437547a98b5e2f423d3c44f08a217f400784368f1710dcaa4477b80fa500a388c6691119005e1e987d9017e4e0c06180168dab53842a687891119187e9e493010c3d1b2602395ba8d6f1dbc00884368c2b16c42f546138c261854100841112991a9e2d983d30fb20dbc9c146138c2625da30dc2ef28bd18662d7898c8c2f16c45e846158c26277c4bb82ab129a07f41c1891e8c2707c448f838303ee277a306c5af27ed182e34b96708c0b324406c8c0288e311c449645f9897a531ca1145dd84ba0c24ad642b187ca08dc17582b08b571a0427784a08b4f2f1c0fc8cda8ac3131c6b3455587ae3b0227fc6932bfd136e44b9262895f0f4c0e7449b863257e216ec25d05b9107e1ce93ba882f21ec46f43f787ee105c52e812b15bd105e092812916d90fde5a18ab5024e32ba1edc73d2b25005600a89868753005427f436f802a21ca1a9c01510f10d3e00a8868869700544384017802a005a156c0150fe50aae00a88ba8553005442a42a7802a596209cc01502710a1600a871082f700540bd4171802a05c210ec0151051086e00a8820843300542d34217802a2052105c015100507fe00a87fe83eb00543bd41ef802a1f2a0f4c0150d4d075e00a87b482d300543c54147802a1eba097c0150f5103a600a87a681a700540a340cb802a1f22033c0150c3100ae00a802a80770e543dc8748804f014c62140238392072c1c9857d03c500561ed8014803b590c0a9401580460e0c00a801d012a126c01180cb078e436c349802d12a200ec06985ab0d6e24fc309860d0c0a005430b802728fe52dc48d89e8804f019c011849b01960f1c86d8693005a254401d80d30b560de40eb94b70936032c0eb8217043202f420f83c721b6009c154890c804f00740138185043203a432882530e3a406482a82ad126103a610c8217021640ba069c95d004502f62ee824d04a64522033c0230706126c10c8015003a085c0338352813746948d7824b2369019e01d849b0046032c1e390db0d2600b44a8806712ba16aa033c49b0046032c1e390db0c26183430282190c2e085c38e86d500ce074448c83f113d202f2033c015003a158201dc49b0432005400e8217069e0cc426d803a8047008c17f89dc804704bc011849b0432085c033834b0f0a03a404d892701a63efc0d68385019f0d043cd409b8f0a0d2c0678381095d019e0978023093618343028219002a009c10b81690136105c155833100ce1e643418493029a054c2dc95b882d3008c1bd838101d2033c0f7409b8046126c10c801d042e) (q (ReplayFast.packedGroup 6 0x1d643cd416f8e7e204ca58816f0412224c301897b0fde1f8c56d497b96261f9c56b4893902605bc104893515f61f8c57f4549952a1f8c54c44e18a921e6a0b7c4e102de082457f82091126204c3f38ad29127082440984e10ea605bc4fc8afe9027138c10494b1102608341018ad30f962982409d4b10412283c2ea8a110bb213e40618aff15f6083405d82030b8a1a6c5698a61055a204c57a86c715fa448c449897b101e14348e64a1181862a32507d4b109c208241068a0d11762b4a506c20314c127de1048a7a92cb0be4110923a922f18e431e952691ff02ec593483b8fce1fbc6c348158d2e2c92270d49d126a138439fc20915d51b9e0fc820914f1138648b8815293a27dc10484e1102610fc4b280d715fe204c0618a0d0dce23fc41d873f070e2a5a506cb1111962a52270c20915fe082440a84e10fc62bea270c5c5041220540618a0709c228162ec949293ef082457f8815041228143f189f6940b17140618a0309c227de1018a688d2b2bec57e8a6107860472270c4e10d29205640a891784122a8a40ad49d0bb227dc1e5837f06f2030c30f85f101a20fc421f88152d8e4f9c1048a03122e17842f18a091e8a28147d84a098406295a502c72f193d27dea4e80c32962082450489f713fe1f7c5024a0984125274a5880c313ee27fc4658a02940f07e45374a05840629b248bc2030176245c52c4a038406294a500c1f9150927fe1018a6a93fb1a6c5cb49fb81b230124fcc7df15f927de1e483f10baa4cc4156874529460dfc0f19481039127ce05d8d9c922f08dc87d479d817202ec597459787d229c208ec7dd023902ce3ce80b282330e0c08c43878fba0e1a26dc1ab09b502f605e8596809f013c4f947f5922e1fd20f7c60703dd1cfe173873e92771f8c49d49bd87c226f22eecef90bb91b2624386c8914b01b4452438d876a0e32431c5ad10c527d666e95fd1861182e52a8aad0c162aaa45ec3b5117927ce61d82e505fa31ca477c6cf1a2d08ce68c8d07119630ea0d8c31f0ece019a027c30505de0bec614404b8466013c02581b0902b23bc40a49f184ae490a13fc0470875089e13f8227292d263e4c786a2902b4a147dc881481b72c2c06d49ef847a2cc414d425384b2094c93a452d8a5a36fa4f6c23f2bc6198439949eb8e8a51fa4edc3c713b60a624f4d17120ca03ac88249e7805a37e4349969493cb15f4a834815a50a3c3440a49e389920292238c471246e4a0c12592e893c3036464949df980e036464a49dd808a3fbc1688fea93b70e7c206429fac020a7a4ecd1330a9513662be858909b1275e30086090d05275676e854a904b06ec412484191a23c22269c08909a51bbe39c88410ddd274655180d914f5273e55787df155914b62968dd289a73efc32884d3205d2736b6a8fd8849f4184826824f2125272e2bf89972b7e152a059c02b125e02ca4a7c25f129d250e4a18d1a9393120423a9072938f1fb43f38d88938b1fb46c249c39a2e1f8c68d49c189fa4f6a4d8c4eb1a2d0a3e4d88bdc844b125c023849e83870c2412e83cd051e0a6c768873311a208940e140c7879a031a4dfc4fd0a9601f4a7d49bd87c60f745ec49bb867e37d24dbc305136b0bbc648493b89d624ea4d9c745250926c606c8c6e935f153c2a581772a010a163c48284935b19dc3918e7a9353504405246d582ea175436a49a78ed61e6a4d2c2ef060a2aaa4d1c30505de2ed24d0c4eb09c6342a4cfc5bf0f120d2a4cdc3230c12544a4cbc57f22ad264e34880668d5b1af43568066924b575449240d3894a034a4c8d5f3131f575c24e498d85fe0bac63b498789d6138c6ac497f87c60fa46334979a846010c24e49778cf619fc03345b58a06153a142c4fd050a211c21785b492db139c2718d3492d753f414a93c292cf02fc0a3c177028d24be05f892e92bb343468488c719451b6e2718aea8cdf0e7c7c6879c82fb17541fd939503c605f40ff44af89c6341a1b7c8eb118e344219ac7952c810a8610181f9163905be36f8e8e828f05bc0154145950a1f7c54140db8f3a0ec2061c1f90412030c53d838303f208345ee80c383721754b2886db07a64e1c19a83fb04ba4e540f180db06de051c0618145039212bc027858305320a841d88309277a453219ac66f07e2302436d881304120cd4b5b895d056a25964b28b130fd22c524b2c7df0fc62c4219ac2090cde0cd4604893515fd0cd6104866f066a1b6a4aec5d507e2078c0be8f8d037205143ce8ecd27aa5b244acc58301090cd62e285d507e2078c0be8f8d087e3024409938707a606e43ff8afd12b205143ce8ecd27aa5b242c183b1066a523c3498aa329961bdc57d495998124e1c4ac8ab7157e24a454d495998122a8c2ea82ad18124e1c4ac8aed12522c124accc09118e23a49c689538dce2bea4a7c0bf01661604257466fa93a1b6c282964d2ca223bc1c088210aa6083433785e10f2a59044a18d3318ee337c6918cab046e1d3c95549438fbe3462282c92d2c9a05d42a8850529c201e42bf802b015212ba337c92d2c9a594447781750baa253c4a185bf2c624f24b20944f069604cc05f87950f3219bc4a8c0790055253e1c08ca510425934b2888ef02ea253c3ca855129c201e42bf94a7095d253e66c8c6f1a32344411b874f257d1b6e36d83fb2c96080c4a6c20914c11b6e36d89449297) (ReplayFast.packedGroup 6 0x141e1048ab889a3543c0b6939b0aa6175c3d281b90b7a1f2426880b10b32141c30086090c1e1df40fa86e885731e0415c471984062e0a1b4c1b90f4a0ffc06a88bf27360da4a87416b86320ee442d816b107e5a4a194c31907ca0ca2135c9cd049a096487b416b8f3e216442d816b11d609aa389c22d2cee58349be87328def490c9be844526e64becb698faa8dc709448a446898f5a45a226ac4d5284a10bc3dc461f8d12187c82046e1a11642a422f907a8b97182c2e546d5872a5452090c39502411a56b488d828d17004c007818e86d34f941b446898d12092c12b90568d134acc12490aa8c3f48b412892708c17182c4e48a248c1711bc23d847d20ed181e8498d9708d2420a2e5cb992121168e02884368b3742749b08251254d165e1108ba08ae339f4a4a45158a5e31f43b544ff974208845df43eb8e621e643cb86770cfa4f3c3e9839d073e161c2c48749132506560ca88d32336067480043e7912e53521e1c84b11410ed650f940287234a34b149306870f08dc647426589fa22d210dc3fd0d720e1c10d83950716085c132806687171d64a0343878c0e1b8c4984351876a22f2025c3d70b7e581c02542e38daa5932159c3190f420acc1c887c710920d4213dc94704b60b8c421883309fe09ea178c3e310bd0bb636782f1260507662d495ec812b0ff404a41c78aa2265c1a793de812b249c2be96390fae1b8449c402595f228c457580950556071c36980252c1259441f88a1903b2574457e94d306fe17bc07a82ed061658141cb878285db1f441f3881f09be1e8450c83c283b30aac3698a1915fe15cc07a85ee838f2bac04a8cef01ae009415581c72ba22bf457d8697070e1f741768aa2838f0aacae896090c0656ac1bf8a6d16262c54583859b158602e434b81c6812b037c457802595d607648b180df004a07649bc95af00ca0f241558d9b016a0394514809513a20e2c18696b7073e534c42989ef013a54a41a1879913ba541405e438b87161e84a69837910a6137c1e1c5a915462a3455c8ac705ca096c1e0869d2a750766575802503b20f0c1f58af50da60dfc34a43eb804a076406f83c388061c642d495af0556048c51494d306f2214c57a85c709f6156420e851510fe221453d8a2b23c62b1a1c5c3eb0b2d076604a8afd0c2e037e53081eb14f502560128a2f15f900965758afb01be00941c583c3012a1a5c3ee95a703b21744ad885ca812b458c04a43c3804a23b406f838b26f20aac05a8afd0d2e1f741bc81890ae2182a1c5ca2922c626741c540df95f6009447685a30b8e187c155837f15fa16a434b87dd0786076408e95b114aa0de406f8a9b153a04ac24d461f804a23b42d185c706f2062457e86970fba139437b860b954629ec56395b102c61b1c90e45a3804a168c155837f15fa16a434b861f160e29b43058ac28c3f17441f88f8d2d3e0aac45b8b8f2d0228b4ad896610d8e28648838797226a1c4c89745a394521a2404a837f0d2e29842d181eb14e6182e05c81c78e9e1edc40381c685db56c40ecc6c701a2286489a40df81da2a9204aca8303d629aa012c617004a29e40f58a5f2d8656bcb2b861714f22bbc57980090ec6187c1bc96a9290236e4ad88ac501be2a840b180d905e644fa012d6c30c2e0024aed80950716510c3b1837902a2182cad8861501ca039c50b802503b20bb2012c58d192e1aac1bc80090ec61e8c14984091d9253e4ae380248d1329f40f58a628c17185c1e5837903120254004876302a21d64a2195db0716325c31b81030d8a034450c87910d161a2430a858d2d8e1e643058311142e08fc23890df226e14ec176460b87de51f4a7c801b28d63ab21c5ca6d03d62a1204acc970c2e0024aed93792b5e595c47687630c3e0de41c5869f1b7256c43cc8095283e28cc0eccaa303b21b3c57d41d98c162b1c06c81d894672c4c55782f31f7d207e5458ae714ba2b7c40f8ab48fa32b345438ac91562207c52c469594662982305ca7114ea1f4453942ed94ca2a9c55d82ed1601172e53d8a170b96586c47d88eb0d2a182a1e1c3bd0786295a519ca8d103e2ae2518cad315f2524420894b8945f579430f4a2d8ba2543c1ff886d0c065b622b8c4e50ae122f6b018f4f11791e0e73d8c590cee1cca2bbc6df10021e0c73d40ed8b521a5c1c380ed0aed0bb6176812b236d1f4618c87d094572b1c3b98af69453587457f45298b5a14a2513c39704c6397a511ca23089d15c637b85710aed289698c935508ee424a511c86b143d287650e8aa291af515c02288d6944315647d04a1f8cca53f416b4a1d8d9e2bfa50dc2f3134a2a7a50cc0bb0172294a50bc6cf15451b0631886c10c0e38ba50acafd15a61fac57d4a138c6a0d12508c7850e11283e5ad87ef16ed27e65bc8b2d0d322dda4bdc15f02ba2f2a47ec0b504f31a6401794cd04f1221e4438b4502522dca443c125024e32ca331c5650c3d18fe05b8c328733035445f86630bae0f2c3d183f103723c6431f893911fa547c130829d2a4e5a741cc4541910e150244ec89d0fc61fa46c4489d9b0a1f7c6c3489382be05745e348778bae0ffc75f939a905f25543ba46fd8bae0ffc7c6950f273606e43d283cb0dfa4f94350463f879a1e943b1889d105e1aac43b461d879a097431f861c84f30be413c4813947633621d4c6bb07521abc35281688e7f)))) (q (q (ReplayFast.packedGroup 6 0xb865a587e9169909de170822104b61e7c1f2831904ee1eb4b0c47df95321f7c54b48ff90fe088453748ef872e39ea3c3c787117d237e59482211681235e5ee88c58fda30121d9c209296a231213dc3b3279258c405a812304f5234e5dd8b9b2c1e2f1a462c2091501144e3a785128e171c2c7634137826e2cda448c6b3289522163b18ab890ff0b9c0778a72909723bc68d482992fe31dc1f28cde903f23bc63747518f0a26bc3a848198766186a1aac77306a90bb63f282ec81db1f7407647cd8de2286a24dc5a509351bf61c186fc8db70ecc4dc41399b3604e21ecc3c907b117e6000891e86471b6c01241ef8bfa07ba173c32505cd047e08f8322844f000411344c5898a17e23e4c97902a51ede2be89ca8ed708848774765a3b2245c219427191fe2d4a090c3830241018e031895b04e242d2031d26700c64baa38bc1f917b51ba60fc8bde8b3b07e45f2453f87720884b49452baae63efa293c3df176d145e9ec8516871708340fc8b9a86d3132429342a98726599a090c1f9041a048210bc31f175d082eb06800a83bf0b6411d83aa826f08845a7412197ba0e0c09b83ff0bae04840ef89331289077e09b8121041605041548ec7009a077a105c20b042d077e0ef852a842f0da409b420b824204dc29f85d912aa13e44c383ff10521d84ad988ed072a035445f86bb0716085c3c38639103e06a429541df841603520b9c1732bc104de09b81df181223b20efc121026e23b44108944826f23142ce876302421c5c374837b041a33647638141039a0e4c1ca813703be1d0e0ac887a83bf20640ef470b828216e4a6f85270eca3ca22cec8c502421c5c1068d1a8a7f04843e488c4846719a422941a787660bc2090c8c5024208cc3e581a6846714fc462812109a2154c0ab87cb11da167410682328b3b155c2e18c85184a2244649453f918a04842a988ed0aae170c26881570f9625544c3853f0d86167229fc121118a1f2c3db44d182da1342090c1210706069e1068d1082e305b41fd81b90f4658c42df821907ae04cc72f8263076253e4b204121924e05c409081a70a7e23b4462964d2c960e4c72d857f2ca230244bf80ef0b8a53843b687cd11f623ac463859c80472064011459d841a346229fc53f041a0e0c257453f8aae03bc2e2859d0bca1b0c44c938d14760dec67a41a7918a05c42aa964d11da58c409189270706212c27d85570b8a16742f288d7113504860b8892702420c6c47685570b3a0dec1068383034d0cd69c68a3b19e9069e2e284af0ed50486462831b11da13ec2ab8171124e17142ce96312cae1e3c469812110fe22040ac81a7110a226c29f85e5087a137424c896c82e323143b185bd02da05c4b26964b2d360e4c0e780c500da01e4b25839302ea30242a88797061e2fa4632870a82e30cd4462820d070605b40778743024605b466685bd288e4e0c060839302e2077c7728f6a866b231466689272c624f2409980c1018a05c446f88ed2c9a01e419a855091bf17142ab84fb041a58c409193c902da16741c185e9009e0c4c4d885e51136220428b874b12e2132c96f416d999a04840b688df02e104861fd861303c604cc13685870241234eb18812311a5249e10683831a35235e44088d38a2e1d2cb2048c5840608341c18b5c86d31d8c1b448c1841a2d0245ec20d16c91d0e68c8d130aae1d0a450c5570d8521ee18c960a8d230eac348485f841a2f6a425c20d095d2126101820d16cd0d561aa8a3a9087082453a483f84062e02419c9f319ee2e723e9d5732a26198424f463faa260b5a05cc0b90c7d1f463e887d28d9751ac4c041398b7a1b2c09c440f938e250a168c96f15fd0116a2b88d7008a0b44207481fa6b2483429c933a901f119c99e4807a146408c29e90848fe715fcaf547db87f6518c0ef42538e16094c7d7470ba5f627c483740a7a5e6029c98346ff9e4a1c2c37c86ff26c11c2e9b4870b26c5001e2e184eb000e3c523eccacd0fbe2b3a3ebca810fd22a0a3c8c6010bfa1e42173c1f905cd1b5e17294c885cf0e04173431f863e301a173c0ef13ed00be12d82e7118200ba18fc6cf180506c618f87850fe61d4436b81b100ce19f43cd47d3938a345a3e8c7e90fde3462337c1f917b903be3db837f01de318a297c1b9125a0f4c13686ed1f1a505c33780db03920ec43ed914d0c0207d4297474784062d02191c747064519e639786788f7302e405b8c2a81df03bc1c187b684c34ee4a2496a50bae0ffc3d281b91c56098443d47b78ec61ba61068ca481df03bc3b1820d043e1f2c6524331a9021a7c7b540ef8ec6083465280ef0dd2087c9c396cf06611e0e08c878180425aa23abccd30fbe3342374c7630dd2087a37bc7452d2d1ba63b180ef041a1d5c65246638fb2139e4628eca8663082455b86e9158624a455f42678fc62d3a077c20d0ec63294369820d0ec6329407791d90cc6087e1048a0881df08343b18ca507e206e41bc887301de1e041bc82eb0662087c35140ef9e8a571c765843f01dd087e10f822b045a1bdc00880130c02102c191826686631a049be809d09ce0cc439789368f0333043ef8cbe89cf139c65642678002099c1164391846e0e423b1c3810ec51dae2f2889911364e344758a3b13ea335a3b1c20d06fe526a3a4c69912750f660b785bd29ce203c0e7436987b20da2374c2091581) (ReplayFast.packedGroup 6 0x834101814484db170c04a88a0828b02ac0a28b5c84a70bec1828ba2828b0834055814501860254090949a828b02ac0a282532935051605588ed0b86025441c8121270e4fd42cf84af0dd2155c27d86c30bca16740a2889a84cf0e5c927425387fe175c19287a5012a04843ae852e843f02540908a6e82df02540b780c30241055e1f085268157055cad88253012a04843b180ab0f96087a129c0ab04120254090876302cf07e453940ab82ae56c404a812101564e6ca8785d7064a055c49a8f192d4a598444b8797113e08ac12940ab82ae025405595b102421fd4a2040ab84120c940ab80ab012a1764ad88121140a51040b388e7079231941308279044202d400593d709f1098604a8121140d055e104815704ce03bc19285d7078e02ac1304267870652ba0abc1570f9602540908a0c83df0254090816703f229bc540802f119602d49eb86e682cf07e4541415781560fcc0ab83c915e1055e04a81211b4102ae0b381ef0412055c1e480ab0ec60ad463280e5012a27448ae81f911fd07d64fd8c9282af055c055882e82af5104055c09502ce048204ac1f5012a20ec13381f51386025610681f904ce02ac04a826d02ae3c045dd426d83ea099c3e8409584ce09dc136827b012a30ea13dc267015603bcb23427783ea07e413380ab0bb209a413682d104ee506c068820316c6283c58c82fd017603bc06a939b059213e4880427784ce02ac3a3426d84f607d60fa820d04ed07d61368f0103e909de133894a83eb07d413b426d854207d60fa83d104d907d617087ed03f207d460242e183ea07e41338bdc85a313ac13380ab1342506c65442a184ce103a13bc267015633043f38ca484cf0dfc0fc827705425b0c16882e107061e0c13b82d104cd0b860558bc10fc62f12168c2a101560b443fa820907062822168c1f9015603bc5de42a183f209dc0558757122e1f2c10182e084cf02ac101826684ef0dfc0fc820901560e0c539887f11762822136c1f5015607e45de41ef83de0fcc36f830b2b8a23bcb0241f5815625540774145ac8222043a58516815702ac3f187ef028a07d468d40ab84da1f9c05581f5028a270a136c0ab03ea361a0a2c209054209b40a28383015607d413b96cf03f20eca150c32504da0514134804b2d860e0c11085e327925aa4005962f260109de05581f50a9109b61048383040602ac0fa8a690fc629b20a2c0ab03ea2272055c1f504da0514055802104120b42055c14504da0c9413b85e92bfe15acb1893c9025e17cc2aa86930156048c05a820d03f20a840b886dd12ae234c1fa965c854308341368277279202d4b18856b015657fc34996410be617a42aa83d70f4605140db85e30bb607d4150964f1052336418c8d1b0f42341c6378c3b07720b9425c42a186f61004ae7427783ea103c0a2c26d0706008413683c903ea07e4104838306f2019419287d9139e05141f282eb046e1ffc4398c650fbe0ee412d82211d660acc13b8b14804300842b5426d83ea09b4104820305270e0c530426d90921f9c4a5421b993a30e209dcc9f0a76405c8f3825123b9034e34084ef0b5610a409d849700e60314a2680d30b1d082e6db84451d65008601083ba83eb17640fa820b052609b404a87f50436591c52d84f901a2543cb3081ab1c8109b60fc820d0bc60a4c10581f50bb209b40ab85bf07ae57fc0e7872501ca2f8c14796b91c7e0bcc8b6426d840608341058b5c81b706e41e98f8d125a09b406d4293841607d43e8420b83ea24d4105829307321bf2149c20b0f9607d413dc83f0fd21c62105c3f303ea082c1e4838303f2082420687d70fea5764188420b870651020fac20b03ea0e0c417425f85360294321825f009a1324066420b83ea059c1f9832503f2082415083c9070601941bc884313a223fc53880e518ca3cd448841f583ea083410581571295082e106866e840b59043a5827a817302e413841f583ea20bc0fa883883f7107428941f583ea07ec33784d1129507ee0fd820509a223120fac20b03ea252c102c7ed040a22f2105cf1903f2235a0fac3250bb217840fa820b041a169a105c5d90bc6178419282931d520ff4400963d118615f40e5838b0442289c2bb820b1cce21bca89956b22a643a40759038841720043ca87972c7a16243be86df1d520a943e283eb041613d439686d10a21072ea6b939703951b4664f8643012254f2288c8c30d2224c2105d3550e62092c10543eb8de24a7c95292a909ea1cb432384590da24a9a149c7250bc20c941498237064a0fac1759283047e19dc28843eb97d20fac941472583f21c921f5c23f18b227b21a9d2a5252211e4827429383f20c3c072894f0bb2178c2f0885f0e4a08dc14986770e5e08fc94f4293852624b41e983eb073a14441a987fd051a575c0e481ad0b3643d425a92908a234fd411f96290c1217f44d34353a53e13d464f8353035a1ec49c143eb925a0f4c79a851107d51c961068ba88a230f4c0db828d0bf208c40e486012d790fae94f87270f86327c2be851085270f4cb0881a903560724149828d193e1c9439783ea83eb06dc3d2895503ea0ffca87939b0c0219f443b81730e8a0ec41e9830f17d208acac092e920c6095c91b4927828e589c015491f8632096c11082371d6e586201dc5870075099e1338b4a8eaf1d5c3f487e319a9245e5e187e91781)) (q (ReplayFast.packedGroup 6 0xdec08e82ef028a036c3f080c281b7001c06d8d82840720dc6b940db800e04740a2802f064a1e942688ec32a1e4e6c2eb83ff01aa056406b8ecd0d9a22fc763876d01b635cc00382ef07be1d3c0f7825b25ce1b5c1e18cea83df001c62a4157800e33c20a2c02f0822001c647802f0822001c08e8d81005e16fc1eb80ef0bd217cc72d964f000e17cc62a820519e1030e0d38cf0805f00bc061814502ae080cb0e94d3074e17bc072858709e21c2c47a81ef0fc208245d88bab14422eb20f7cc1117e2277c0f78bfa841300bc0a2820302ae17bc278820917e6232c5cf4209805e030c0a282032c3a055ca6983a70b0e17bc278870b05de082c2d983d32706048c104420b834e20dc608420990a60dec5e784fb0ab21ac2101c14502cf001c6004157828a030c017815702ce58749fa81f9132a080c5dc81a706f62e9a101d61d03f2080c60f81a706f62f52101d61d03f20ef46038f151206202430d4167800e2ecc60b87eb27ea3b1c5d080b50d320d420abc145018600bc0ab961d03f2059c5d741f98fd61f8460f4167818600bc0a281572c3a206442c885b271a23ac4638c111e2a30320abc0071d4a302c5d98c170e9e169417787eb088105160fb80c28243106460840c38706047406194d3074e17bc2c384f10e1613c447a80e5051e344468381ef10a504761c180aa81db16943a7888111d615ec28c84ab0711030e1c18c6f0706030c077802f077a2f8cb0e8be70b8e059c08e8bda81870e0c077802f2c3a030c189804f01b20482061cd17270e4fd42e483251a361eac076832b0fba4efc4ae402f818600bc0a281f7176d00be0178157028a080ca6983a70bde2fbc2c380e513f613c43858bf903f2303a101c1f7018507e647a81ef883a15648bf414582ae030c20183252c3a4f24b1895ff051205120b7c0071b01055e0618095800e33fa017c16f1926030c0b78157012a171c0fb8c1d0d9e1f9401787ce812b030c0b78095000e07dc60c416f8186100c1eb816f02f64dacb0e8c9503ee2ed44d187e5074e57fc45596b9042e4c0a0bdc007191d05be1eb85bf0186100c077936b03ee05bc3e285c705de57fc34996b902f60e9c45580e5063e18148ba417b91ba0bb426e88ab0bd905be06180ef03ee0f5c9b5840305de57fcb0e96b9074e22ac07289df042e45d2061c3830185059e9c3804f06261f1407280e7103e0a3c8ba4145ac820f5c3d181448187030c68c93c92c6257fc144964107ae1e8c3e28325028b06dc3ac837b229a5212090c0e501ce212c8ba40c38706030a08cc0071b0503be00380dc8187346cb0e80ab800e345204ad61d1b11001e1068006805f240c4048818800f080c061894d0186001c0178119079258141048763157204849eb80b50792223c9c380ef11ce0ad4476809504da02ac0a2816702f6521c309815904f221ec679416784f22c120a2c3c9111e4e1c04a8a8f02f6521c54387430c2502ae0558b1304f22a62090c88501de239c15a88ed07920fbc0db826d2b622bd42dc8a0b055a289c72d956b0b161a8476540ef8412281409080ef270e4f5c47e826082430dfc0b340ef940a1b9c0b788ed02420254b3e88e9271a206c069c379158d00be061800702320824551827b07d200bc0a294af01de0ad447682e705424e1c1de879f06f2034c4398a8d04b62b1c56e881b063208dc046822111f6082c3fd40ef828a00bc0778323154605bc47683c9012a09b40f785b914161ffc1bc8e5b071e3b2a0f7caed11961ffc547414583f221fa077c121296605bc476809503f2087c186837905a2210a017c209028a03bc1de82b507e20b9c0f7938727ae16f41508803016a161c0178aa311ce23b42e185a1012a254c47d890111d621f43d985e50e961574292842915161d24572402f81562abc589802f153107be13d8aa315f603b45754145841228143d594b303de4e1c37380ed024302ac500411984122b4c061c383000e2d7404a8121018623b42e185a101564fd49c381190eba1ba438b855703f2138c0a24119812a04849c393f5018623b433780ef095e04620a2c26d0bca0b8444c938d295104661368d10800f08240038119028a27fc1c18b64828b001c08c81f9041202542ec81450f8251048ec87530796297c173887f0da603445018a192d8e1daa0a2c383000e2d7408cc119052604641c18d1882330514010400784ee04645c180070527082457e40078706025409080c311da4e1c9fa88831a5e1674690836b000e31d208cc20907160a4c1c5827707064f241c880c1023252c21c8c3910ec64f2498085f4872356c42df96cf041207e45028a712cbe24ea1c5c27716ba082456981f90b8a025409093f5270e030c4d088ed07160dac2cf80951a2e34442ab800718dd0e2e2cf809501561ba42ab85e511324e341bd94a886d702543ae812084ef02ac6c48209015609dc424838314d909de13b81f9041202ac1c18a8502325b0c7808780853309741e6861d06d60a62198c2fb18c105ee1e4817a85c31d741bb837317750b46175877307210ad660483d885430fc42de83c927ae539c447833084f702ac57f42778156346a10fc095041229e4465821e828b02542f9812081571d8c1068095028a02ac13d8277054204841048ab285430514077875d0a0d09de0a280ab04ed09ee10188c084ef08340fc8bba828b) (q (ReplayFast.packedGroup 6 0x51464886810cfe05144db8403062a21b433d823f040a1814072915f046e33ca102c797117d03ce33f81450d0208144da85ef2c3a19fc0a2868108060c54167849520de03fc079910f13d645e2102c67f028a1a042018315060a4bcc2f78007092a122483788c925ba1e5c2c89306828b05140fd42038b620d2a0fdc3fd17d50516280963a801b0e4c0064091812205120ecd0f1038246ba0e6c0071afd069e3cb924082e3001c5bf416da6be1144a0a8741035d051e03c954282831acc15b89e50dd63b6206ec04b11da22bc0038d15012b012c47688af000e012c47680950aa633fa04ac023009623b404a831b0266208406e8147028205ba06ec023009623b406e964d0129037600385550bd203720a3c0070d29051683580f322ed03162de80c50056099c0e7413d8992533a099c007184d048600384fe817f001c17b8c3c8167001c69f40238706008a048c10b01f23fda011c04b11da22bc003804b11da008c1bd875d04ba24b49c383d30166037410e830912e60a6c05f85f709ea024449380e10c2102462248091132102ce003804b11da008c1bd875d04ba24b49c383d3039a02cc09981a9035a15444cb80dd2ae6073c184892f1dc204f421a84f505ae00dc429860b0e3a0a7a059c92d07a64e0c0e48967132d008e00383d3039a012c47680b30eda1e144cf878d02421044b2681752d36035c82d80ab02de0edc0a087e11942333c6c88d0105d21d3c18c883d065a048c0114141800e323c1018cba8243012c47688af009623b4059878d133e0f4c0e680e50f2a552c09040b3809623b428280e5009623b4496894f028e265cad5804b11da1414496894f028e15444cb827d07a64e0c0598ee100fe01cc0a285f306f607349c3843509ea05043cc8121812a04820a0c11d02810516003804b11da4e1c27b94e301b905060038d0503ee2fb209ec17700f21542090c00718e2329c6958be119b6347411b80d90e9e45a208ec08d0b9502ce09e8133016503b670a80668197001c08e404b87020e0c02580cb028a16cc0fb8bd11779032e652804b8706032c076814100960514a6983a70b0e17bc278870b0b662f44b0e8171024207dc5fe412189f6007c0fb855912ae04841f187e1083104865d2812117f505060a294d3074e161c2f784f10e1623d42d9802f2bfe04bcb2b93c90aaa1cb4394956b143e0264022801e8097012c07681450196534c1d385870bde13c43858d191a2213ec61d8d030ab2341c090c5a503f5012e07681450196534c1d385870bde13c438588f50b662f44b0e802f0a6259041bd95ff025e58c4b2b93c9009615543ac872d0e5204ccab58915143e063c04c866b008a130c1108c3681db051406594d3074e161c2f784f10e1623d42e085b317a2587401783d30bba0c249c1812306f603b44de812102821f8410581f7179e0bfc20c414183ee2fec6088bf1083a156417f92c4824300bc2d985dd17a205c2076cd1b1a3233643b98bdd036a058c6888d071a0613ec07685590a81032e0a2961d0b660dec5e883a70bde161c06593872c5e0504090816c828316cc0a083691d8d05b668d8d1919b209dc13640cb828a16cc5e8837b005e032c513821f028a0dec065827902da16cc5e8961d024304841068204824307641048218819705b40a285b32b962f441bd961d07a6032c9fa93830122048c1298121034e08363f087e50419069e0d3812182420764104c1f703f104864de81d905fe04820b6c1450b662f441bd802f0412289c0b6821f839a3b1c1c9956b062e5b420b6c14506f6082413c961d0b66346c10f81cb062e09dc0b64279805e4f24aff832f0aaa55ac08183170c7d08260a295cb06f6587406593f50122094c68d82091a3209de3ee8d1684a716cc1a5878f08950816129820484db28ec1b788fa8433346c4de81d902420c14198412183ee04820d3c209043208140fb81a709360c146064219937a086419a885884a707dc12981a684c31744438421f9a36082668c8813277e082210cc62b041b07dc60e420992ba231cb3e8d1e840b07dc5e641d983ee30820b6c6c71a5e31040b6896482e307dc602416d9a5e310434d8d0c82d70ec48a6899b2782107a0a2c00719760e0c003802f02e202ac0a287e103ee360c00380dd12aa30020a2c00706f602ac0b883bd005e07640a2816d10a239cc1028bd317420bec20c816b05e2302c3a58c1b0282560c2c3963c840b07dc0554145800e05140fb8209040a33ac6b58c4d05f6069a102c007040a30d462f820b85fe069a104c95502cd051600383bd0eba3aa40fb8c1b17a62fdc2d4814527ea5aaa0ecc007005e07640b68e73041207dc60b825317a62e8436d8699083205ac42e8c0b0e9620140a08dfd17da13a4339871484134e1c0ecc007005e08243ae81d9040a355a0ecc0070f5635a41de8c5b186a313418283dd03b1082600383bd1ce607dc60b84b117ed05ae1de8407088215d40b5420585f61a7405d838d2bf905c60038d81000e02ac0178205041205c407785e92c8257fc3a5869303ee2e845e98bf712ae165c05d88310a7d0826003802f0bba0372102c007005e0864749411d8b2a0372017c383023a16cc5e8811d2c6e00bc10281f717790816b1b8ca4823b0e0408e41459eee1eca08ec02f0185036e0038e928187001c65d402f805e10440038c8f000e) (ReplayFast.packedGroup 6 0xd8403d88a30fa60fac05985cd0596262211ac437221610d210ec1ab013a06ac4518533044a07120acd50502b21bc42f780ee82b308740ac41cd8bde073210ec36103df01eca13836d206e58420acc53305da127c174836100f608d40ac85ef05de0bcc05d821d06aa0b44a13961103de1ce40e642ed86c206ac6ea42e98a660d8422c84db07d50b9e23483e085cb10f4109845d08d24b1a170c39910a50b66aee800c85a310fc1684279aa1e01d49cd426da932009205dc1cd017605bc133802504da17a414d426d804a476410082d884cf0e041c184fa817707340c880bb02de1f040c88020817f0bfc05f40bb83e202ec10f8191018a0bea05dc1f101760732129c279018a2cba061c2e1018a099a05dc37f0322030c1e5960523b207f417280c50542099c1298b2f01a209b405d887308910b9613c82ed05c20b9c174833504b60b9405d83b92bfe5904b1883190d261d2c09195fa8187159436985f0800f001c06144298852127228bc30927e5144e3e086ed16c1103e3e0855316c1100603c94a687e7287cabe43eb87d610041f9840f21091446a0094028a0f05740af8bcc87bb0f744bd8ce88a0b569c0a84501ab3648e227fc96312be09344b044fb81ba13ae05584e7840205c20e7c269039d138e134879d016e2da2268c4d10346065c7e444d1a1a606747e344b189621e2a25cc19f033246820c9d015032640b210dc79d043602dc5ad44b1aa9201449c943b3997a04941d9446588ca46ec8e48475238d119623291cf08ba4702232c46908c912be893911308be4462255c19d0902068c8cf4213a5d2084c96844938b661a9c72f446588be46fa225c3d32d4d1126b6382370442438a09cc2070f8204e401242fb866207f414942a185f607f415a427784ee07f415044419b361f0221fc7e10439107e20f8ff122ca09248aa441f883e3f941258fe2883f095c371441988324a6c12492528833095c1289224881f1004232909a880f002ca2c96cd209910061f583f308f6118c84343f388fe11f440743eb8c0e365c240846b266d0fa61e08d58859715fc16543e3923a327a1f0c5370a72485a1efc3931de10f764bd815b17e90f660fc8c1c87af17342a583d18afe56aa1e1d4092266006c00781af070205521e0cd5d0d9e32121dbc81f109631da1b3c3672c210ece65e812917150eae3b4939287331b841cc846d08c24caa1ccd34908f24c42121c2432b6e418a121c24308ee11ac96043879ace26a200ed5b5003904e67c6813886d72a54159c1fd165d0ab60fe82ab018a05c2155c1f102cd05ee0bd81ef861603ba0eec04b115e23b20bfc5fd02fd073e47c80b716f5072e596869916f1072659a89fd16ed055e0ae815f17a904662f585cd11d903161db82a5018a10fc1f885d503c60ab460483c9036e1d147288ecd015e07240e789592901031615588ed009608fc1c383f1073223b402583790eb639440ee857d29ce045c1d983ab0792397c062807b27aa198c15580ef081a04640ab80890d463fe482280fb0cf1055e19e81ca8233046404483c907e2103416f88ed00960de41c3875b07660e64728857d1cbe0aac07791d903ba539c08b83ab018a01ec9ea86630bae0edc1b581ef02ae05bc12d83c1046e36dc15983bb86fe030a1dbc399055605ea08cc8ed00960de41c3875b07320fc41558e510bae04621c3c8ed00960aac1db8387047d0ede1bc82ab02ad0e1e476815f1d960fc41cc81e30afa4f54a53807709ce0aac1c3808920310ece15587ff01dd0e661cc94b687570de4476804b07e20f2444b888f1d96246c0f1439986160aac0774391a70e1f021c7c493008e10e2111c50f0446208c195438d9166113a1c5c2ab0411001e0038b88870f001c1c34025800e00921c4c0070b210dbe003905a86d7001c8fc4369800e37621a8c00714fd0d2e0038a92866b001c5d94331800e2e4a197c0071aad0cb600387f08657001c2b44323800e15b218fc0070acd0c4e003856e85f7001c5ab42f3800e338a178c00716050bbe0038d4c85db001c59042e9800e2fda173c00717a50b860038bbe85b3001c56a42d1800e3412167c00715790ad60038aca8543001c587429b800e299a149c00716190a260038ae284f7001c62e4279800e2e8213bc007172909b60038b7484cf001c5a44253800e2cf211fc00715f1087e0038c18843b001c6a742199a3e1f846c9420d84ba5a8c9da420b91a25182104c5b327420372102c1d707560b62101c435299e011c7ea40f397ca1f745f140d990da19ec33f8145047e1a0407980d92b6a080c2d895db2c660c5c1168495040a0a3c07280bc840b22fc06a87931cd61eea06cc2050cfe051406c8baf01b219fc0a285cf074e07ac59d40d9841203cc436867b0cfe051411f82cf0d02082c10c80d901ca0bac11b915f041a0c5210cc14517c630742b988b7046e50d43c980e50c0a45ac344916684170824079886d0cf619fc0a2823f0d020bcc105820d8f2e22da105c0e5062a0a3c7424209ac3a08144368b5503d62f32079c86d01e608243f58cfb19ea58740038cfb04161a0433f8145136e100c18a886d0cf608fc16782370f2e1c245f588bf07260e7c1069435001a0a7c14d88d12d020e04696833d030a0654012420d81a243c40fb8832841703cc10487eb0cfe05141008cfb2c3a2cfa104c6810cfe))))) (q (q (q (ReplayFast.packedGroup 6 0xea1f5c47500750236046803a810f021c01d43e789be00ea1f0c4e900750f56239803a879711f401d43b98abe00ea1d4c55900750e76236803a873311ac01d438f88d200ea1c3c46700750dce231803a86c7118401d436188be00ea1afc45d00750d5622d803a86a7120401d434988fe00ea177c47b00750b9e17782e6856f23e415b4167818a059a1a2d26f0a01064e25c8192866b097451342dba99e0e1a145c40301b900be152802e851318cc1c7424385124c7a0b6d5b502d9089e1458226827f18cc2d1409b8076090c40b8ea0812b0254b1f8a1101361e14b0495ab0bde0f5c4cb807d2a02502c3cd95d129a6145209cc46f00750256301893514ee0cd404d8935012a103a04dc09b126a04e42078ded0b7a02ac1038381004904e604d89350ba6103c09f8a7707fe04e405541b1a9f613f44ec409b8ba61e1443686030136033c06c81b10bce0b2c3a887b683631e1404d80cf03620364b0984f68137584c3c289352c7e06c416d839d07260c541cf8a112b6a026c1a2879b0ece0d24a1a938b009d0d1606c865b0d061d9c509409b85b60e4c1ce963f10da174c1a983450f320e044c2809b08e206840124353836228443c28349867e1e6c06c865b28610cd649a80aa8643158c01d431996c607ac5f1430f97b607ac5ad42f38efe16d20e6c681092a07320a5c14b0a7214dc8fe42ef87c2483c29e936485db47cc0a5853b25b50ba612e83c707de0ec2173d207267a14ec9a541bb837616bc2cc85d128d5099610383b684830b9c120826505d2127410984ed0a450ba608b807d07060de41bf82e5030a458c0a8426587060de41bf826485cf0e0c1bc837f0f32099613282e5818a22bc0b1426582a20f9c2d6826482c70de40c440d3804a17bc2788afb115e28a49bc80250bde132c64b8afd0fba4e1c5468699018a29ec069834711da06240b1921c85a353cc0bd4297852e1b1215bc1cf18a5007e3dc801e85370bfc14d429d85ee0bfc61c429b86060bac639421d835e08720ccc199034a066c8144199a422066484f411d823a128401d42898b6205b213fc001047a504425e941884e32cbc0fe834a83030feca008511144622340c04255824a049c6164225806a0292047c08f0075084e24f83eb0075065e03e9542808b011401d416d82da065a0e3c207047d065e1bf94a082db0dcc3d581598176050637880ee81d3107401d40b18162254201dc03b1a060e0c56e80e9044904de0fe802482671eac096c377017503a607480c510a503a601d8d0281671d1476b403b8166214c2e883a704022daa010c9a7000f1bc43d58133017616c400386770f2e1e64ab687bf0e5203a401d85e6803f1e745a2400780420e0c0a081970f561bc409980bb0b62185c0c895e52b6a001caf481592b5623b402580d102da084cab6875f0f2a59ac219801f008a55e40d584650986071c25781c1165e09c409b82730259071e06882e704fe071c419853b2239084e3d586f1017657942f785b10ac21cb4b068289003e012c0c88045042655e40d5886f28e2255c23284c31f1209fc12a959e85130a6c022821305122fa214dc5b1003d05060cb87ab0de204cc05d950d09e205044d54289a7620b5a13fc559038e058c67641c7838e480c22e9206838f0da423492008117416429d901880431eac37881330176534c3d586f1026602ec2d8827f00120084af291d90f2a1e64b6186172b6a1d94ad5809d0312071c0459573008909fe3d586f1026602ecada8384832f1eac378813329a602ea09ac79d16e602dc625408b804a054413f808b026a12ac8058475200504d68e7900908f246fa045c0d1004a022c09a835321463f5c811834d017104d60cb9025203a04d4815427f81a200940a883f705ca134486b421d8e9a00920e3c15101a200940c48bc907ee0b94869413382660dec0e3837914a1071e30b837905da04ce1bd8020825f16242f540078f561bc417780bb06ea001c33b812f06f213ec3e040078f561bc417780bb06ea0c840e380070d5e1ad4352872102d20dec1bc879b0eb2087421581330e2602747df400785de1eac37880bb06ea0ea4aff827f06f6001a13fc2e92bfe071c3d586f105de02ec1d4837506f6054404e827f011a4024803847b201509fe144822583fa2daa0e3c7ab0de20bbc05d83a905d2071c11284971c6657fc14e82ef05d2071c11287ab0de202ec1d484971c66127c39d827f0632476440682d0800f001c14d82cf02560bc20e3c1c723b2203444882b705a3087418741c785de199409787ab0de202ec0e3829d8ebe215435782d10f75071e33287ab0de20bbc05d83a905d20bcc39d83190eb20874033833506f20c3c1ea85950b0a0d240e3835f06b60a721a4c57106910cd63c6857112190c66174873b0f561bc417780bb0bbe1e6ca9381690db20c3a179c7ab0de20bbc05d86a5069e05a439f42ef8bde0ba638f95ff0f561bc417780bb09e2579427980f505ca16c435d82e90ebe10cc64b821d0e461c9c17942ef85d21d7c10e871f2bfe1aec391872706f20bbc2d884f12bca13cc07a843305ca0bce1798be904250bcead58ec485cb138c595421385ca0d8c10942ef86f21c7caff84ea85db0dec3e042e98e3e57fc3d586f12a4e55b43dd80bb05a315f4289421d8ebe1eba0acc7610d76218ca94870f0bdd01ee0ac821d0a66) (ReplayFast.packedGroup 6 0x488c32c8165081e21d4035807a82cb051c919806d247248dc29b81a6828f48dc02b9031020e48c401d806d24721224086800a820f01b491c8057206248dc0838399226648ca083c06d2472121491981a700ae40c491b81a5071101b602b9031246e19c47df836d00d649044518389246501ae02b81b52061015e08390e500d6015c00590e7008201b44768143815251e40be80e2820f015c083800a80f75014191406b80ae14c40b2806d009e54d402b806b23be01ec911853102ca09c40a192330ca6051c91e414380ae14c40b2800b045648c40bd90e504e248cc2468147028648e20bdc04f00ae14c4452816480d708ac91b853924661234243953700ae14c4485405780ae4694115848b246605ec10a822b091648cc027805700d6469210ad2370a6214e410a40578456013c02b84ed004a068491b417b8456013c02b84ed004a48dc13a822b091648cc0bd804f00d7125491c864b092248c491b8043038a488c035840f10ea501418f85090a1608da10ac68523bd015e115804f091648cc138805704ce125491c8491246218843258215085509d60d091a480af08ac24a9239091648cc3258491246248dc45488a727ba516c430840f234a015cab44271809e48dc298853904e205ee91b85370a7205ec92042719baa477a133c22b09de03ba11bd23f06822502115d237045648cc1c7837306be48e4005923118d608dc2788267013908de0779237045648cc1c7923906be48c4635828906e6002c25e895f1d76096c11b88ec84b71734a0c4237846e48dc1159233071e48e41af9231051214dc920879310c508de91b822b24660e3c91c835f24620a2428e957108ae477c29c88ec845755f403992370cbe48e41f588db2461050e1a2814283a749647df41b5834a48da0cdc797247106363ca923e830f142c6d293d1062505ee1b291de826f1a04077407581ca038c03a969e82670d4c01d9239027e48c2096cbd90fba2f5a091c3b9100d046650b8afa81f706940cd902a818707c4069402f805e25d41c1802f01f616f4a73830d01f60eec061812302320d2c0628351036a08840bd825b077a1e7c1948379056904660c380fb81860eec1de8325005e0c3418585f107e220bc13b8271044203ec27787270e5a027404681190842535c11584d927c5046681f903d208a56543e38795208503ee0bd827105be0b3400580fb06f20a8207dc25b020e03ec13a96250561030e01791d901861bc409640c385260bec06281f1043d00be11b802f0de2001c06180bb06620ddc09b40c3861a00bc06881190f3a08dc0bd818d01860f9c34e8913106a215c25b84f522461cac89083eb223d030e11b802f01860e041be40c3826608dc01786f1018602ec1bb82fa81870c340178119065e08dc0bd818d0d02074c16f85790e960e0c3cd802506f21db415981fd01850ace489882d108a2354150418d85660632099c237005e1bc4099837da98a009211bc5ef02320c3401780d10f3a0cbc1be969f0ba233bc1f881b906161cbc7288745015e08dc7ec83ad1f96092cb448fcc875b0eb4115437d99de0c2c049432f870600bc01282ab83fa07c458e4237a9a60232017c0c5061600bc0bd81dd154607c45d7402f805e06361c1802482270234089402f805e061e06282aa805f0314186830b26f200bc980956b031a00940f88089115e23b40c38379179a507c2838237203106ce0fe81f11635046608c8025036607f45b841b3818a07c45f94119865e116c017830d06160464427916319de185c439874506fa08ac5b88c4919ce35546ad8cb103660efc1f2874f123d04665f9845b005e07ac5b8402f8b6600bc08c445b8616321222ccf9d23fd1126184800d0a2d013e1c1804e88870f346fa41f7ab5615fc4cb95a308ad013e059804f088607dc58e4443809e02cc0f581cc83ef07dc5ae41c183d6070221fcb5f03ee2c7a1dbc5cd076d0fa616b8be887a3011c21a85ad2d190ede1e8854c825f1604097439f83ee07ac5ae431983ee0b66181831883b3440c86e853921fd07365ee8201163907061008bde835b4b1c969835f25d104ae962838f258102ce1048266809f099c20880b3009e08041c08b46816702cc0d582672866174476b81e307f604aca698314825706ac13385d103c650cc0598ed70c1a51fc095838105b104ae05981ab04ce50cc0d685d11dae1834a3f884f03c60fec71d8be929a6078c1fd950f289e0edc8db9109251207045a88237167102ce0d582670ba2078c1fd87452865013e0d582670ba2078c1fd943301260c54027874504ce06aca1985d103c60fec0d680930c2e0c944278e3b2a1e3b5c306944f28fe0b6422282ff0256435488490e501660fa41938799039a125427292e482571b1c09592fd0f3a0fa2095c2010f3a27e2059d0f112464392027c267109e06ac2e881e307f638eca19950f035a013c66f8b6718ee263411b8093062a46bc0ec812b008251fc69194dd1dad024ea6980b2809f099c19281ab0ba2078c1fd94330166099c0d585d103c60feca1981ad0c1a024ca69947f062a207ca2782d9088a013c91e843f11bd0b661cf839305b110fe0f183fb103e513c8db81c122110a2e1c0828a8857116433a432388b20c8a212c4590849107622c945c863f116418f431388b20c4a207c459088500ee23b803a880719cc01d43f788f2)) (q (ReplayFast.packedGroup 6 0xe12038c041070a16b407a810f184601c4a7188ec80e301040878025011e074c03840f583a601040878025011e07b40be8385184603d4476807187720b7c71480712ae614cc3cb812281eb308c3b485ad05be0eac27e8149138212c409f833b287e097c086829d0e661e7407a417d8082043c0128207021e13dc0208201021e009404781d305be05f411e88171ace10d4399800f284e134a0bec17d1a0d080617f8d1083db13d4087c041021e0e4405f41db85320e120bec32102f9074e020809c839b042c07c81111fd904ce16f87da820f034412e88e280f7041c1c1804129a601ea036c4f300f501060838383041201ac16f8041021603e4082806d05fe04cc0e684f103a6051c7e28f8903b601347e8835d07d63f620edc10501f2042c7e2806d09e210dc2fe86331cc609aa0e9d3b107e6432c863838f06be433463590c4839b51dc9d88e40836b3f5c1778fd8834f42bc1f59080833742b41f5907e831b41ec1f590a882fb03a483a4099a0e20fac843404d9fa23f4c1af8fd68083041c1c1820900d6010448c810707060824035804d09e201b2026c5ef020d0106083838304120134020809911a2043e4ba807a81434294857838f211d013607c8107070608240be810f031a013427888d10142066c01d839906a645eca049180833745fc1fb8363231e50248c240a1a7fe02842fe94030336463c1ce918483370e641a99186809b462c01d839906a645f48c1918d009a4d3c4798ed4831b043c16f810d053606348c5803b07320d4c8be91831b5a46320c6c18d034e45fc1fb8363231e066c8c241a780760e641a9917b2302066eab9879705ae07ecad2418d84ba13244f788d1072650aa0becfef020e0e0c104806b05be044403682ff1fda13c409980d111a20ed412e8feb28560d7c1c989ef1fd105be0b7912722360d7c88a416f82de444c1b0911882df0e3c1f591108097012c4764165809a1324a3f4133948607ac1758b3881270e7c0e6406b80be0594099806b02de024c677417b82f60e3c1af932c82f74d941b0932482df0bfc03582eb18dd017e0b281330ba20e2c03582df1356534c5e891630afe017c17188ed0752051c4f5803682cb01ac1c1829a828f042c0828fd6816316b427e95d3016216620a0c30305d60bdc6144133870601ac1b74131a11e42f429b90a480d701ac1c1807a821b0bfc18182f7187d01ae035810787060bfc055406b81ba0f14369916305fe01ac68d4103a11a428c080c35f20fd03761c180bb85fe0bdc61d407b85fe0c0c68b406d86320b641828201164501ae08280f90216017c1c1838101ba0b7c02794d312ea17bc03680d117d203d47ee8fd71fc21f1c1d48fdf11da1e5cad5831b0e6620ac035406d92ea534c16d806b17a215fc03682e311da0ea401b89eb1fad01b618d88ed075241d40748d0680d70c3c0748fe912323f4202fc2ff0706344202bc0571daa015c02f800b00d601b432f9403001e395482e862f007e53f482391332036419c107879720da01ec3cc906a80f7142c1a686570e7a0f6c46c93dd119e0a0cac2842680db197ca01800f1caa53f401d824924fd01ae02b94fd226601ac02f84fd00da1e5c4cb807b27fe1e64292407b8f6a5b2c27e80a504de01ec3cc86bb04f611640ce834b0706537c0f6407b801609cc124928680db53f4899835d0f2e3f9cb6587b50f321aec7cb80ef028202ec10f87230d1a2782035c05f00ae01ac319806d0796040403d804d087253943cc86bb1f2e05ba080ced500ad01b6036805680f701ac03d94e50b9a491c40b407b81de040414a873680db01ac8cb866680d701ac1e5813920b901ae830803b2585017e02b81d500d6418409c905d0666197c02f406b8cbe0f2c01d92c30666017e446810080b7539416585cd06ae359a02bc05700be0e641af905d00b600ca02fc057073200cc1af905d0c66002c10790670c521e5c3cc906d20de41ac29b86550e7a561c83486870f8e21e202bc03320be1e5c01d92c100ae016e26385610e5204c4360893f0205015e96d803b258218cc005820f25aa18a496e879925b21cf43d6958725ae193c34387c70dea0a0c482832c806700cc8308399259d00ce1b983cb20bd002e02b9031246e00cc1a992390f2e017c8ef95372482015c818923700660d4c91c803b246218cc02d92330cbe0f2c005958702621e646d6923d247648fc921838d000e193c34386250f5a1cf43e38a4b10f100ce02f91df00ae40c402d9233246e0674035805700b648cc02f91df0066074ca9b403380ae40c401991a500b648cc02f91df246e067419188890faa041c4cc403380b648cc02b903100be477c91b819d00da48e41a9807b090648c4019862104a2488c03f866d021a54dc191888b27ba10742548301004904360369239246e015c818805f23be067402d923306a601ec2419231030e063203dc07b0015041e1a3852a80f7015c086903080db016c919923700ae40c402f91df033a257c75d806d079600ec099800b246218cc4c18051097a48fc8cb8439244614242908547248254dc39e8657069a0cac20b877880db016c91980572062017c8ef9237033a01ae2429231030e076a02dc0572062017c8ef805b246e06741cc853907120c8c920888928b6103c325819a80bf015c81881472466017c91b8107246200ec03692390a66) (q (ReplayFast.packedGroup 6 0x90caf289ba821f06840cf909c81e702cc2c585830bd503be0fe81c881b71c1405940cb83e2032a069d61d0165032e06580f317cd032e0fc823707b1011624e80448047008c22a804480474fb424e4017a70e02ccad88023002e0316a5f8024818725841cd8dd2818304cc060812b25810306099812b0076417a019c03320c60e1c96840bfa0c24b7c1a980331daa4b82059c0db016605c40fe82ac8167036c1c1823f03e2059c06d409186a64b4a00ec1590166034c0f880c102b202cc05f802f01a6007447683b92c3a0244062809d06f20b94852902302be04b40ab40c182b216ccad580c302b24de40608281060e02cc06995af009200bc1e480c5036e10241d3858b010a542c412815301960d6c0c440cb8bde5874062821701ce56bc0cc84912a520de419b40c382b202cc06140c186f200bc18883ef02b256bc9bc80490b6658741e481b712560e9ca5193012ad60cd42c5808502d502fe4578158816707740ac4091824202440258089047d0246044809102420ddc11f4091824203140488383004a02cc05f95b101c902fe0408159019502ce012808f01660a5c01280811c8255aca3c810e812304841e480c522b60e0c04893f900fa02fc0608081011a04dc21440bf8242071a048c121038e0e0c1e4888f22b64f5c9c381210102007406281bf02b2023405f94730d3e050c048810f0526044c16740bf826e02540ac87950aa203bc05f84472c0a1bba0acc02f01dd048604481dd01a5043e04080cb834a00da05fc0ef056203d410f8351024202fc047810e803b032c017801d01dd045e0f8821681970f243d5840d07da056400ec1dd019658c4b2b93c90bde58bc980801c819757fc2df83c90f7e032c2b286bf0d564de4ad78023004a56c46dc828927ce3c041f696430f321a7c4a0941f09a503a60a580f901d103069eb915b111e030408b9481005605dc02542e39a1a1f946b742e186a60bbc83042dfa0ca4b841e592e885b31d04a0142d386a600ec99741a7834e429209cc3cb06e604e4838425584aa0b4c7b983531b910b4e1e582ef1ba1095612a8dcc85a3482429d9352859b0ac42788383056b07c401242b381ea027210ac2152a510ac60f882ad870608fa087c10f00150a8605090a5102e09da14ec0571c6d0a6612e896b05a5008eb1b802281b713ac05580da838f0e040e380ab004a07c40b38a76852f00bc16841c781564fec1bf8a768297052c17640b381ea13e2055c4110156031405981c681570314055428b8702008a144c63b052d0a0e0fe820716b509ee32d86832b4a1e5c13641cd839a2bea13bc277073200ec98a4277a11e0d7c840427586c64d12138c271262e41cc1cc930884e309c401d8363266909c6841835f212104ce09992d084df551cade41c1838210fa136c70903f631f20e5c5a30a4200662fe81cb0032500a0d8c7970361099eb368d1904bf1f946c442559ede0d247c24253800e3462123d09d070e4cfa11bc7e5184108b68f39025049247ba115d32326220e6483d4209841208ac1c7839d213908ae8448353267d08862e695731312115a10ac99d0f36218c3c885a2841f1e6409f8863102d0266107809906a60fdc985409981324212107c38f073a0d8483a4209a14e4d841cc93468407080484e907907d6429a100c20126420d4c994420187ee00ec9b041ff83fe422484e835f20f107fe0ff932107324c3a0ffc03b06c64cfa0f6c3d507964c820e5c5ff085e129a0e4c1c9165e1a6c0e54125971a0494093ccc7024e2d320f4c255165d076e9b3834926b1074e0e9932726b20f5485241d383a64c741e5908083a704e401d909881af009406b823f0c32076a06bc23f01ae5a7c0ed41cd8d9a15cc50e41138e9e0bc206bc23f03b6035c54683792b62074a06bc61715fa034c5308afb0d32035cb3887dd0291035e0698a61016e2bec47882fd101633bc06b8025039a0f8408941db81a6037a0e8c4ff074607420e9c1890eb60fc42e88e50839b03bc2d785d127ed06b625e85208293052457f417d8f9a269456b4149847e57240124133a0c60d8c962412b87320d7c82e4069835a04ac1b083eb25a1005611f802502da001c40686b9045a00540998ab9004a20340038069152a088417a800a80d3044454640158bde009400487990f2a325c35c816d101a08b427684c7013a0094aed861706f200542dd800727ce57442f583ef031222ac4e880e5083e19b417080e900d104ce56b8a891566044617c82210015043eb06957f088a3e5a07ac0f509e613bc1c182ad004903d627984ef01ea02ac103828b004903d627980ab09e6139a076c1e901d902fe17b825280db01ac05f806b00da009430c80f480db081c0fe841116b90106087804100da01ec05fc0bf072209b2087c07b0bde0dbc05f825d021e04cc53b410f8bde0dbc05f825d00f60b7c1c2810f1c4e1f02087c07b021e22942f780bf06de0e1453b810b02220fec0ff8dcb0639043e03d85ef017e0dbc16f810f113e3902087c011001e076c7c440e981d2043c29d853d2309043e426914081eb0bfc1818ad681d346248c98539228d01c61239042808301041c2814900e2074c07a81cd021e009404782df020a04441038e4103fa080c83980a901d216cc1e794e3092622544768893204103a65af80e916b50526020810f04d901c602080710882) (ReplayFast.packedGroup 6 0x4ce41e582468147009c0019089212a0dcc1234087804a071c50a406f85da0fcc0b84003811a009c84481ff0412427431987990f2e42dc859800300de1cf432a85372822395481e80510c5a403428783270eaa2334ac3952d2a7242c2037c0030546017629b88ec806312b416484b2804f009c20d82031daa197c4469409095a0bd40b3815311a1009e018817b29fa072c03792b1042201741268087127a4bd4a0880271a8e59bc18891d3225e113c9af886b1d8a56f43229215232a0ef4001834d022a028c11c406f8396068c018819f08463b54a04800f00de39520e5c0312652197c0bd94fd2526068c0e581c70d0618d4124924a83db1e5c13e41cb839605ea0d1c031033e05ec21194fd012e4ca494981a3039707b498d41a389ee1cbc12692c8812f1e9c11b8097046a004400794030ede17f4219851b06b5067e7cc8f430c660a9a0bdc03120f2429c319865f02f6164c21b417b8c66375c2118ed52812003c21c806f84b612f40964031806241e484e82ef212a375c211806f000604fe2a380fb0cd256f404b9403001e08d207dc153097a09ba037d09d05de4254338842329fa01bc11b827f127901be476935f0a76409a018c06f0061025e0e5886480df0d4c338806f18d2166a037c35306924d5c211823704fe095c93340318ce2080200cc191077200c400c80bf012e4d2c037817a812f0e3c1f5931300df011c04b806f0aa223b205fc0bf211a0e3c85640bf87320d4c9a54019834a00c41f28237027e02fc6f1819b1bc200640a980fa827f00c40c880730d92557c0d091d507d6470a00cc2370062378c0cd8de1027e087c27e89bf0b32006435b413f8062066c43281a1202503ee25e85990a8a03ea05fc07126b60d4c84b407185de0f2c856403180625a0c09f4031ad0602fc1dc808f211a378408183730c66425c0e3868311da1984018823704fe41640388056817f02fca52808f017e428c09fd13301f502fe05f83b92d0604fc1cc8103102e0a8c476413fa11a068c01d91cb027e4c4a05fc191017e027485140bfa6860d8c992813f033e4742019c033017d0b4e16983f7211e0dcc84c43f787960e6499d42d3a6b242941c393448533087c0a994ce812302441fc42778e6a1d32115c0c122660652004c63b0c6e00244ed86c6842f53f414c4091842e0e640484217a0be0e3c83241a7834e0b4c9b383f7264d07ae0f5822b06be085a13ac277264e09d485243bf877e2e1212fc7eb04bd0fe69749063073a4b421f6d0a326ca0e749a143e182664b1c974803b20c90f560fe820716710d561038e4484e309c409687a684e3205c219871b086a17f42c98212827309c409c827107aa41d41aa908487b30f640a184f702a60e0c145c3170516031a10bc363213d083e18b828b012507ae9a0822b0076422a080c1eb042d00c60188383006204041ec83170516083c0a980c78662024a018c65d028604041ec803107c2196c2fe809d21720fb418b809d217a031c08983f382a610ca1f6c36f07cf035c1f2c3b911d9031e04e90bd062a0c5c12e81130ac2395421987bd00060144063844b142a1bd41d9901282270a8c476893f07722852080c65d07c200c41ed8101211900c61f0814307b2198432e803b07324a7498993ff011e092492a80312bae10841c0837f022628549a943e182860f64330865d255a4d0c1ed90a306c64c949ff808f049249a401895d708420e041bf8113142a4dba1edc04f01390f66397814287ab09c41c383d526150f5e07f90d687a3054c0b843c582a60bd21dfc6cf16750ef69589195055e4dc20e0c50f0381075e03381d70d210eee2bf817084731fdc4138238876f08dc2c0816a85c70b8c3f587dd1a1d0e8e27e83a283ef4d241cc90a8816707dc05941cd839a02ca13dc27b0165088611080b2842b0854059426d84da02ca107c20f0165016e02d80b283bb077405943b5876e02ca1d6d58f01650eaeb1080b2874f0f4405943a3aa8202ca12dc25b016502c605880b2873f1ea4059407580ea02ca0fdc1fb0165090612080b2873722bc05942e585ca02ca0ddc1bb01650e461d580b2871b23cc059438b92ea02ca1bed3e101650dde29480b2825f04bc0594029805202ca1b7c3d7016508d611a80b286c30fe4059435b896202ca1abc50501650b2e16580b281b303640594145828a02ca130c26101650d4630b80b286970e9c05943478e1202ca1a2c61501650cee30680b2866f58ec059433593a602ca198cbd101650cbe43680b285470a8c059432d90c602ca195c8ab01650ca643380b283cb0794059431d925602ca18dc6a901650c66aa480b286234e4c059430fab5e02ca186d69f0165002600480b2861723840594307aa5202ca182ccef01650c0e4d580b28603458c05942fda9c602ca17dd36b01650be69bc80b285ef497405942f5ab5602ca178d60901650bb6ad380b285d7572c05942cf99f602ca158c84f01650ab6a1980b2852f495c0594293a90602ca144d4d10165090ea6980b2847f15cc05942378b9a02ca10fc5ad016507e62e780b28393174405941c789e202ca0dfc4ed016505c62f580b282d7179c05941678b6602ca0acc5b10165054e2d780b2828717bc0594137809e06ba099c133258a0fdc831413386a60fac82e412da9ca02ca095c65f29fa223416b4121882602ca089c0b3079a)))) (q (q (ReplayFast.packedGroup 6 0xa44a478fef00d2507c1b3952e80d3413c15783d480cb1e74628402980d200840e3802501ea021c47683b9005253f4511886b00da2aa41ea402981ea00840e3808711da00a400981c905da00941dc8065008a0244a678146810f00a400981c90042071c07a82ed010e0264032c8410e36019204cc0690052021c00981c905da0bd40dc81c701ea011404882a105320b6c02684050435021e00981c905da00841a281c7004a03d4a7e80e100da021c27087330a6a52ac19f80cf013a0f8a043c0f3002607240dc81c701ea008415682870ff21c4437b87450162153c08d821c80db004c0e480f5052a4e94a8040298026072403481c701ea05c4097821f102e01b404c836f0cba1ca40e380f52cea004c0e4867d0052021a04cc01301ea44cc1ae82ac810f008404e96b3018203b45f4406d81ea071c00981c902e2087c40b806900423b5404e806d018101a600983f1081a0e5c11481c70da60344182830d0042009407a80692cea44cc299962b0dee5a6c3a2814d29ea03e4115406980260fc420683970452071c369830501ea008406881c9037200940b8857f043e0d5c034804d026a0c840a3906280d31bdc1d3818100cb01a4082816e802700840e3802501ea026c04c802f00ca0b34009808f13ce02741f7808704ba0f1c10b89ef0089021e0688833009b3f647eb8da7071e0fac7e980971fa1004e04c82cd013601940e3872901ea59d4085802f00420094047812b010e013400994f48217246425d80d0809b1054419804c805308dc0e380f52cea04ac33e86772d66075a009c051001e004c01081c701ea087439a818506ca08dc014836f02e2160c04b40bb812e028204dc0e50042071c01280f5013200bc08a809d006d026604c8021038e52f401240998042071c15a408780420aca01ecda91b56071c07a809728163fa47f883eb1fdd005600a82ea803304741388212802b050c0a9809d0d9a026400a8317101a2854047803d0dea042c0138019097e131c3cb8177008900f63668315066e0c5c406808f12d200f43cb909b07720c8447682850432365200ac099013a026c00a808681371b3404d84c9098e009c37a808f033e066c83187971b5a18cc1dc8321068e006434188ed0f8e0ca46ca409b81761c0c37a809b004d02ee366808f01761e5c1a380190f8e34c417f906304564dec02b40bba0ca02ec0224099813a19c437d818f15f6044c0cf8099026602ee14d804101760fd410b419f811e132425e8df90336418c04883b929fa23b411b852d1f7e5064a08419b8536089405d418f8c8e027457d8113004e1a1c2548315062e0a9413485fb2a8a22c20bbd4fd2b7a151c2a18711018616641d080a282271b34263811301360a6c02080bb07ea5a3c10b823b1c5e0112089c6cd062e25a435e803d0f2e211cade8044807b1b3418a8337011e00f400c410b813a1f1c366876d068e2bfc37887030dea1bec3808027011e042c04e84f72126424483083590c620c5c09c811308650446366876d068e1f1c0108d870217346c3f581531b1205b44068c6d19820c5c0888c568033006485140e18c121dec179409b87c20754060408385c6356202fc31f27a21092010c243004223b40a18083038e017ca7a8011102e0c0400780e10e5e1ca411e93ff014a004c31980211daa026c085837b031d042e3cb814a81371cbc39183830136042c31f8be882170ae45f483f50409017e1c1819b00be00840a180830e5e1c8c394804b038e05dc068810b04ba0ac41fd89ac8337066c02f80210286020c39187290096071c105806b01764ec4224419b8042050c0418ed50e5e03c602780c080bf03c402f804f02ef03c4010814301063b5439780c101f30414026405f8042050c0418ed50e5e012c0e3820b0182017c07280f91fd23fbc1af8fea82175a54068825d03860aa414f40f182860084041872f1daa020408580c0817f02fc1f64083809e008447683810106011463484512b7a113c9af800f0bfa08c4059cc9f016614ec046819a8167327c0cf83530459020e1bd804f0042050c47681c70f4e02cc04182150869020e3cd823d001e014404180f101ef10640f240f18702327c30f83a9071e0e64805903b064e0cb465c40b38f4e08f43ca863d10d210dc180868b05ce130c059839d071e201a059c2e70166095c84240b3817e0d4c29d901e80e30f2c03882ef0a76409203dc40700f6107a04dc66107d101ee07880f7036900861bd807b046e0bb40d580b302ee090c11c809b280614d430485fd0702008204dc1ab047202cc11b824306f60bd42bf898905da05d41a5838d008a026c4348865005e0114a08808d193e187c0e081a28473050c11b82ed06960e3412183c30e5e026a0d5c1ab0167090c0598243070208dc1a582ed076a0eac0d7878905b108d626e814284230d8402541e5903a40d208cc265023205220c5c18903ca062a101d49115a508060fe820716b9056e0ab8cf902b630520ffc7eb17ad07a668b8d190d3230ea0e5c2c3063506c60f081e307f61d12094c3b3024a1a640f4412783e207f4a218815163504960938325025204920d1d00920160e3c802419fa04640741f590248057128c2528067089a00aa0bdc237036104560a180f5059a0ee41908bfd05e223b2051c31705ba0c52013c0030146009c1c3839926ad009e05180270006) (q (ReplayFast.packedGroup 6 0x20c046804f008a20441ec82d6811b00ac010827b0117013c02240838706008418a829b01e101c6027807080f70b5c1fa82d5074a098c9d7892080e30264015807100f606fc3cb808d0206008403881bf005601ec13d81eb0706044413a407b8f2e01ec2a880b680f706fc0a9837b0f3206a417a8331065a1a2c72a4071805601c4027821309920112038c02b009e016610981bf008a131c0388059070600841074071808a0e0c010806680b301640228213098e06fc1c1802100b6019e0cd809080b70e0c01081cb0629016610981bf070600840a98c9f01ee0e641c7903b0ca20a2c048403d8392024a016c15309464e0402c837c80570c74015800d02a600b40078c430f360bd4ade402d82a60bd4228402b801a0004a7e83c5282a56f49af80b311d900361e28ed48003000476a823701c1000600680010cca03b4015802d007a054c26b83b71d8900f62db80db015a53f44c58ec5046e054c1658598805b1904a088e1109a900aea80800f1d8a00ac1858c431a8e0c42015c777097a001ca80800f1d8a16dca7e898b04b610e404a88f6800316dca7e8001193e0f14ade935f11da026c1a9808b049604ec8214001805612f400680010616190402995d7045e25a40338669005a08dc12d89bf1a7500b600385b710d64d7c476802d07060c141b880d7011e0ee484d90230806055a016c86b09921dc400394fd062a028c1fd838114a100ae006802b005a19047088334805b16dca7e8407193e02940a982fc805716dca7e81bd080e1a4c0168333193e00ac435807a80570f2c2db82ef1ba6016a006c5b729fa07440068693098e13041998639005a00ac029822f28221ab412d8669007a020c063935f11da01c4067402ba9fa16dc7df8407021209aa006c5b729fa00ac006808d049e02f47df8651018e40ea05ed4fd0b6e014ca088c431a8e0c4401e80a5ab7a4d7c03888ec801b02f42db94fd000e5034052830b00a608bc6218d47006a00341bb83110b0e21ac9af88ed0c46079c30286ff077206bc4e840a5817a503425e80070b6e53f40e881531316029407a8a2305ae08dca0c8599087215141438f8881eb05047df40bda9fa16dc0e885fd0c8218f4446898b017a03d407d879a81eb03e47df402ba9fa16dc14a8623005617fc3208fbf01ea03e607e840681eb3b143328007012a1b92015d501001e006c762823729fa16dc0e884390056506412a940d1bf103b631c834e81c30c0c6d640cfa542093412740c7810600f41778259049d020e06782de807b3a2c06792e88063126409c40098012050a005c0ff2209002600480071ab635643f58d068013356c00480071ab21f746ae40098706009400581b3012a0cbc11f8383004a002c003830d060a09e45c7875b2d025a6c8f581452b62002407795c70061002e003800b01a6020a005c0ab000e07740128d590696007406983c905ca0de41cd840d07ba0fbc195803d078203948a240058ce2013c063811d000a030c7df4005809e19c4063811d01da02ec00282570015031e07680c70176120c16080f50ce2013c05d80c7058203b40c8825125060da40c391af01c24a2a07ac25124fd03b605d82c1009e19c407680f920ce03d431d8fbe81f3013c383906e81eb013c0c890630176031c07680f520ba0da480086712b823efa07ac6710906562a076c04f01da08d483040ed809e418c06380bb032219c4241905d0c420da480080ed08561924326906d24b2411a076c8ad280a0c8c18985310a16541483580e186863efa063c0c7009e008427b80cf85c2418c1a492de818f013c06780bb0ce20e041bd9573018d033e3388133037e0472063d5d71f7d02ee05d8179046e013c33880450702575c7df83bb044102ee0278671008a02ec061c3812bad02ee4768671009e002c05d8fbf04ae417c29c853720360db483640bb809e095c83140b78096054c1c180c6816b125427b409982a60a4c04c40b188860c5a04dcc9f045a14ec85692b5049249ca04cc21100d9025e0e48286810f0e0c03bc1dd012501b61c1809280d30b449a2404d820200ba01ec9df03ea1f74302403989060482017c3bf170100a60038142802713dc003c0f5038e001c010808f0049001e00380ab0025001e07a8021013a071c0148021004a001c103802f04a5001e0038029005e00840e3802503fa2d72003c0f5038e004c0dc80290e5e01a439680270f5a00bc0108025000e0ee447683af0fc200e4022803d061201b41aa804c80db03d40e3823d11a204f479482a30c7a566430f403d81a20adc026403981ea071c00981b900521cbc03487e10e5a009c3d6802f0042009400383b911da0c841d7872729fa01b40c68039009a2344068828d06121004942803d077223b4190861f00ee0e141f58341072241441578c9a807300bc01086f1056e073c18480770c4e00e425a88b92ab101de83b904920fa092c819833f188626cc1c2406da9fa030c04b406980c202ec0d34007805200bc00983af038e4294034806d04360adc3f0800700cb01943ce80b716f101b603480f500521cb4013802f0042071c012806d047a41d425a828280db00a418480f50e5e071c0368745193e53f403b804512fa50ba036c0290e5a01a405a83df05ee004a034c0290e4e427c6e7802f0e5a004c0e481b90042071c0128fd711a2034414682810612) (ReplayFast.packedGroup 6 0x3402483db005a0114009802180be001c023823700410006006804907b6011401880070002013427b8045005a017c7c48045005a014402fc1c9008d014602284bd005a00ac003946b00a2096c0104051808a13240b388e4802f011400380130992005c028404d85f256c426496b48003003402483db008a001c0b2805f06fe0de4aeb804d0122004c263839f00860824031946b27520004386836a809b003402483db00be0dfc01883ef06f200b40158007057a102c09783b1009a13da02fc00d00920f6c0228165005600c40038013098e017c0308051058e0c5c4a48df480a30114263803500a10186016802b000e0e541c993fd0672014202fc049001a00c41ed8013008a0594aeb80510586327a028c045098e001c0218026809b047c0dd94f916161e6a018c03101ca0e7c009403187b60134003800d0092011400c8149004a2bec3e284c7099234a428f8a1d041244ac01880eb23210066006804907060062026c007001a01240c88051060a0274022804d02b2059c10f81531056049c104404d80a200340248191013a0de400382eb008a0c1400384c905f206440b881f9046e0cac0268189033101460c8809d000e003402480188087131c4f14019862a0a6c048400d80860064003844f001a13da00cc04300320034227401980920064a0a80438086050a024c02913ae00541754043878a004a01fc10f201900363048014800700a468b40018002013c04e800180020b4c0e98003001a00fc9ae83cb215d00fe1a982ef2131003616981d30006076c85240039daa08dc096816b02a6205a000c00d000242949b3839d268a53f412892ae80030034000800301420d4c1cc934c8007000c0d38061027d000e6f283531f490006021800d034e00fc02f853b11da08dc2a8854f29f6140c1858561027a000c024800110d1012602f853b034e0124028405fa17a0d4c9bb405180a20d4c85d9045202a241c1114051a6ea49d489891d704e6088a024c00110c9010e00681a700c200fc0c99385008606740508de5027e1e6a021c08f21490036006843d04ea010c02488ed00a21e5c9b740498c6608dc0374043801a10f401f8539008623b2006c00d0086012202bc38301ad010e3cb8550801b0034007940a801b003472a8043075a0126476879700d1010ea7a8e55097a4ffc030835d1daa388412d400d800e13dc0068274807f3ac47578235241a00fc0df804324320124904940b294a3b54007902d046e07b4a0c9213007639549024049887a010c90c879700cd010e9098235241a00fc0df83eb071e0d4c90292090b6e40b201fc235241a015c90c807124260124816849109164814904862100f647b401f8043243e142c02f824b0a6e47c44379220808708d49068071009240b4248920500f647b401f80572432122c90486212426010c8d0850d00be14dc3ca9220808701ec8f68049205a015c90c8043009e071412591f080f70124816807b013e487a03dd21300f6009403f81a1234101fe02b807b046a48340388049205a122cae3807f067a1f2203fc235241a0124816807109221d2c183407b8092013c81640498102087402b92190092095c8f6404980ae486411a920d010201246a3804480e308d4009920c80af08d49068007016a015a033c0672411015e11a920d000e13dc8169213034a08d490684892412015c90f879300cf48842a8805111d9015e11a920d091e48140c39212809340b4033902d037e087402480ff21c1012602480572059019e1a9921280af3abc12b825104b247b48f891ff00fe0aea028c53d0a6e484a023c1b709920bec14b83cf035a1312019c2ab01bd00c684f86f3213500b67c38dcf073a3d5a015c02d00560e3c1ce8dcc805b3e146e883991eb100ae7aa83531b8900864768021005a1584a5d8031086a054c0b881f9005500c6023805104ed00b64768021043e0bac0b884c703f252ec015c3b914a257fc9c380cb26da07a40f994bc80430f6c0224015863a00840498015040600540498200804f011418b8066802b00c4016802b002a011426484c70716024c00b8066802b00c4055838b012600b4010802b02a61e5c13d801502f623b400b80270cc200cc14d814b0182062439a84c9097a0dd4492829c80670b5c03d86cb0082052a00ac38b012600549c38316802b0e2c13d802d0f2e00c40558093004200ac01988ed004e198400a809b0295009e13d86831c5e18cc01381eb01821be4a604033871600b43cb80310156024c010802b046e154400a86831c5e18cc4ea80c10192043200ac27b006607ac00a8274806719842fe827b0616395471b8f8929da015c038829a806302ac1c58093005a00ac01882130c661e5c34180a31caa133c0288e81062e05fc04c8032814700b40158213071602ac049817b0066005e18a8017062d00ce016802b04260e2c01886330d06198413d8797012600cc04dc04100f60a6a04cc2a3024244f43f94093863a054c17a802101ae023c049802d00561e5c1cf88ed02c6048a049c02d004200ac109804509920be41cf808d878a0aac06b408380520c5a038c2d707ea077a016c021028606fc04e4021805601c401081bf0106125c01689768107030c038402180e200ac0468ccb01860e0c0108083008a09ec408809301820374b47804081270f64022408d80e2030c03880210056))) (q (ReplayFast.packedGroup 6 0xb600f8531032e50e41a3401b802a0cbc020801f0a6200443c3800101b2005c00d8145003a4ba48fa80050a0e009200dc015065e010400f85310022541400080d90bfa4fb4039801b003a4ba4941825120c5006e008801f0a6217f49f680732a0a000406c801b1f0a05846e6401b802a004400f85310bfa114c9f68073002e003c0ee88d11a52020c1fe801b007e541400080d9065e089c64f400f802e007c29885fd27da01cc007801b0026034c0a7821c80230004008802f0062005c069832f003e14c404b818b2cc25a0400a8dd5008200b2018c0d900d65984019402f805e00f4197801f0a6200bc9f5800101b201140188036807b013c021402f865e005c00a802f007a00941678028807b000406c808b000203641978015028612440208031006702ec9744031800200440a280d9002e10b4a1d8337058a327a017c0d30022051400080d9046a482c9078033005e10b4185849123ca095c811402f800203640454029803e14c4005889302ba057c0ff80288023004c00080d9002e00bc022804701aa0ffc01e843b002200c2023c143000203640178045061600540728047059e00d2023d18f22a6095c7f7402f809e00bc0278774801b00340054035801607d414787eb0069003612f800c8007002c68c96490005007e00c804711da025400f800d801a002a00fc0150005003600687e1003d011e00a800b11da02541334043812a0cbc0c440298052056a01fc02904d900f60148c7c807700a41064039805238aa01ac0290c09001e00389848063001c728400b802a002c03b802f802a52fc018400b800e0054000833b006a0774035804f001606c40f0828728fe0074017400b806a0e04027806b032200540ba88ed0072007402d831b0076001c000833b0016050c09880ff131e123c3cc803d2dce242401f9351004e4c5201fc3892666009c9bf403da27244b40139116807700040058797131d00e600280390f2e4bea01cc00b014d00d6055800700020cec01a80248017001c00a80010676002c01c81e103c60a1c03c80e3072602a417d803b0402009201dc00703c60e4c0f08079050e038c05482fb2d3606c409b838105da055201cc00700020cec01c400b800e000419d800b0073021c00a80c48017001c03e80010676005401c802500d605d40d4804f0702065ca8293ed0c1219ec0b9800b0076007400292fa807706e411a83fb04c24f0c2fc803b01e6542a01dc0550906101a005c02903ba00540688317000a002a01cc0ab006b00541004031802a52ea017d06f01fe443a016d06301fe440a005c00b20c900ae0038170804f061c01d4021805235d200fc0291b0900760148314802b001c1c1834b00020de41bf82430676009400a801d03720c1418683f106020d447c680f306ae1d6c44b8dd51b6601d4066802d05d200c400f80650f3a04d405c800909350056003838306960dfc013815100020cec0128243005600bc1a295b10d8e03440188015004100c636380ef21b100be003802b07060d2c1bf802700020cec012824306f2221c0178f21028605c41a295b1092a15fc363879d088a04a4110912f21f2092c876402f804e00ac016c00707060dfc1a5800106760094044815104860d14ad886c7025200fa015c00707060d2c1bf802702a2000419d802504860de400e81b9060a0c341f8835101e639447a280af0056221c1d9812501121a5c01f93bd0d8e577c1e383b08057001c1c1801d060a3d141f88ecd0002090c04a834b06fe009c0a8833b004a00ac0d283d68057039c80781fd005d009e00380010512009ca7d83ad0f2a120c18c4027800e13f4144821f06fe00041a58383048222d41d187950071008607791da803b001c1a58383006500660038344802f001c1e840158f3a0022009c2ed000f008400b8007028600a400c8015046e015c1c181c90afa161c00e830f05ca0dfc0cc800100263ed4248894101d21e542924021846e001c02b81fd03e2072458e4017805208dc0038057070607240fc811707de00cc00b80068033001c0e4823700ae0aac003832b07de07e49e0858d0b160c3c1e4837906fe10348a682be802f00749f44015846e001c02b81c9121d004e11b848b282900360148d86800f08dc003804b0079001e00381c9297d001e0e494ba80030124006800107b6084a000c3db000e0054009815300020cac0b84001804200340248013073e001c00a8019000208fc00b8117039900860038015003200040068049004223b41dc817d02922bec04887c5142e147c00b4021800e005400c8001001a012404a80e70232005e0fb838f06a6422a00ac00709ee00541c1800102a60bd41f34015802600540068049008a005c0068049008a0084185801309920162010c00d0092011400984c9097a054c21880210702249402c4021802600540068049008a005e079831b0042294200ac00709ee003402480450992131c015801500a6575c320822f006a0b1c4a44015801a012402284c9098e00040038059002a009c300860f008637d4161804d07a6294407b81690daa02fc0c1805c800300041c1800d00920f6c0188017009200341ed800107020114aeb8031000e01b418d84f702ca0162000c031000200b4023831b14a101360588384808f00b40008305011a004a016c00d00920f6c0228007005a0be426482ea805b) (q (ReplayFast.packedGroup 4 0x2c19e802b02ce087c00487410045002e003800101b205140028641002e002410e802d008900260278008800b034c0038005066e00241fe82c905ee01b2004c00b0022005c00a801f004a156c00980191a2200843f58d76800b00541978041000e07ec00080d90f2a0024027800503de3efa004c007002a0cbc020800b066e0ff40a2800101b2005c00f838502da002400d8143001e0074790810702ca011200ec1d90f3a0f3401d401b802a0cbc020800101b2007c29881ef1baa3efa003c02700020364003879b048a00b41978017002a006c0278041003a004c022943b1f7d006e00d8027800e0cbc00b8015008200740028025070a05b401784cd0052009a017c32f002a001c00e8005070a005c01289e700821e940728f4501aa0ffc01c81950d1e0212013c4cd006a44fa002c015065e010400080d90286004400f8191009e001483292f723ee009c29c92c709064b4a003c011000203641978017002a007c2988041003a00bc00381dd009e00148fb85390a764b4c97c823327de23444f44007805e005400e832f0082001c00080d9002e00940a18031091606541a184d2806300541978041003e1e540a5402f805e010c3ca88be805f00b400a801d065e0104008800101b2007c05d92d30a6e1e5497c401b8eea010a008c0110036) (ReplayFast.packedGroup 0 0xac000801502b200340014001803e14c400080d9000e051446180050c82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37018 : (runProg 6 (evenMask 217) (s37018,get4 s37018 0) p37018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h72 h80 h84 h92 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z6752,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4573,Z7353,(R u16 (R u8 Z791 8) 16)⟩,⟨Z1604,(R (R Z5287 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6066,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3708,(R Z6847 u128 128),Z141⟩,⟨Z1124,Z4933,Z7570,Z1124⟩,⟨Z1838,Z5549,Z1838,Z1838⟩,⟨(R u124 Z2671 124),Z6226,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z365 8),Z3885,Z6974,(R u8 Z365 8)⟩,⟨(R u20 Z1219 20),Z5036,(R Z7681 u128 128),(R u20 Z1219 20)⟩,⟨(R u109 Z2116 109),Z5701,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2848,Z6442,Z2848,Z2848⟩⟩,⟨⟨Z556,Z4236,Z7131,Z556⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5168 u39 39) u103 103),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2315 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6624,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,Z6771,(R u65 Z28 65)⟩,⟨(R u20 Z894 20),(R (R Z4644 u39 39) u103 103),(R Z7397 u128 128),(R u20 Z894 20)⟩,⟨Z1734,Z5312,Z1734,Z1734⟩,⟨(R u49 Z2525 49),(R Z6098 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3765,(R Z6866 u108 108),Z194⟩,⟨Z1146,Z4970,Z7606,Z1146⟩,⟨(R Z1870 u108 108),Z5580,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2756,Z6274,Z2756,Z2756⟩⟩,⟨⟨Z455,(R (R Z4092 u39 39) u103 103),Z7010,Z455⟩,⟨(R u93 Z1293 93),Z5068,(R Z7749 u108 108),(R u93 Z1293 93)⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨Z2870,Z6478,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z578 16),Z4352,(R Z7187 u128 128),(R u16 Z578 16)⟩,⟨(R u93 Z1491 93),Z5217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5868,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6666,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6803,(R u65 Z62 65)⟩,⟨(R Z985 u84 84),Z4702,Z7510,(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),Z5462,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6146,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3823,Z6888,Z282⟩,⟨Z1179,Z4989,Z7643,Z1179⟩,⟨Z1956,(R (R Z5631 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2781,Z6366,Z2781,Z2781⟩⟩,⟨⟨Z498,Z4142,Z7059,Z498⟩,⟨(R u92 Z1349 92),Z5116,(R Z7778 u108 108),(R u92 Z1349 92)⟩,⟨Z2212,(R (R Z5764 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z6550,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4418,Z7251,(R u16 Z682 16)⟩,⟨(R u29 Z1509 29),Z5243,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5990,Z2382,Z2382⟩,⟨(R Z3208 u128 128),(R Z6708 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z6821,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z4913 u39 39) u103 103),Z7544,(R u93 Z1077 93)⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6188,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3857,(R Z6931 u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨(R u20 Z1202 20),Z5015,Z7661,(R u20 Z1202 20)⟩,⟨Z2044,Z5666,Z2044,Z2044⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨Z524,Z4184,Z7099,Z524⟩,⟨(R u92 Z1394 92),Z5143,(R Z7818 u108 108),(R u92 Z1394 92)⟩,⟨Z2253,Z5798,Z2253,Z2253⟩,⟨(R u124 Z2984 124),Z6586,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4524 u39 39) u103 103),Z7311,(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2454 16),Z6022,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3268,(R Z6730 u128 128),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R Z6757 u108 108),(R u1 Z15 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4602,(R Z7369 u128 128),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u92 Z1637 92),Z5292,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2512 113),(R Z6074 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 (R u8 Z158 8) 20),Z3725,Z6851,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1131,Z4955,Z7574,Z1131⟩,⟨Z1850,Z5555,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4054,Z6978,(R u8 Z369 8)⟩,⟨Z1231,Z5046,Z7733,Z1231⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨Z2852,Z6454,Z2852,Z2852⟩⟩,⟨⟨Z561,Z4314,Z7143,Z561⟩,⟨(R u29 Z1470 29),Z5173,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),(R Z6634 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z6775,(R u65 Z32 65)⟩,⟨Z928,Z4654,(R Z7494 u108 108),Z928⟩,⟨Z1749,Z5427,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6114,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,Z6870,(R u65 Z221 65)⟩,⟨Z1154,Z4974,(R Z7614 u108 108),Z1154⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2768,Z6282,Z2768,Z2768⟩⟩,⟨⟨Z475,Z4102,(R Z7017 u108 108),Z475⟩,⟨(R Z1328 u28 28),Z5091,Z7754,(R Z1328 u28 28)⟩,⟨(R Z2185 u108 108),Z5743,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2878,Z6486,Z2878,Z2878⟩⟩,⟨⟨(R u92 Z594 92),Z4366,Z7209,(R u92 Z594 92)⟩,⟨(R u93 Z1495 93),Z5224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5958,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6676,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z6808,(R u65 Z66 65)⟩,⟨(R u20 Z992 20),Z4718,(R Z7524 u108 108),(R u20 Z992 20)⟩,⟨Z1800,(R (R Z5473 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6154,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3829,Z6893,Z293⟩,⟨Z1184,Z4995,Z7647,Z1184⟩,⟨Z1963,Z5637,Z1963,Z1963⟩,⟨Z2785,Z6371,Z2785,Z2785⟩⟩,⟨⟨Z504,Z4156,Z7082,Z504⟩,⟨Z1374,Z5122,Z7783,Z1374⟩,⟨Z2235,Z5772,Z2235,Z2235⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),Z4442,Z7259,(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5248,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z5998,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3228,Z6715,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z6825,(R u1 Z103 1)⟩,⟨Z1095,Z4917,(R Z7550 u108 108),Z1095⟩,⟨Z1826,(R (R Z5524 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,(R Z6952 u108 108),(R Z352 u103 103)⟩,⟨(R u20 Z1206 20),Z5020,(R Z7667 u108 108),(R u20 Z1206 20)⟩,⟨(R u8 Z2049 8),Z5674,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2836 u103 103),Z6418,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z536,Z4202,Z7104,Z536⟩,⟨Z1402,Z5148,(R Z7823 u108 108),Z1402⟩,⟨(R Z2265 u60 60),Z5809,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z2988 124),Z6596,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4536,Z7315,(R u16 Z778 16)⟩,⟨(R u29 Z1568 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6030,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3278,Z6738,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z6761,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4618,(R Z7379 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6082,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3732,(R Z6856 u108 108),Z176⟩,⟨Z1135,Z4960,(R Z7590 u108 108),Z1135⟩,⟨Z1857,(R (R Z5562 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2731,Z6256,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4074,Z6992,(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5052,Z7737,(R (R Z1250 u72 72) u84 84)⟩,⟨Z2156,(R (R Z5725 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2857,Z6462,Z2857,Z2857⟩⟩,⟨⟨Z565,Z4326,(R Z7154 u108 108),Z565⟩,⟨(R u29 Z1483 29),Z5183,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5846,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z6644 u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,Z6794,(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z4670,Z7502,(R Z933 u84 84)⟩,⟨Z1756,Z5443,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6124,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,Z6874,(R u65 Z233 65)⟩,⟨Z1169,Z4979,Z7618,Z1169⟩,⟨Z1940,(R (R Z5617 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2773,(R Z6292 u128 128),Z2773,Z2773⟩⟩,⟨⟨Z485,Z4114,(R Z7026 u128 128),Z485⟩,⟨(R u92 Z1335 92),Z5096,Z7761,(R u92 Z1335 92)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R Z2887 u128 128),Z6534,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z618,Z4378,Z7224,Z618⟩,⟨(R u93 Z1499 93),Z5228,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z5966,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3180,Z6684,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z6812,(R u65 Z70 65)⟩,⟨(R u20 Z999 20),Z4904,(R Z7532 u108 108),(R u20 Z999 20)⟩,⟨(R Z1813 u103 103),Z5479,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z6162,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3847,Z6897,(R Z297 u72 72)⟩,⟨Z1193,Z5002,(R Z7653 u108 108),Z1193⟩,⟨Z1971,Z5648,Z1971,Z1971⟩,⟨Z2809,Z6382,Z2809,Z2809⟩⟩,⟨⟨Z508,Z4162,Z7087,Z508⟩,⟨(R Z1382 u28 28),Z5127,(R Z7795 u128 128),(R Z1382 u28 28)⟩,⟨(R Z2239 u108 108),Z5784,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2967 u60 60),(R Z6568 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z722,Z4466,(R Z7276 u108 108),Z722⟩,⟨(R u93 Z1533 93),Z5252,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z6006,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,Z6721,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z6839,(R u65 Z117 65)⟩,⟨Z1111,Z4923,Z7554,Z1111⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨Z2628,(R Z6208 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z357 8),Z3877,Z6959,(R u8 Z357 8)⟩,⟨Z1210,Z5024,(R Z7671 u108 108),Z1210⟩,⟨Z2070,(R (R Z5682 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2840,Z6426,Z2840,Z2840⟩⟩,⟨⟨Z543,Z4218,Z7112,Z543⟩,⟨(R u92 Z1440 92),(R (R Z5157 u39 39) u103 103),Z7833,(R u92 Z1440 92)⟩,⟨(R u45 Z2297 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3017,(R Z6604 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4550,(R Z7331 u128 128),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1582 93),Z5276,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6036,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R Z3285 u60 60),Z6742,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,Z6766,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4632 u39 39) u103 103),(R Z7387 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5305,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6090,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3758,(R Z6862 u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1142,Z4965,(R Z7598 u108 108),Z1142⟩,⟨(R Z1866 u108 108),Z5568,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2749,(R Z6266 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z4086,(R Z7002 u108 108),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5062,Z7742,(R u29 Z1255 29)⟩,⟨Z2161,(R (R Z5730 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2864,Z6470,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4340 u39 39) u103 103),(R Z7166 u128 128),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),Z5208,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5855,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6656,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,(R Z6799 u108 108),(R u1 Z42 1)⟩,⟨Z962,Z4689,Z7506,Z962⟩,⟨Z1762,Z5455,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6136,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3816,Z6879,(R u8 Z262 8)⟩,⟨Z1173,(R (R Z4983 u39 39) u103 103),Z7624,Z1173⟩,⟨Z1948,(R (R Z5625 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2777,Z6352,Z2777,Z2777⟩⟩,⟨⟨Z491,Z4130,(R Z7035 u128 128),Z491⟩,⟨(R u92 Z1344 92),Z5104,Z7771,(R u92 Z1344 92)⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨(R Z2891 u128 128),(R Z6542 u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4396,(R Z7237 u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5234,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z5978,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3202,Z6694,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z6816,(R u1 Z89 1)⟩,⟨(R u20 Z1008 20),Z4909,Z7540,(R u20 Z1008 20)⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6178,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3852,Z6912,(R u8 Z308 8)⟩,⟨Z1198,Z5010,Z7657,Z1198⟩,⟨Z1975,(R (R Z5655 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2817,(R Z6398 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z512,Z4170,Z7092,Z512⟩,⟨(R u92 Z1388 92),Z5138,(R (R Z7802 u108 108) u128 128),(R u92 Z1388 92)⟩,⟨Z2244,(R (R Z5792 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u124 Z2973 124),Z6578,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z750,Z4518,Z7285,Z750⟩,⟨Z1552,Z5257,Z1552,Z1552⟩,⟨Z2435,Z6014,Z2435,Z2435⟩,⟨(R Z3261 u128 128),Z6725,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z6843,(R u65 Z127 65)⟩,⟨Z1118,Z4928,Z7559,Z1118⟩,⟨Z1834,(R (R Z5543 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2660,Z6216,Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3881,Z6966,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u20 Z1214 20),(R (R Z5031 u39 39) u103 103),Z7676,(R u20 Z1214 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5694,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,Z6434,Z2844,Z2844⟩⟩,⟨⟨Z548,(R (R Z4224 u39 39) u103 103),(R Z7117 u128 128),Z548⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5163,Z7844,(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2310 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3023 u60 60),Z6612,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4562,Z7338,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z6054,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3320,(R Z6747 u128 128),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6754,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4582,Z7356,(R u16 (R u8 Z792 8) 16)⟩,⟨Z1606,(R (R Z5288 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6068,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 (R u8 Z147 8) 20),Z3710,Z6848,(R u20 (R u8 Z147 8) 20)⟩,⟨Z1125,Z4935,(R Z7571 u108 108),Z1125⟩,⟨Z1845,Z5550,Z1845,Z1845⟩,⟨(R Z2677 u84 84),(R Z6232 u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R Z6975 u108 108),(R u8 Z366 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5037,(R Z7684 u128 128),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u109 Z2121 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2849,Z6444,Z2849,Z2849⟩⟩,⟨⟨Z557,Z4238,Z7137,Z557⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5170 u39 39) u103 103),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2316 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),(R Z6628 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z6772 u108 108),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4648 u39 39) u103 103),Z7489,Z908⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6100 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z6867 u108 108),(R u1 Z195 1)⟩,⟨Z1147,(R (R Z4971 u39 39) u103 103),(R Z7611 u128 128),Z1147⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6276,Z2757,Z2757⟩⟩,⟨⟨Z459,Z4094,Z7011,Z459⟩,⟨Z1304,Z5069,(R Z7750 u108 108),Z1304⟩,⟨Z2182,Z5737,Z2182,Z2182⟩,⟨Z2872,Z6480,Z2872,Z2872⟩⟩,⟨⟨Z580,Z4354,Z7202,Z580⟩,⟨(R u93 Z1492 93),Z5218,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z5922,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6668,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,Z6804,(R u65 Z63 65)⟩,⟨(R Z986 u84 84),Z4704,(R Z7511 u128 128),(R Z986 u84 84)⟩,⟨Z1789,Z5464,Z1789,Z1789⟩,⟨Z2574,Z6148,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3824,Z6889,Z290⟩,⟨Z1180,Z4990,Z7644,Z1180⟩,⟨Z1957,Z5632,Z1957,Z1957⟩,⟨Z2782,Z6368,Z2782,Z2782⟩⟩,⟨⟨Z501,Z4146,(R Z7061 u108 108),Z501⟩,⟨Z1353,Z5117,(R Z7780 u108 108),Z1353⟩,⟨Z2229,(R (R Z5767 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u113 Z2933 113),Z6552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z683 16),Z4422,Z7255,(R u16 Z683 16)⟩,⟨(R u29 Z1510 29),Z5245,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5992,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6712 u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R Z6822 u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4914,(R Z7545 u128 128),(R u93 Z1082 93)⟩,⟨Z1823,(R (R Z5513 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6194,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,Z6946,(R (R Z349 u72 72) u103 103)⟩,⟨Z1203,Z5016,Z7662,Z1203⟩,⟨(R u8 Z2045 8),Z5667,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨Z531,Z4186,(R Z7100 u108 108),Z531⟩,⟨(R u92 Z1395 92),Z5144,(R Z7819 u108 108),(R u92 Z1395 92)⟩,⟨Z2257,Z5800,Z2257,Z2257⟩,⟨(R u124 Z2985 124),Z6588,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4526,Z7312,(R Z773 u80 80)⟩,⟨(R u29 Z1557 29),Z5264,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2455 16),Z6024,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3272,Z6734,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3395,Z6758,(R u1 Z16 1)⟩,⟨(R u16 Z796 16),Z4604,(R Z7370 u108 108),(R u16 Z796 16)⟩,⟨(R u92 Z1643 92),Z5293,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2513 113),(R Z6076 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3726,Z6852,(R u8 Z159 8)⟩,⟨Z1132,Z4956,Z7575,Z1132⟩,⟨Z1851,(R (R Z5559 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z6246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4062,Z6979,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1236,Z5047,(R Z7734 u108 108),Z1236⟩,⟨Z2150,Z5721,Z2150,Z2150⟩,⟨Z2853,Z6456,Z2853,Z2853⟩⟩,⟨⟨Z562,Z4316,(R Z7145 u108 108),Z562⟩,⟨(R u29 Z1473 29),Z5174,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5839,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),(R Z6636 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6777,(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z4656,Z7496,(R Z930 u84 84)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6118,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,Z6871,(R u65 Z226 65)⟩,⟨Z1155,Z4975,(R Z7615 u108 108),Z1155⟩,⟨Z1930,Z5607,Z1930,Z1930⟩,⟨Z2769,Z6284,Z2769,Z2769⟩⟩,⟨⟨Z478,Z4104,(R Z7018 u108 108),Z478⟩,⟨(R Z1329 u28 28),Z5092,Z7755,(R Z1329 u28 28)⟩,⟨(R Z2186 u108 108),Z5745,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2879,Z6488,Z2879,Z2879⟩⟩,⟨⟨(R u92 Z599 92),Z4368,Z7212,(R u92 Z599 92)⟩,⟨(R u93 Z1496 93),Z5225,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5960,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,Z6809,(R u65 Z67 65)⟩,⟨(R u20 Z993 20),Z4729,Z7526,(R u20 Z993 20)⟩,⟨Z1801,Z5474,Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z6156,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z6894 u108 108),(R Z294 u72 72)⟩,⟨Z1186,Z4997,Z7649,Z1186⟩,⟨Z1966,Z5643,Z1966,Z1966⟩,⟨Z2786,Z6372,Z2786,Z2786⟩⟩,⟨⟨Z505,(R (R Z4158 u39 39) u103 103),Z7083,Z505⟩,⟨Z1377,Z5123,Z7785,Z1377⟩,⟨(R Z2236 u108 108),Z5773,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,Z6562,Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),Z4446,Z7263,(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),Z5249,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z6000,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3229,Z6717,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z6826,(R u1 Z104 1)⟩,⟨Z1102,Z4919,(R (R Z7551 u108 108) u128 128),Z1102⟩,⟨Z1827,Z5526,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6202,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3874,Z6953,(R u8 Z354 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5021 u39 39) u103 103),(R Z7668 u108 108),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u8 Z2050 8),Z5675,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2837 u103 103),Z6420,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z537,Z4206,(R Z7106 u128 128),Z537⟩,⟨Z1403,(R (R Z5149 u39 39) u103 103),(R Z7825 u108 108),Z1403⟩,⟨(R Z2266 u60 60),Z5810,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2997,(R Z6598 u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4538,Z7318,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1569 29),Z5271,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6032,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3279,Z6739,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z6762,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4624 u39 39) u103 103),(R (R Z7382 u108 108) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6084,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3735,Z6857,Z182⟩,⟨Z1137,Z4961,Z7592,Z1137⟩,⟨Z1860,(R (R Z5564 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2734,Z6258,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z376 8),Z4078,(R Z6994 u108 108),(R u8 Z376 8)⟩,⟨(R Z1251 u72 72),Z5053,Z7739,(R Z1251 u72 72)⟩,⟨Z2157,(R (R Z5726 u39 39) u103 103),Z2157,Z2157⟩,⟨Z2858,Z6464,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z566 16),Z4334,(R Z7156 u108 108),(R u16 Z566 16)⟩,⟨(R u93 Z1484 93),Z5185,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3080 124),(R Z6648 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z6796,(R u1 Z39 1)⟩,⟨Z934,Z4676,Z7503,Z934⟩,⟨Z1759,Z5445,Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6130,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3811,Z6875,Z244⟩,⟨Z1170,Z4980,Z7620,Z1170⟩,⟨Z1941,Z5618,Z1941,Z1941⟩,⟨Z2774,Z6349,Z2774,Z2774⟩⟩,⟨⟨Z486,Z4116,Z7029,Z486⟩,⟨(R u92 Z1336 92),Z5097,(R Z7768 u128 128),(R u92 Z1336 92)⟩,⟨Z2193,Z5752,Z2193,Z2193⟩,⟨(R Z2888 u128 128),Z6536,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4390 u39 39) u103 103),(R Z7231 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5230,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5974,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3181,(R Z6688 u128 128),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,Z6813,(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),Z4906,Z7533,(R u20 Z1001 20)⟩,⟨(R Z1814 u103 103),Z5480,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6166 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3848,Z6901,Z298⟩,⟨Z1195,(R (R Z5004 u39 39) u103 103),Z7654,Z1195⟩,⟨Z1972,Z5649,Z1972,Z1972⟩,⟨(R Z2810 u39 39),Z6386,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z509,Z4164,(R Z7088 u108 108),Z509⟩,⟨(R Z1383 u28 28),Z5129,(R Z7796 u128 128),(R Z1383 u28 28)⟩,⟨(R Z2240 u108 108),Z5785,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2969 u60 60),Z6572,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z724,Z4470,Z7278,Z724⟩,⟨(R u93 Z1534 93),Z5253,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6008,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3258 u128 128),Z6722,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z6840,(R u65 Z118 65)⟩,⟨Z1114,Z4924,Z7555,Z1114⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R u20 Z2647 20),Z6210,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3878,Z6963,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1211 8),Z5025,(R (R Z7672 u108 108) u128 128),(R u8 Z1211 8)⟩,⟨Z2073,(R (R Z5683 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2841,Z6428,Z2841,Z2841⟩⟩,⟨⟨Z544,Z4220,Z7113,Z544⟩,⟨(R u92 Z1442 92),Z5158,Z7835,(R u92 Z1442 92)⟩,⟨(R u45 Z2299 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6606,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z783 16),Z4552,Z7334,(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6046,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z6767,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4634 u39 39) u103 103),Z7390,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨Z2522,Z6092,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z6863 u108 108),(R Z191 u84 84)⟩,⟨Z1143,Z4966,Z7599,Z1143⟩,⟨Z1867,Z5571,Z1867,Z1867⟩,⟨Z2750,(R Z6268 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z4088,Z7003,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5064,Z7743,(R u93 Z1281 93)⟩,⟨Z2170,(R (R Z5731 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2866,Z6472,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z572 16),Z4345,Z7176,(R u16 Z572 16)⟩,⟨(R u93 Z1488 93),Z5211,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z5856,Z2329,Z2329⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6660,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z6800,(R u1 Z43 1)⟩,⟨Z980,Z4692,Z7507,Z980⟩,⟨Z1763,(R (R Z5456 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6138,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3817,(R Z6882 u128 128),(R u8 Z263 8)⟩,⟨Z1175,Z4985,Z7625,Z1175⟩,⟨Z1950,(R (R Z5627 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2778,Z6354,Z2778,Z2778⟩⟩,⟨⟨Z492,Z4132,Z7039,Z492⟩,⟨(R u92 Z1345 92),(R (R Z5107 u39 39) u103 103),(R Z7775 u128 128),(R u92 Z1345 92)⟩,⟨Z2199,Z5760,Z2199,Z2199⟩,⟨(R Z2892 u128 128),(R Z6544 u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,Z7248,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5236,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z6696,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z6817 u128 128),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4910,Z7541,(R u29 Z1044 29)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6182,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3854,Z6918,Z340⟩,⟨Z1199,Z5011,Z7658,Z1199⟩,⟨Z1976,Z5658,Z1976,Z1976⟩,⟨Z2818,(R Z6400 u128 128),Z2818,Z2818⟩⟩,⟨⟨Z518,Z4172,Z7093,Z518⟩,⟨(R u92 Z1389 92),Z5139,Z7806,(R u92 Z1389 92)⟩,⟨Z2246,(R (R Z5794 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u124 Z2975 124),Z6580,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z767,Z4520,(R Z7286 u128 128),Z767⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z6016,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3263,Z6726,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z6844,(R u65 Z128 65)⟩,⟨Z1119,(R (R Z4929 u39 39) u103 103),(R Z7560 u128 128),Z1119⟩,⟨Z1835,Z5544,Z1835,Z1835⟩,⟨(R u124 Z2662 124),Z6218,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3882,(R Z6970 u128 128),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1215 8),(R (R Z5032 u39 39) u103 103),(R Z7677 u128 128),(R u8 Z1215 8)⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2845,Z6436,Z2845,Z2845⟩⟩,⟨⟨Z550,Z4226,Z7128,Z550⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5164,Z7846,(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2312 45),(R (R Z5824 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3025,Z6616,Z3025,Z3025⟩⟩,⟨⟨(R u16 Z787 16),Z4564,Z7340,(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),Z5284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6056,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,Z6748,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,Z6755,(R u1 Z6 1)⟩,⟨(R u16 Z793 16),(R (R Z4590 u39 39) u103 103),(R Z7361 u128 128),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),(R (R Z5290 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 (R u8 Z153 8) 20),Z3716,(R Z6849 u108 108),(R u20 (R u8 Z153 8) 20)⟩,⟨Z1127,Z4936,Z7572,Z1127⟩,⟨Z1847,(R (R Z5551 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2681,Z6238,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3888,Z6976,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1221 8),Z5038,(R Z7686 u128 128),(R u8 Z1221 8)⟩,⟨(R u109 Z2122 109),Z5712,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,(R Z6446 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z559,Z4246,(R Z7138 u108 108),Z559⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z5171 u39 39) u103 103),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2317 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),(R Z6630 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z6773,(R u65 Z30 65)⟩,⟨Z926,Z4649,Z7492,Z926⟩,⟨Z1736,(R (R Z5423 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6102,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R (R Z6868 u108 108) u128 128),(R u1 Z206 1)⟩,⟨Z1148,Z4972,(R Z7612 u108 108),Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5600 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6278,Z2762,Z2762⟩⟩,⟨⟨Z471,Z4096,Z7012,Z471⟩,⟨Z1307,Z5071,(R Z7752 u108 108),Z1307⟩,⟨(R Z2183 u108 108),Z5738,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2873,Z6482,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z583 16),Z4356,Z7203,(R u16 Z583 16)⟩,⟨(R u93 Z1493 93),Z5221,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5954,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6670 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z6805 u128 128),(R u65 Z64 65)⟩,⟨Z988,Z4706,Z7522,Z988⟩,⟨(R Z1791 u39 39),(R (R Z5465 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,Z6150,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3826,Z6891,Z291⟩,⟨Z1181,Z4993,(R Z7645 u108 108),Z1181⟩,⟨Z1961,Z5634,Z1961,Z1961⟩,⟨Z2783,Z6369,Z2783,Z2783⟩⟩,⟨⟨Z502,Z4148,Z7064,Z502⟩,⟨Z1358,Z5118,(R (R Z7781 u108 108) u128 128),Z1358⟩,⟨Z2230,Z5768,Z2230,Z2230⟩,⟨(R u113 Z2934 113),Z6554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z684 16),Z4426,Z7257,(R u16 Z684 16)⟩,⟨(R u93 Z1527 93),Z5246,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5994,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6713,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z6823,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4915,(R Z7546 u108 108),(R u93 Z1083 93)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6196,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,Z6947,(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1204 8),Z5017,Z7664,(R u8 Z1204 8)⟩,⟨(R u8 Z2046 8),Z5671,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2834 u103 103),Z6414,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z533,Z4194,Z7101,Z533⟩,⟨(R u92 Z1396 92),Z5146,(R Z7821 u108 108),(R u92 Z1396 92)⟩,⟨Z2260,Z5802,Z2260,Z2260⟩,⟨(R u124 Z2986 124),Z6592,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4532,(R Z7313 u108 108),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z5266,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2456,(R Z6026 u128 128),Z2456,Z2456⟩,⟨Z3273,Z6735,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z6759,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4608,(R Z7376 u128 128),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5294,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u20 (R u8 Z160 8) 20),Z3729,Z6854,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1133,(R (R Z4958 u39 39) u103 103),(R Z7577 u128 128),Z1133⟩,⟨Z1854,(R (R Z5560 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z6248,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4066,Z6980,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1242,Z5049,Z7735,Z1242⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨Z2855,Z6458,Z2855,Z2855⟩⟩,⟨⟨Z563,Z4318,Z7146,Z563⟩,⟨(R u29 Z1474 29),Z5176,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5841,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),(R Z6638 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z6778 u128 128),Z35⟩,⟨(R Z931 u84 84),Z4666,Z7498,(R Z931 u84 84)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6120,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,Z6872,(R u65 Z227 65)⟩,⟨Z1158,Z4977,(R Z7616 u108 108),Z1158⟩,⟨Z1936,(R (R Z5609 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2770,Z6286,Z2770,Z2770⟩⟩,⟨⟨Z481,Z4106,(R (R Z7021 u108 108) u128 128),Z481⟩,⟨(R Z1330 u28 28),Z5093,Z7757,(R Z1330 u28 28)⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨Z2882,(R Z6490 u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u92 Z605 92),Z4370,(R Z7214 u128 128),(R u92 Z605 92)⟩,⟨(R u93 Z1497 93),Z5226,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3169,Z6680,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z6810,(R u65 Z68 65)⟩,⟨(R u20 Z995 20),Z4730,Z7528,(R u20 Z995 20)⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6158,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3842,Z6895,(R Z295 u72 72)⟩,⟨Z1190,Z5000,(R Z7651 u128 128),Z1190⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨Z2787,(R Z6374 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z506,(R (R Z4159 u39 39) u103 103),Z7085,Z506⟩,⟨Z1380,Z5125,(R Z7786 u128 128),Z1380⟩,⟨(R Z2237 u108 108),Z5774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2952,Z6564,Z2952,Z2952⟩⟩,⟨⟨(R Z720 u80 80),Z4450,Z7267,(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6002 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3234,Z6718,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z6827,(R u65 Z115 65)⟩,⟨Z1107,Z4920,Z7552,Z1107⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6204,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3875,Z6954,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u20 Z1208 20),Z5022,(R Z7669 u108 108),(R u20 Z1208 20)⟩,⟨Z2067,(R (R Z5680 u39 39) u103 103),Z2067,Z2067⟩,⟨(R Z2838 u103 103),(R Z6422 u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z539,Z4210,Z7110,Z539⟩,⟨Z1406,Z5150,(R (R Z7826 u108 108) u128 128),Z1406⟩,⟨(R Z2267 u60 60),Z5812,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2999,(R Z6600 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z780 16),Z4546,(R Z7319 u128 128),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),Z5272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6034,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3280,Z6740,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R Z6763 u128 128),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4630 u39 39) u103 103),Z7383,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6086,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3739,Z6858,(R (R Z188 u72 72) u84 84)⟩,⟨Z1138,Z4962,Z7594,Z1138⟩,⟨Z1863,(R (R Z5565 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2742,Z6260,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z408 1),Z4082,Z6995,(R u1 Z408 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5056,(R Z7740 u128 128),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2158,(R (R Z5727 u39 39) u103 103),Z2158,Z2158⟩,⟨Z2859,(R Z6466 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z567,Z4336,Z7158,Z567⟩,⟨(R u93 Z1485 93),Z5186,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z6652 u108 108) u128 128),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,Z6797,(R u1 Z40 1)⟩,⟨Z936,Z4680,Z7504,Z936⟩,⟨Z1760,Z5449,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6132,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3813,Z6876,Z247⟩,⟨Z1171,Z4981,Z7621,Z1171⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨Z2775,Z6350,Z2775,Z2775⟩⟩,⟨⟨Z488,Z4118,(R Z7030 u128 128),Z488⟩,⟨Z1341,Z5098,(R Z7769 u108 108),Z1341⟩,⟨Z2196,(R (R Z5753 u39 39) u103 103),Z2196,Z2196⟩,⟨Z2889,Z6538,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4392 u39 39) u103 103),Z7232,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5231,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z5976,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3182,Z6690,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z6814,Z87⟩,⟨(R u20 Z1002 20),Z4907,Z7537,(R u20 Z1002 20)⟩,⟨Z1815,(R (R Z5483 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6170,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3849,Z6905,(R Z299 u72 72)⟩,⟨Z1196,Z5007,Z7655,Z1196⟩,⟨Z1973,Z5652,Z1973,Z1973⟩,⟨(R Z2813 u39 39),Z6390,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z510,Z4165,Z7089,Z510⟩,⟨(R Z1384 u28 28),(R (R Z5130 u39 39) u103 103),(R Z7797 u108 108),(R Z1384 u28 28)⟩,⟨Z2241,(R (R Z5789 u39 39) u103 103),Z2241,Z2241⟩,⟨(R Z2970 u60 60),(R Z6574 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4494,Z7281,(R u16 Z729 16)⟩,⟨(R u93 Z1535 93),Z5254,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6010,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3259 u128 128),Z6723,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R Z6841 u108 108),(R u65 Z125 65)⟩,⟨Z1116,Z4925,(R Z7556 u128 128),Z1116⟩,⟨Z1832,Z5540,Z1832,Z1832⟩,⟨(R Z2649 u60 60),Z6212,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3879,(R Z6964 u108 108),(R u8 Z359 8)⟩,⟨(R u20 Z1212 20),(R (R Z5029 u39 39) u103 103),Z7673,(R u20 Z1212 20)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5685 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2842,Z6430,Z2842,Z2842⟩⟩,⟨⟨Z545,(R (R Z4222 u39 39) u103 103),Z7114,Z545⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5160,(R Z7841 u128 128),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2301 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3020 u60 60),Z6608,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4556,(R Z7336 u108 108),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z5279,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,Z6744,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6769,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4636 u39 39) u103 103),(R Z7391 u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5308,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6094,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3762,(R Z6864 u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1144,Z4967,Z7603,Z1144⟩,⟨(R Z1868 u108 108),Z5577,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2754,Z6270,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4090 u39 39) u103 103),Z7007,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R (R Z5065 u39 39) u103 103),(R Z7747 u128 128),(R u93 Z1286 93)⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨Z2867,Z6474,Z2867,Z2867⟩⟩,⟨⟨Z574,Z4346,(R Z7181 u108 108),Z574⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z5864,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z6662,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z6801,(R u1 Z44 1)⟩,⟨(R Z983 u84 84),Z4694,Z7508,(R Z983 u84 84)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6140,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3818,(R Z6883 u128 128),Z267⟩,⟨Z1177,Z4986,(R Z7629 u128 128),Z1177⟩,⟨Z1951,(R (R Z5628 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2779,Z6356,Z2779,Z2779⟩⟩,⟨⟨Z496,Z4134,Z7054,Z496⟩,⟨(R u92 Z1347 92),Z5110,(R Z7776 u108 108),(R u92 Z1347 92)⟩,⟨Z2209,(R (R Z5762 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4406,Z7249,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z5982,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3206 u128 128),(R Z6700 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z6819,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4911,Z7542,(R u93 Z1070 93)⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6184,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3855,Z6920,Z343⟩,⟨Z1200,(R (R Z5013 u39 39) u103 103),(R Z7659 u128 128),Z1200⟩,⟨Z2030,Z5661,Z2030,Z2030⟩,⟨Z2820,Z6402,Z2820,Z2820⟩⟩,⟨⟨Z519,Z4174,(R Z7094 u128 128),Z519⟩,⟨(R u92 Z1391 92),(R (R Z5140 u39 39) u103 103),(R Z7807 u128 128),(R u92 Z1391 92)⟩,⟨Z2247,(R (R Z5795 u39 39) u103 103),Z2247,Z2247⟩,⟨(R u124 Z2976 124),Z6582,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z768,(R (R Z4522 u39 39) u103 103),Z7307,Z768⟩,⟨(R u29 Z1554 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2452,Z6018,Z2452,Z2452⟩,⟨Z3266,Z6727,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z6845,(R u65 Z129 65)⟩,⟨Z1121,Z4930,(R Z7565 u128 128),Z1121⟩,⟨Z1836,Z5546,Z1836,Z1836⟩,⟨(R u124 Z2665 124),Z6222,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z363 8),Z3883,Z6972,(R u8 Z363 8)⟩,⟨(R u8 Z1217 8),(R (R Z5034 u39 39) u103 103),Z7678,(R u8 Z1217 8)⟩,⟨(R u109 Z2110 109),Z5698,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z6438,Z2846,Z2846⟩⟩,⟨⟨Z551,Z4229,Z7129,Z551⟩,⟨(R u92 Z1451 92),(R (R Z5166 u39 39) u103 103),(R Z7848 u128 128),(R u92 Z1451 92)⟩,⟨(R u109 Z2313 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6618,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4566,Z7341,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1594 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,Z6750,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z6756,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z794 8) 16),(R (R Z4592 u39 39) u103 103),Z7364,(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1628 u28 28),(R (R Z5291 u39 39) u103 103),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2511 113),Z6072,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u20 Z157 20),Z3718,Z6850,(R u20 Z157 20)⟩,⟨Z1128,Z4954,Z7573,Z1128⟩,⟨Z1848,Z5554,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4050,Z6977,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1229,Z5041,(R Z7687 u128 128),Z1229⟩,⟨Z2133,(R (R Z5717 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2851,(R Z6448 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z560,Z4250,Z7139,Z560⟩,⟨(R u29 Z1468 29),Z5172,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),(R Z6632 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6774,(R u65 Z31 65)⟩,⟨Z927,Z4652,Z7493,Z927⟩,⟨Z1737,Z5426,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6106,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,Z6869,(R u1 Z207 1)⟩,⟨Z1152,Z4973,(R Z7613 u108 108),Z1152⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6280,Z2764,Z2764⟩⟩,⟨⟨Z472,Z4100,(R Z7016 u108 108),Z472⟩,⟨Z1327,Z5090,(R (R Z7753 u108 108) u128 128),Z1327⟩,⟨(R Z2184 u108 108),Z5741,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2876,Z6484,Z2876,Z2876⟩⟩,⟨⟨Z593,Z4364,Z7207,Z593⟩,⟨(R u93 Z1494 93),Z5223,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z5956,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6672 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z6806,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),Z4714,Z7523,(R u20 Z990 20)⟩,⟨Z1799,Z5466,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6152,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3827,Z6892,Z292⟩,⟨Z1182,(R (R Z4994 u39 39) u103 103),Z7646,Z1182⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨Z2784,Z6370,Z2784,Z2784⟩⟩,⟨⟨Z503,Z4150,Z7066,Z503⟩,⟨Z1360,(R (R Z5119 u39 39) u103 103),Z7782,Z1360⟩,⟨Z2232,Z5770,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z6556,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z696,(R (R Z4440 u39 39) u103 103),(R Z7258 u108 108),Z696⟩,⟨(R u93 Z1528 93),Z5247,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z5996,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,Z6714,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z6824,(R u1 Z102 1)⟩,⟨Z1091,Z4916,(R Z7547 u108 108),Z1091⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6198,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3868,Z6951,(R (R Z351 u72 72) u103 103)⟩,⟨Z1205,Z5019,(R Z7666 u128 128),Z1205⟩,⟨(R u8 Z2048 8),(R (R Z5672 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2835,Z6416,Z2835,Z2835⟩⟩,⟨⟨Z534,Z4198,Z7102,Z534⟩,⟨Z1400,Z5147,(R (R Z7822 u108 108) u128 128),Z1400⟩,⟨(R Z2263 u60 60),Z5807,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z2987 124),Z6594,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z776,Z4534,Z7314,Z776⟩,⟨(R u29 Z1566 29),Z5267,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6028 u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3274,Z6736,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z6760,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4616,(R Z7377 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5296,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3730,(R Z6855 u128 128),(R u20 Z161 20)⟩,⟨Z1134,Z4959,Z7588,Z1134⟩,⟨Z1856,(R (R Z5561 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z6254,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4070,(R Z6981 u128 128),(R u8 Z372 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5050,Z7736,(R (R Z1248 u72 72) u84 84)⟩,⟨Z2152,Z5724,Z2152,Z2152⟩,⟨Z2856,Z6460,Z2856,Z2856⟩⟩,⟨⟨Z564,Z4322,(R Z7152 u108 108),Z564⟩,⟨(R u29 Z1477 29),Z5178,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z5842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R Z6640 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6793,(R u1 Z36 1)⟩,⟨(R Z932 u84 84),Z4668,(R Z7500 u128 128),(R Z932 u84 84)⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6122,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z6873 u128 128),(R u65 Z232 65)⟩,⟨Z1167,Z4978,(R (R Z7617 u108 108) u128 128),Z1167⟩,⟨Z1937,Z5610,Z1937,Z1937⟩,⟨Z2771,(R Z6290 u128 128),Z2771,Z2771⟩⟩,⟨⟨Z483,Z4108,Z7022,Z483⟩,⟨(R Z1333 u28 28),(R (R Z5094 u39 39) u103 103),(R Z7758 u128 128),(R Z1333 u28 28)⟩,⟨(R Z2188 u108 108),Z5748,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2885,(R Z6492 u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4374,Z7215,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z5964,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,Z6682,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z6811 u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z996 20),Z4732,Z7531,(R u20 Z996 20)⟩,⟨(R Z1812 u103 103),Z5477,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6160,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3843,Z6896,(R Z296 u72 72)⟩,⟨Z1191,Z5001,Z7652,Z1191⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨Z2796,Z6378,Z2796,Z2796⟩⟩,⟨⟨Z507,(R (R Z4160 u39 39) u103 103),Z7086,Z507⟩,⟨(R Z1381 u28 28),Z5126,Z7789,(R Z1381 u28 28)⟩,⟨(R Z2238 u108 108),Z5782,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,(R Z6566 u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z721 u80 80),Z4462,(R Z7272 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5251,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z6004 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3235,Z6719,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z6828 u128 128),(R u65 Z116 65)⟩,⟨Z1108,Z4922,Z7553,Z1108⟩,⟨Z1829,(R (R Z5534 u39 39) u103 103),Z1829,Z1829⟩,⟨Z2626,(R Z6206 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z356 8),Z3876,(R Z6958 u128 128),(R u8 Z356 8)⟩,⟨(R u8 Z1209 8),Z5023,(R Z7670 u108 108),(R u8 Z1209 8)⟩,⟨Z2068,(R (R Z5681 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2839 u103 103),(R Z6424 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z542,Z4212,(R Z7111 u108 108),Z542⟩,⟨Z1412,Z5151,(R (R Z7832 u108 108) u128 128),Z1412⟩,⟨(R Z2268 u60 60),Z5816,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3012,(R Z6602 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u16 Z781 16),Z4548,Z7326,(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),Z5275,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6035,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3284,(R Z6741 u108 108),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z6765,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4631 u39 39) u103 103),Z7386,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6088,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3756,Z6861,(R Z189 u72 72)⟩,⟨Z1140,Z4964,Z7597,Z1140⟩,⟨(R Z1865 u108 108),Z5566,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2748,Z6264,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R Z7000 u128 128),(R u65 Z434 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5058,(R Z7741 u108 108),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2159,(R (R Z5728 u39 39) u103 103),Z2159,Z2159⟩,⟨Z2860,(R Z6468 u108 108),Z2860,Z2860⟩⟩,⟨⟨Z569,(R (R Z4338 u39 39) u103 103),Z7165,Z569⟩,⟨(R u93 Z1486 93),Z5188,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5853,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6654,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z6798,(R u1 Z41 1)⟩,⟨(R u20 Z941 20),Z4688,(R Z7505 u108 108),(R u20 Z941 20)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6134,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3814,(R Z6877 u128 128),(R u8 Z261 8)⟩,⟨Z1172,Z4982,(R Z7622 u128 128),Z1172⟩,⟨Z1947,Z5621,Z1947,Z1947⟩,⟨Z2776,Z6351,Z2776,Z2776⟩⟩,⟨⟨Z489,Z4122,Z7032,Z489⟩,⟨Z1343,Z5101,Z7770,Z1343⟩,⟨Z2197,Z5754,Z2197,Z2197⟩,⟨(R Z2890 u128 128),Z6540,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4394,Z7234,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5233,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z5977,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z6692,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6815,Z88⟩,⟨(R u20 Z1005 20),Z4908,(R Z7539 u108 108),(R u20 Z1005 20)⟩,⟨(R Z1817 u103 103),(R (R Z5487 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6172,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3850,(R Z6910 u108 108),Z300⟩,⟨Z1197,Z5008,Z7656,Z1197⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨Z2815,Z6394,Z2815,Z2815⟩⟩,⟨⟨Z511,Z4168,Z7091,Z511⟩,⟨(R Z1385 u28 28),Z5133,(R Z7798 u108 108),(R Z1385 u28 28)⟩,⟨Z2243,(R (R Z5791 u39 39) u103 103),Z2243,Z2243⟩,⟨(R Z2972 u60 60),(R Z6576 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z741,Z4510,(R Z7282 u128 128),Z741⟩,⟨(R u93 Z1536 93),Z5256,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3260 u128 128),(R Z6724 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6842,(R u65 Z126 65)⟩,⟨Z1117,Z4926,Z7558,Z1117⟩,⟨Z1833,Z5541,Z1833,Z1833⟩,⟨(R u124 Z2659 124),Z6214,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3880,Z6965,(R u8 Z360 8)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R (R Z5030 u39 39) u103 103),Z7675,(R u20 (R u8 Z1213 8) 20)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5693,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,Z6432,Z2843,Z2843⟩⟩,⟨⟨Z547,(R (R Z4223 u39 39) u103 103),Z7115,Z547⟩,⟨(R u92 Z1445 92),Z5161,(R Z7842 u128 128),(R u92 Z1445 92)⟩,⟨(R u45 Z2303 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3021 u60 60),Z6610,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4560 u39 39) u103 103),Z7337,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1591 93),Z5280,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6052,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z6770,(R u65 Z27 65)⟩,⟨Z883,(R (R Z4642 u39 39) u103 103),(R Z7396 u128 128),Z883⟩,⟨Z1733,Z5309,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3763,(R Z6865 u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1145,Z4968,(R Z7605 u108 108),Z1145⟩,⟨(R Z1869 u108 108),Z5579,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2755,Z6272,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4091 u39 39) u103 103),(R Z7009 u108 108),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),Z5066,(R Z7748 u108 108),(R u93 Z1287 93)⟩,⟨Z2179,Z5734,Z2179,Z2179⟩,⟨Z2869,Z6476,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z576 16),Z4350,Z7182,(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6802,(R u1 Z45 1)⟩,⟨(R Z984 u84 84),Z4696,Z7509,(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),Z5460,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6142 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3821,Z6887,Z281⟩,⟨Z1178,Z4987,(R Z7631 u128 128),Z1178⟩,⟨Z1953,(R (R Z5630 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2780,Z6362,Z2780,Z2780⟩⟩,⟨⟨Z497,Z4138,Z7056,Z497⟩,⟨(R u92 Z1348 92),Z5113,(R Z7777 u108 108),(R u92 Z1348 92)⟩,⟨Z2211,(R (R Z5763 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4414,(R Z7250 u108 108),Z671⟩,⟨(R u29 Z1508 29),Z5242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z5984,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3207 u128 128),(R Z6706 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z6820,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4912,Z7543,(R u93 Z1076 93)⟩,⟨Z1821,Z5502,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6186,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3856,Z6928,(R Z347 u72 72)⟩,⟨Z1201,Z5014,(R Z7660 u108 108),Z1201⟩,⟨(R u8 Z2043 8),Z5662,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2822,Z6404,Z2822,Z2822⟩⟩,⟨⟨Z522,Z4182,Z7095,Z522⟩,⟨(R u92 Z1392 92),Z5141,Z7810,(R u92 Z1392 92)⟩,⟨Z2251,Z5797,Z2251,Z2251⟩,⟨(R u124 Z2983 124),Z6584,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4523 u39 39) u103 103),Z7308,(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z5261,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2453 16),Z6020,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3267,Z6729,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,Z6846,(R u65 Z130 65)⟩,⟨Z1122,Z4932,Z7568,Z1122⟩,⟨Z1837,Z5547,Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z6224,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3884,Z6973,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5035 u39 39) u103 103),Z7680,(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u109 Z2115 109),Z5700,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,Z6440,Z2847,Z2847⟩⟩,⟨⟨Z555,Z4234,(R Z7130 u108 108),Z555⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5167 u39 39) u103 103),(R Z7852 u128 128),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2314 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6620,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4568,(R Z7342 u128 128),(R u16 Z790 16)⟩,⟨(R u93 Z1595 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,Z6751,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37018 ok37018)
