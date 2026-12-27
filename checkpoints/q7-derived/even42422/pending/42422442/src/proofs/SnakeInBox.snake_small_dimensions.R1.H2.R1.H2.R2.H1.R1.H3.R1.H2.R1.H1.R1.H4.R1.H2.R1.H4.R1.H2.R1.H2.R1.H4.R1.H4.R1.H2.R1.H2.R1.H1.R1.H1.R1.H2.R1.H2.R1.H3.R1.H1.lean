import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 8265042157312772997160) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 1130504671606538262) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 11544059948) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 954858784151830574) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834291348) (lf 1130533261190987832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 1153029265336860720) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 6641584557038233780252) (lf 14295474325) (lf 14295474325)) (node (lf 93696104703966975552176150) (lf 13422362688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 9002650693891923230728) (lf 1728667) (lf 1728667)) (node (lf 70927023841377) (lf 135254426697816) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999886538786652302) (lf 1008893184392560670) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 1080987064327864416) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 738668407435853838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 11275321384) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772246155) (lf 1130511269615927332) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 108862657576996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093893) (lf 117658683621440) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 954858786970566702) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415255) (lf 1153059506470518852) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1153049056546455600) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429642899) (lf 95667980976156) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 116556688949312) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 891787497708060680) (lf 15101304989) (lf 15101304989)) (lf 3187075)) (node (node (lf 319523) (lf 963857190132301854) (lf 319523) (lf 319523)) (node (lf 614467) (lf 10402988040) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 108861181181966) (lf 15906676933) (lf 15906676933)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 107212853215260) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 1080958476085624876) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1130504672680280102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 1071947978161651750) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95667109314694) (lf 8456355907) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565960) (lf 16846225512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1112522164304265398) (lf 134152767569976) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860617) (lf 8265105201110486532124) (lf 14563860617) (lf 14563860617)) (node (lf 1548467) (lf 9298122893429356281928) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 129751499767816) (lf 8523603999) (lf 8523603999)) (lf 3326229)) (node (node (lf 99517145063557) (lf 7895981175048344272936) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 1130522263121756172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 9932505108) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 1080950779504255006) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 8855446056262632734764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 138001863180336) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 140748629475366) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 100064014368822) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1130534363923857512) (lf 778333) (lf 778333)) (node (lf 141304224653501) (lf 9076843027138708570180) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 15033172046) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 972854491231944716) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 100617059377319) (lf 819747495453573160) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1107970730014720014) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 972859988790083606) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 112161460944936) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 972862741730230294) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 891802890870849572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 900815593925050414) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 11677466670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 1107994367903711280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136348821) (lf 756690504540028956) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 13690830912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 738665108900970504) (lf 1810525) (lf 1810525)) (node (lf 70927023611969) (lf 140753058660456) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253981) (lf 109961766567966) (lf 253981) (lf 253981)) (node (lf 8523341855) (lf 138554572243056) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 8264925065921484406828) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625468997) (lf 11007123492) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 129753378816036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891447050372) (lf 1335360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477609) (lf 8855446057362144362542) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 1130522267014070342) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 1153055653616320560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12282159239) (lf 900805692213428252) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331240) (lf 117656200593472) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353229) (lf 1071931485487235080) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 1368227) (lf 131951999451166) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1130533257969762312) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 118756785979406) (lf 15369543845) (lf 15369543845)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 900814488709169196) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423038629232654) (lf 11141341222) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438291535) (lf 8560118003799113007142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739465) (lf 14228676692) (lf 1006739465) (lf 1006739465)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977352) (lf 16846274670) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1024123) (lf 9445831945212029468728) (lf 1024123) (lf 1024123))) (node (node (lf 14564139157) (lf 1008892086894460956) (lf 14564139157) (lf 14564139157)) (node (lf 1564851) (lf 13422805064) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 140746616209416) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 7379481348182792060968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 698140415144149006) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 9002902902068126203924) (lf 16577847527) (lf 16577847527)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 774711497837576227) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 11543756844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 138003205521456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 891813885987192880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 963870381587415094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 1130534364192292972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 130855172161606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6241361941) (lf 8264925058224903012382) (lf 6241361941) (lf 6241361941)) (node (lf 8389107757) (lf 8855446078252865290324) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 9076680866765797359628) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 1130494775867523092) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 101165136543766) (lf 132506789388489) (lf 132506789388489)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9298113868637915480104) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 1130534358420930582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 1107975676205858852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 1008905283517022260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 7896107279136445759534) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 972885282054144068) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 15838576688) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836371463) (lf 92369446043676) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 117653516173376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 747672308155727880) (lf 6510321693) (lf 6510321693)) (node (lf 141304224686305) (lf 140753327095916) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 794655) (lf 963857187447881758) (lf 794655) (lf 794655)) (node (lf 4362575921) (lf 1130481580922486792) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 1098956382188994574) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 7822230229749414133804) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124496039062568972) (lf 1044925283906158628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127393965) (lf 140748495257636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154370575) (lf 109962102161480) (lf 3154370575) (lf 3154370575)) (node (lf 91882494649641645491191848) (lf 11677974574) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571222) (lf 1071965573368102982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386258998) (lf 8560172056890246201400) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100615985488007) (lf 1008892084880932892) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 123153758814272) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 7231952413996934955016) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 29140078338053) (lf 6420241649148895789096) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 1130493675819008012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 135249460641806) (lf 7047274567) (lf 7047274567)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 774706001822973982) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309199059) (lf 1130531060959739942) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 7969885243834116915238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288457225) (lf 1080987066810892384) (lf 3288457225) (lf 3288457225)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509769) (lf 17181925504) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 118760409858116) (lf 2056427) (lf 2056427))) (node (node (lf 118759605059732) (lf 6715371534432717832222) (lf 118759605059732) (lf 118759605059732)) (node (lf 1466539) (lf 8855446073854818779212) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 666609713886167052) (lf 141302345474265) (lf 141302345474265)) (lf 3522847)) (node (node (lf 8412526040113556504708) (lf 95668786282536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 828747553117241358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 6789140491931134230550) (lf 16577781927) (lf 16577781927)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 954870334661230632) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 7379517380278345973806) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771093) (lf 135247849455643) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1098979471933243440) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645083369476) (lf 1597566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 117659958689846) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 1108019656671526939) (lf 2056413) (lf 2056413)) (node (lf 69826975227967) (lf 8560262136579375169606) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 990878240020267148) (lf 7896017198347805163550) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 14228111444) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 3506477)) (node (node (lf 8486285992611741450374) (lf 92364211748904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1130512368053829652) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 7969885235038023893014) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 123156577386536) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 1130494776941264932) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 9002839860469435924516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049483) (lf 13087703092) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477615) (lf 11677581358) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 17180917808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 8264916049926136627228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 138546787237952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 8560036922513145774088) (lf 8389369885) (lf 8389369885)) (node (lf 141304157569248) (lf 140753998184566) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6510092317) (lf 86869874950174) (lf 6510092317) (lf 6510092317)) (node (lf 8657575985) (lf 137997836484616) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 107761669537806) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 100067101294636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 1130538757407031332) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 828753594659766310) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911371) (lf 123156241842254) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 12080119860) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1130538759688732742) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 118759604551736) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659209) (lf 109961632350236) (lf 10134659209) (lf 10134659209)) (node (lf 516147) (lf 1032256) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (lf 3293449)) (node (node (lf 88255274414891845003001860) (lf 7379472340983537303592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 1130511268005314572) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 9445831922122285285390) (lf 7449927719) (lf 7449927719)) (lf 3408207))) (node (node (node (lf 4764852231) (lf 89620801388574) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 8855392013067104190508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8929188018558074372242) (lf 1107976778201088038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436268718) (lf 129753513033766) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 401421) (lf 15033983072) (lf 401421) (lf 401421)) (node (lf 103916265447573) (lf 100060793143350) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272277) (lf 1130534362850115672) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658419772) (lf 134153572876356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 253979) (lf 92369580261406) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 1008923970718318670) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 747674507178983436) (lf 140752589668572) (lf 140752589668572)) (lf 3227941)) (node (node (lf 88859811120685952419553314) (lf 7379508369780556333096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 963880284776317062) (lf 1130531059349127182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040712) (lf 91269531746326) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391835))) (node (node (node (lf 13490004103) (lf 1135014319756378152) (lf 13490004103) (lf 13490004103)) (node (lf 91277957880799342247591950) (lf 100067235512366) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117540287063797563540) (lf 1130512370469748792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663525096) (lf 13153894448) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14295408787) (lf 7822131141761518780444) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 6051171642093026263048) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 127557845188696) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9445831921022773657612) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 26940786663461) (lf 92367432974376) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 1130537656821645332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 9076897045045469675542) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 1130511268676403222) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 810743601377476654) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 963865983540789294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 13288128560) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 6715371533333206204444) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 954875276826345536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 6124994647185017716744) (lf 2056395) (lf 2056395)) (node (lf 70927023841345) (lf 140751984918616) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459926) (lf 10603724830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 6789140487533087719438) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 783720897457799212) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053954476615417994) (lf 891802896575283236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 8560181053094384680996) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 123156241842240) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 8855401021365870575662) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 1108016358136594480) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 819740898383806492) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 1008923970718318656) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804045) (lf 9127198728) (lf 14832804045) (lf 14832804045)) (lf 3260675)) (node (node (lf 352291) (lf 8855446048566051340318) (lf 352291) (lf 352291)) (node (lf 680003) (lf 16845438984) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 7969885230639977381902) (lf 15906676901) (lf 15906676901)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 85767142006812) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 11543248940) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 1130511269750145062) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574767) (lf 1107976775717486630) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95668115988618) (lf 1080980466318344259) (lf 95668115988618) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 1008905279020580916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438565960) (lf 15838961772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805122822326) (lf 135252279214136) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14564139159) (lf 117658213859356) (lf 14564139159) (lf 14564139159)) (node (lf 1548459) (lf 963880279876485192) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 130851011411976) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 99517413499013) (lf 8264916056523206393896) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1130533258238197772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1071938082557001748) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 123156845821996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 138001997414448) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 9445777892120896274470) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 1135039055815114819) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7896107283534492270646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1130537662458789992) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 118760544075846) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 774706005782396958) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 16107044942) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 1071933684510490636) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 96218610196615) (lf 7379517376979811090472) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 1130538755930636302) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 1071939182068629526) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 9298077839840896450600) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 1130531059885998102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 11006246948) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 954870335063883822) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1135002771931004974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 1130512371275055172) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 1153030364848504880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7822230220957683957892) (lf 7822176177757792567324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 1135019264605519936) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 6789140484234552836104) (lf 6510321749) (lf 6510321749)) (node (lf 70926889525313) (lf 130857722298476) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4362330141) (lf 7896125284738862252062) (lf 4362330141) (lf 4362330141)) (node (lf 12819292335) (lf 16107159664) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 9529851918) (lf 7047258149) (lf 7047258149)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 8855220876281263800364) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 11006861348) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 130852890460196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707914) (lf 548928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62126769446953) (lf 123156980039726) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 1044943975603830854) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1153056753127964720) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14429642887) (lf 918820090991345692) (lf 14429642887) (lf 14429642887)) (node (lf 1405158271937314856) (lf 1080987063388209216) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 14832738461) (lf 1098953083654111240) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 1400995) (lf 138549069316126) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 129751902421006) (lf 1892455) (lf 1892455)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 7822320301741961707564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339945998) (lf 16845684774) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438094895) (lf 7305793449980110340134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 122893) (lf 1135023667417153620) (lf 122893) (lf 122893)) (node (lf 64325255864357) (lf 8855446060660679245876) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346960968) (lf 16846323828) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1040507) (lf 108864805060676) (lf 1040507) (lf 1040507))) (node (node (lf 14564139145) (lf 1080949680932519964) (lf 14564139145) (lf 14564139145)) (node (lf 1564843) (lf 7896161338824648720460) (lf 1564843) (lf 1564843)) (node (lf 8657838169) (lf 9445831918823750402056) (lf 8657838169) (lf 8657838169)) (lf 3440927)) (node (node (lf 8412526040113757855906) (lf 783718699374067752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768226848834) (lf 747682759824424974) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 118757188632596) (lf 16040911047) (lf 16040911047)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 900812289282998307) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1135001672554086444) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 127553751547952) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084186161) (lf 12348489776) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1008906378532208694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130537662727225452) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 134153707094086) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 123159530176596) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885)) (lf 3375405)) (node (node (lf 100617059360903) (lf 9297978760649094119464) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 137998641790996) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388457) (lf 7305793441184017317910) (lf 132506789388457) (lf 132506789388457)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3162487) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 8855401018067335692328) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044953874296258696) (lf 1130537656955863062) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630956) (lf 1153011673150652452) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 1080962874132160564) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 954858784151945262) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 972885279906660420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101521842143284) (lf 15972810800) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 47832447049751) (lf 756690507761254428) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 123151745400896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 6789149491433807593480) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 135255903092846) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6510092319) (lf 1008893184392675358) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 1130485978969063432) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 1107963581577953294) (lf 7852564517) (lf 7852564517)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 8264952087519248678956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285601153036) (lf 1130533259848810532) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 8560262117887677497380) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301854223) (lf 963880282359513160) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 7379517383576880857140) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1130534361642156102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 108863999754296) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 10469507100) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857256) (lf 16107044928) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510338127) (lf 7305739390291907379208) (lf 6510338127) (lf 6510338127)) (lf 3383707)) (node (node (lf 55528894341157) (lf 6641602578033813061672) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1130494775330652172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 140747018862606) (lf 7047274535) (lf 7047274535)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 783715955963707422) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 918828890439909420) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 1130533259983028262) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268774) (lf 8560181054193896308774) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 401423) (lf 1080987068958376032) (lf 401423) (lf 401423)) (node (lf 93091568025198314593222676) (lf 12080627764) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272279) (lf 1044953871208480856) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 127556503011396) (lf 2072701) (lf 2072701))) (node (node (lf 118759605059720) (lf 756691603112132638) (lf 118759605059720) (lf 118759605059720)) (node (lf 1466523) (lf 123158993305676) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 81373255860236) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211553)) (node (node (lf 1368103) (lf 9297942731852075089960) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 891797947900542990) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 90170020102166) (lf 15503777959) (lf 15503777959)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 1080956277062172707) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 819750794927980590) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 135248185573424) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1107986671322202160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645553156100) (lf 6198817663272125448220) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 963870384271835190) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 1130538762775740532) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634747998) (lf 9002983994349209714758) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282651873428) (lf 8264952079822667284510) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 8855446079352376918102) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 134149814779916) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 8486322021408760414342) (lf 954855485616947240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 16845537300) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 8560181045397803286550) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 9298239969427482083368) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 90170355744804) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639757) (lf 7305793448880598712356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093899) (lf 1008906383028650038) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446959) (lf 95665967972398) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881991) (lf 1130534361507938372) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980628) (lf 1044953867785797680) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 8456355904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 9002758780282980319240) (lf 15101305045) (lf 15101305045)) (node (lf 17248944352) (lf 9076843038133824847960) (lf 17248944352) (lf 17248944352))) (node (node (lf 794689) (lf 116558836432926) (lf 794689) (lf 794689)) (node (lf 96718788228421268288241712) (lf 1130504670667014152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 7969876223440722624526) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 954857684640202796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 1153059504323035172) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 891803990382477350) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 123158389325902) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1153059506604736582) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259798) (lf 127555697705016) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12416376981) (lf 1008892084881047580) (lf 12416376981) (lf 12416376981)) (node (lf 516139) (lf 138546921832512) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 108860778528776) (lf 6376054815) (lf 6376054815)) (lf 3326217)) (node (node (lf 99517413531813) (lf 7527046293573482151976) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 10403020812) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 9445840929321540042766) (lf 7986798663) (lf 7986798663)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 107212987432990) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 116559775957036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 1153059504457252902) (lf 1744981) (lf 1744981)) (node (lf 131957436235950) (lf 130853024677926) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 401417) (lf 123156242088032) (lf 401417) (lf 401417)) (node (lf 101716973625493) (lf 954863182198341686) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368585) (lf 1130537661385048152) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 135253084520516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286299) (lf 774706001621647390) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1080981565829988430) (lf 2056347) (lf 2056347)) (node (lf 140752589668568) (lf 91268860657676) (lf 140752589668568) (lf 140752589668568)) (lf 3260709)) (node (node (lf 88859811084653856798556166) (lf 7822230227550390878248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1071941932995690510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040680) (lf 828744798566744086) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473755))) (node (node (node (lf 11342520453) (lf 783720904101576748) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 900815587818078254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406036) (lf 16845832248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 972885277557686320) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 8264852999531353325596) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826971) (lf 6124958618387998687240) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 129756868477016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080563215) (lf 918821190502973470) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 14362329174) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 82472901722126) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 31338833174565) (lf 7527172394363048755240) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1130538756333289492) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 747687701318516772) (lf 7449976939) (lf 7449976939)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 9298059825442386935848) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 891797948437413910) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 9445480653445977653284) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 819750800632234030) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1008901980485582894) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587159) (lf 1130537659237564472) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056519836713138) (lf 972886377069330480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295670933) (lf 756690503600504860) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730988573316399126) (lf 963882476215304256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 7305586267904576503816) (lf 1663131) (lf 1663131)) (node (lf 70927023743073) (lf 134155988795496) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 999903581552459918) (lf 1134993975837982750) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 15033417824) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 7379481350381815316524) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 118758262374436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907278172292) (lf 131952334995520) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 117659421818926) (lf 4362477613) (lf 4362477613)) (node (lf 118211661586583) (lf 16845946950) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 1153052355081388080) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282224791) (lf 7527091322972686172188) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542185) (lf 1080981565829988416) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 972852292208689160) (lf 16980353237) (lf 16980353237)) (lf 3285391)) (node (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1130522262853320712) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8560181040999756775438) (lf 16443547845) (lf 16443547845)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 1008895937198424092) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1135001672419377196) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 891803996086911014) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1153012772662280230) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115988614) (lf 14228414548) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 12080234548) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977364) (lf 16846258284) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1112522164304265398) (lf 140749837434936) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416360585) (lf 8855446047466539712540) (lf 12416360585) (lf 12416360585)) (node (lf 1548443) (lf 123158724870216) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 134149546344456) (lf 15101321375) (lf 15101321375)) (lf 3277079)) (node (node (lf 125906229502117) (lf 6715398561528040243240) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1153002877057630228) (lf 15638257863) (lf 15638257863)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 9298167914032467279916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1269808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 9076897053841562697766) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14161191059) (lf 131952335110256) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 109963377180726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 1130538761970434152) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 127556637229126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946329101) (lf 783713200876404766) (lf 1946329101) (lf 1946329101)) (node (lf 4094074925) (lf 1032270) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711)) (node (node (lf 127005338443943) (lf 819747496393097256) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 1152999578523361294) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 1107967979624464406) (lf 132506789404873) (lf 132506789404873)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3195253) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 8855392010868080934952) (lf 31339370061861) (lf 31339370061861)) (node (lf 972888033719779464) (lf 1130533258909286422) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 972867685371478052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 95665967857710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 14496235568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 8264898035527627112476) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 112158642372672) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741)) (node (lf 70926889394241) (lf 134156257230956) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509813789) (lf 8265060166213724373022) (lf 6509813789) (lf 6509813789)) (node (lf 12819292319) (lf 16912466044) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 972855590743572494) (lf 7315693637) (lf 7315693637)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 783720901618548780) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285601153092) (lf 16845668388) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590573) (lf 134151425392676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707908) (lf 1597504) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703081) (lf 131953073193006) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571270) (lf 1130531063107223622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 7305793459875714990136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905047) (lf 85767141982236) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 15033172032) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1107960283043069960) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 1466531) (lf 10604232734) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1130537656016338952) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167)) (lf 3342663))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 900814491930394668) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 107763280150566) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288457229) (lf 14362001475) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509781) (lf 16846340214) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 8560181070686570725444) (lf 2072827) (lf 2072827))) (node (node (lf 101165137297544) (lf 10470015004) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564827) (lf 8855392030659290234956) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450695256) (lf 9445840926023005159432) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3473695)) (node (node (lf 8412490009117514285188) (lf 7895990182247599030312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1130494775464869902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 127553281785876) (lf 16040911015) (lf 16040911015)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 918826688060915747) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771141) (lf 138004279394352) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577380161132323242032) (lf 972878680487821360) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182981046450943836164) (lf 1335422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 12214452278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1108016360619688046) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 135253218738246) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 121506572181645) (lf 783713205037154334) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 131955623329876) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 8560181039900245147660) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 127005875364007) (lf 900812289283194920) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1130504671472320532) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 107762206408726) (lf 128108474212521) (lf 128108474212521)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 117659019165736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296242312) (lf 1107970730551590934) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 101166076067876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167620109) (lf 12080930868) (lf 5167620109) (lf 5167620109)) (node (lf 35737416622121) (lf 963865983540903982) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 16375513136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256632915856606773254) (lf 6420241642551826022428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 131948912164928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 7305658325498614562824) (lf 8389369941) (lf 8389369941)) (node (lf 17249042672) (lf 140753461313646) (lf 17249042672) (lf 17249042672))) (node (node (lf 532509) (lf 10603839518) (lf 532509) (lf 532509)) (node (lf 70922862534705) (lf 1130493675550572552) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 101164599672846) (lf 6778560549) (lf 6778560549)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 98967589650476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601103884) (lf 1130534359360454692) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167084) (lf 9445777891021384646692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301985295) (lf 109962102554696) (lf 5301985295) (lf 5301985295)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 1130537660177088582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798732086115580952630) (lf 7969885253729721565240) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782210711) (lf 1134992876326354972) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 131949851967552) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 101164197019656) (lf 8523620447) (lf 8523620447)) (lf 3178761)) (node (node (lf 88255274414894044227608610) (lf 6715389554328785485864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 137998104920076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 8560262105793049591822) (lf 7986864231) (lf 7986864231)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 810737553727979550) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 1008900880974069804) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 1071947981182058534) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 118758396592166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106505) (lf 15033720928) (lf 106505) (lf 106505)) (node (lf 134702322573477) (lf 900819985864589366) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384969) (lf 1130531064315183192) (lf 14564384969) (lf 14564384969)) (node (lf 70926889558125) (lf 129755526299716) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118759605043336) (lf 7895963155152276619294) (lf 118759605043336) (lf 118759605043336)) (node (lf 2056371) (lf 13691240524) (lf 2056371) (lf 2056371)) (node (lf 123709958095064) (lf 675616913140924428) (lf 123709958095064) (lf 123709958095064)) (lf 3178789)) (node (node (lf 30239724216359) (lf 783718702595293224) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 16845488142) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 747680004737122326) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 9740205152082650513412) (lf 11275624488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 140746078683163) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1153022668266995760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312403) (lf 711654507326717980) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508519) (lf 8855446061760190873654) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1153059509691744372) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747966) (lf 9003056051943247773766) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990895282651873420) (lf 98966650126366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 123159664394326) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 135249326424076) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 8486322024707295297670) (lf 1008898681950699560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1130522263658627092) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 118757322850326) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1080956278002286632) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 137999715532836) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 107763145932836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 8855392014166615818286) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415303) (lf 1107993268392067099) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 1108004263508508720) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546515) (lf 783712101364776988) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 14227767360) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 828737101985349640) (lf 15101305037) (lf 15101305037)) (node (lf 141304157569248) (lf 9076897081329353392216) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1297089473536049180) (lf 8265105202209998159902) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 565315) (lf 1130511267736879112) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8560172033800502018062) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 963864884029161516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472097464516) (lf 91269867372582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007367613317292) (lf 11140464678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206178758790) (lf 1335374) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 16846094424) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928259766) (lf 129754720993336) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14563860629) (lf 10469621788) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124558540946620442) (lf 116561655005256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604047) (lf 118756383326216) (lf 8523604047) (lf 8523604047)) (lf 3195157)) (node (node (lf 95119098552453) (lf 774711500119310376) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 16845471756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 90169885884436) (lf 7986798631) (lf 7986798631)) (lf 3539279))) (node (node (node (lf 4764917767) (lf 1008895937332641822) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 9298113870836938735660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610181) (lf 101165472088112) (lf 64327403610181) (lf 64327403610181)) (node (lf 131407344877742) (lf 134151559610406) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 12214337590) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 1130538760896692312) (lf 15101272265) (lf 15101272265)) (node (lf 114852675792889672121417788) (lf 140750642741316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302683) (lf 774706002561171486) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 117656200593486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652184) (lf 882782497342357516) (lf 140752589652184) (lf 140752589652184)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 8855247895680004816936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1071934784895041550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 891795194289455126) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490139))) (node (node (node (lf 13490004101) (lf 810742501865848876) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122137102) (lf 918829986595995694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 1044942872669356080) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 86871887822876) (lf 10537312389) (lf 10537312389)) (node (lf 65424633159703) (lf 12214845494) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 639585917098639368) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 130856380121176) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572064459407374) (lf 86866653610014) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 131956428636256) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 9076473702282449567758) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 22542605918217) (lf 7822320299542938452008) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 1130493676490096662) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960523) (lf 6789149506826970382372) (lf 7449960523) (lf 7449960523)) (lf 3178861))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 7822338313941447966760) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 16845553686) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 828752495148138532) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033287691) (lf 95668450885678) (lf 5033287691) (lf 5033287691)) (node (lf 1071952929991475342) (lf 1080959575597252654) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232775720983) (lf 1130538758749208632) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 1044943972181000240) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 7527028272577902870556) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1008918473160097856) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 6125057697579801018376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023743041) (lf 135255500439656) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140077751713934) (lf 86869874835486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1135030259856408672) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 747675606690611214) (lf 7852597349) (lf 7852597349)) (lf 3211577))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 7895990184446622285868) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 11006148635) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 127554355527716) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095354028164) (lf 524323) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583703085) (lf 963865986225324078) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164759) (lf 972886381565771846) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1108019656671526960) (lf 2023543) (lf 2023543))) (node (node (lf 14429708439) (lf 100066027552796) (lf 14429708439) (lf 14429708439)) (node (lf 1405154423445291048) (lf 14362001472) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832803997) (lf 1044909887320358920) (lf 14832803997) (lf 14832803997)) (lf 3293443)) (node (node (lf 1351843) (lf 1008893186406088734) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1080949679992627228) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 94566456229932) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339946054) (lf 1130512369261789222) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438324303) (lf 101166210285606) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206178758790) (lf 14227767363) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 116560312827956) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549287205854937160) (lf 15973179502) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056315) (lf 9076897063737167347768) (lf 2056315) (lf 2056315))) (node (node (lf 14563844233) (lf 123155772080156) (lf 14563844233) (lf 14563844233)) (node (lf 2056381) (lf 138551887888456) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 135249057988616) (lf 14967038111) (lf 14967038111)) (lf 3326231)) (node (node (lf 125905692565637) (lf 783718698434543656) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1130538755796418572) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8560181044298291658772) (lf 15638257831) (lf 15638257831)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 1080958477025542188) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 2056240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 882806686598234160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 1153059508886437992) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 129755660517446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4093878293) (lf 783713201815928862) (lf 4093878293) (lf 4093878293)) (node (lf 8389107765) (lf 117661971955796) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 100616656707719) (lf 8264961092519480180776) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 1153003976569258006) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044945627757707400) (lf 1071941933532561430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 1044925280483147812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 7822320302841473335342) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936101522781667380) (lf 15570108464) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 47830836371475) (lf 8855193845887406506012) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 116553870327872) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 8560027915313891016712) (lf 8389402717) (lf 8389402717)) (node (lf 70926084087873) (lf 135255768875116) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 532511) (lf 112160789856286) (lf 532511) (lf 532511)) (node (lf 12819226783) (lf 2056219) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1071934784022118414) (lf 7315693605) (lf 7315693605)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 7527082324569524437036) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052438445024641036) (lf 1130522264732368932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307497500845) (lf 135250937036836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 10939777088) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 138550143057966) (lf 7583834161) (lf 7583834161)) (node (lf 8191327264458147414166) (lf 1130533262130511942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390070) (lf 107764488110136) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532435) (lf 954848888547180572) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 1135030259721961536) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 1152996279987863560) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 29140078370853) (lf 1134993975972691998) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 134149948997646) (lf 7986815079) (lf 7986815079)) (lf 3375437))) (node (node (node (lf 1543577607) (lf 85770363232284) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1044926383417786406) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 108862791794726) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122889) (lf 14362894422) (lf 122889) (lf 122889)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 17180917787) (lf 14564384981) (lf 14564384981)) (node (lf 2056435) (lf 9002902928456405270596) (lf 2056435) (lf 2056435))) (node (node (lf 118757323341960) (lf 6420223629252828135454) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056383) (lf 116561923440716) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 78074720927756) (lf 141302345490649) (lf 141302345490649)) (lf 3490079)) (node (node (lf 8412526037914533249156) (lf 8264925063722461151272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 85221681004558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 738672805482364950) (lf 16577781959) (lf 16577781959)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 918841537642201128) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 819750793988456494) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307415701) (lf 138004547862576) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 1044936275599491120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645553156114) (lf 1032259) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1130538762373087342) (lf 1810635) (lf 1810635)) (node (lf 69826975227999) (lf 140750776959046) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846763051944411276) (lf 7822230222052832739358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 138552693194836) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 9076689873965052117004) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 6715398561535624495238) (lf 918826688061112360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 1130511268542185492) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789159081) (lf 108861718052886) (lf 132506789159081) (lf 132506789159081)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 8855446054063609479208) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 747687708499165220) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 8560118002699601379364) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167751181) (lf 12080144436) (lf 5167751181) (lf 5167751181)) (node (lf 3288719401) (lf 1008901980485697582) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038389123694614) (lf 1044942876092203076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 16509747248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 774704902110019612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 639040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (node (lf 17249042656) (lf 140753863966836) (lf 17249042656) (lf 17249042656))) (node (node (lf 794653) (lf 1134993975838097438) (lf 794653) (lf 794653)) (node (lf 8657575993) (lf 1130494775062216712) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 7305793436785970806798) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 819749694476828716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 1130537657895387172) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 9445831934216913190948) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863667727) (lf 13690830915) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717953587) (lf 1008905279020466228) (lf 7717953587) (lf 7717953587)) (node (lf 9076798001593970114710) (lf 1107994370387132486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 8560181064089500958776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 85770363207708) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 16912449600) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 8560117987306438590472) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 774711499179786280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 1130504670935449612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9076770939857856561166) (lf 7449927751) (lf 7449927751)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 8265096202707324796972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 1130537658029604902) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 127554489745446) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288440841) (lf 15033172035) (lf 3288440841) (lf 3288440841)) (node (lf 134702322573461) (lf 918834384642506806) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622493385) (lf 1130533263338471512) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329366077) (lf 130855037943876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 237595) (lf 8264898036627138740254) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 14227767374) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 90169349013516) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195173)) (node (node (lf 88858040197222780681601030) (lf 810740296198815784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575462789314) (lf 972862741193359374) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731139051561) (lf 7305658333195195957270) (lf 57731139051561) (lf 57731139051561)) (lf 3359067))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169894) (lf 8855256906177794457646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 891820483057057840) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147925139) (lf 711654508266242076) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 9076897071433748742214) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117414155484147122316) (lf 7896026205547059920926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1080981566769725526) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 9076770938758344933388) (lf 1892515) (lf 1892515)) (lf 3522863)) (node (node (lf 1384489) (lf 11274813480) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 1130533258775068692) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110232232) (lf 135249997512726) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260777)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 138549740404776) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 1130504672546062372) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 8560172045895129923620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 116559910174766) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 1153040260453302320) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159251) (lf 8264925057125391384604) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 1135023662652096576) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 882780298319101960) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 303139) (lf 117658348077086) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1130512367248523272) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9076680867865308987406) (lf 16443613413) (lf 16443613413)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 89620667170844) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 1008900880973955116) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 137999849750566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1044926379994775590) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 639043) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282388627) (lf 900818889976905780) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 15570526312) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805928128694) (lf 130854232637496) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416376969) (lf 116558702215196) (lf 12416376969) (lf 12416376969)) (node (lf 1564861) (lf 117661166649416) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 127552476479496) (lf 6375989279) (lf 6375989279)) (lf 3277077)) (node (node (lf 125905692598437) (lf 7822194198753371848744) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 972862741059141644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 7305658332095684329492) (lf 6912794663) (lf 6912794663)) (lf 3375445))) (node (node (node (lf 4765048839) (lf 1008913529518686238) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 138001057775664) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 135251071254566) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 16107462768) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1135007169977516086) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905638600) (lf 1130533264412213352) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224719085) (lf 9076770969544670511172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 8264916051025648255006) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1080987063388209230) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 9395634188) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 88859811120685952352403462) (lf 98967321215016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1130534357884059662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 10066722838) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163))) (node (node (node (lf 13490266249) (lf 900814494413422636) (lf 13490266249) (lf 13490266249)) (node (lf 96218744414351) (lf 95662746632238) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 1130531062167699512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 1107993268392067120) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 6420223628153316507676) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855638) (lf 1080973869248479296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (node (lf 70927023841393) (lf 134154915053656) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 855771350710796430) (lf 954849988058808350) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 9298240000213807661152) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 6125057700878335901710) (lf 1990819) (lf 1990819)) (lf 3424565)) (node (node (lf 57727112241189) (lf 7896107275837910876200) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 747682760361295894) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 7305658340891777351716) (lf 16040960235) (lf 16040960235)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p23084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x387423783a50b3641a620183c2a0cf0a047155065873e16ec24483cea07f40fc3b4506385e60b34193902ea0c31f7c3b3505f829605147128dbd0916037c81e50578f56415c2ec505d89ee10f282dc5850bbd41662e486c50af2197282ad0550bbd415e3ef87f8a0ab3efc3f8505381b6382a828c26f03b5413e2bc869aa09b0e742c8845d07693f0e16680f0896b0e9c1fd8fc2896712cc27a84b4a09701cc3a65049899e113c25850478cfa16942c0504588be0ed2812d03b204a0462821c5a508da3f1232dc3a50cb5410617e902ea07f1e443fd85daa07b0e7c1e78117204b40943d4503b8b7612441e75039a022014c3fc80750e731f7c39c43198b9e019c1ee4317862e0d2418c5037806e3ff281ac05502f6045a819c5990be93ec60cf8fb0a0631a6c15e863ca05f0684815502d893e0f72815c5b300b607721ebc3a707ad40a60d080df05e6077408c90278eca4096401874485db01b41ed42e985da0d0417450238a3640862a185548f8b01cc3e2501f824e151c258501d8202149c23d501b893a0f5a357c5af0b0e19ec2ec87f1103a204c35746a5834e01040e4469f8a36135c2aa463d8d4a15ac34f46398c7a15a431c50198a3e405e3888558a02b1b2428b8097086a184412d88290edf202c3b750138e2a156a808c5b10bbd403e11f827aa01b16a40e8500b81120292804c67d0d39401e33e85a50d39401632e867683eb0e341c781f4a0070e2c18850018ace15a432a4f4184f61b2c7a041b7833e00b412a81b68197032c6a780d91b15042608482e69fff022406040bd811202f27fec08901513fee04480228d871b3438b46bf8d7e15cc3614ff99d223a4c3308e8e9fef06a42e881f48abb0e9428d851d0789156e2ae84eb0ab51e3e41d833d0f321e3a7fac2ff1fe720d43c1c81b0f053fc635e86bb061e12ba7f7c30b095d05d60ad81749fdb15142aa4feb83363fa60cb89328197034c0658d5e9fcf02240534fe582c2056c0534fe38f4e203640f880c9fc3022405f4fdf85ea07727eec5bf1fb70e7c1e64fd9873e017c1e7480f9006203a7ebc2b906b93f560d485cd0b013f4e32c87349fa308ac1304815903e1cda3bcc8150ef13f3e2ee8fcd83b63f2e32c87f09f93005c00e80be990b32141648bf89f8f119441387c390361f0a7e2c3a5080a3f0e01e83c28d07160436786830a0d3f061bd839a87670e741d94fbf903a1e927dec2f513c53eee0cf81b68db31b2436c4fb981aa036c6af4fb78506195a7dac5c10be13ece367867f0a0d3ec6164858b006206e27a1c58907de177a193c3270ec220743c24f338d321b9a056c183071e0312055c0ab001e02b2271c38d1e8510d61b486110db9060e0ae8182886310c42718434970f145c3058f328e971cb43a54b2f970e2cc459586ff165d2e1e5c38b810e062dfa5c3c7070e162e1a374c5290dd13ebe36686e70dd219f42cf85809f5b069c01d85a705ba08ac0e74fa980e23ea27d5cf2f0fc13ea61d384ab1f4f173c1ef4fa58b360ef27d1c1a9060e089c0f94fa18cce16b42f044738b1606da235c46b08e6141a392c5c703e519962d686650bc11c863c287890e421c9440987f71f3f1acc2b085de9f330b041ae47878eae1e1a003c00700023e641934f9d90061e227cdc3a5034e01240114f9981e220443c34f9788b6131a21cc5a108720f125efc24104c1204640f873c8e531ca44084bdb97be2f6c2834f958b5201241e04f938fbe1e827c8c7cf0eaf207c3ab475f8b8a3cfa395c72b0ebd02460b080909f1f1fdc7c6c8030fa12b1e1668ac69f130e9c1ec4f3f874e0f6a208c1a908211d361d38f88882307cc2e385d308211126224872f0e991eee79f87ba9f1717fc3294f898ba60f6a7c3c5d103e53e160d481f49e4b14847924f8386e205ce29381729f03148c23c4f7f874e0f7a7bec1a90ba607d23dbc8310f6d3dee401873e900320544004f798cfa1a6a7bbc51d087d3dd633a8e8e9ee71b3437447c9903e1e723e2c5d303e51dee3bd87c48e5f1cbc3dd476d904a1db2396c72d0f913da60ad8f689ee31e843ef875c9e4f14ac7934f298aca3ca43cd4f6f824e054a7b4c52d1ed13db600480010b120ecc2ef8f6b8f3a207c3f94f6986ea05d27b3c5ff0c69201e403866c9ecb1dfc40d88268ef720c43bd4f6384820a127b0c5c30be117e62b386bc8bef17dc2b385f89ebf15cc2bc8652905f159c2b48652900f20bc41888069ebb02e407080bb00453d6e05081749eb306ac0d6835c9eaf09041334f55883e141a7a9cf4b07353d460dd836b04c1061605d81848efb1e54412877c9e9f0ea41d585069e9b09041b5835c9e97208c3ca4f4986da3d1e07f8f209e8b0cbc0a94f4382ba04940c1465b8b4a0f0a32cc81d0ec1031632c85710cb5030e061801501891e5e41d839b0e631cc43cb47778e621dda3f4c7210fd215927a0cf3b0df13cfe40588369e7b01dc09481529e7720dc3bac80b0ee93ce613d88070ee720c43b94f3781c2008a79ac15d03093cce33686dd1012208e41288229e63018405f474990621d223a7c7e70e9d3cbe418882e8e6720bc41b87330e5e20843dd86dd09c6112a796c36b04c53cae2b287f11e5320743f44f2782b6028c792c37102e93c8e2bc856906ea14b479081730dd603fc350417382b604040b94f2182b605ca78fc07f02a9) (q (ReplayFast.packedGroup 6 0x38bc13a844509220bf419347ffa0a634343ff8e2701ba3884118907d1c3a0f8c0a58e248fff414c6868e151c1600940328e0100c6374c4b78e2087a3207c3ff432783be41841e8430d8b22118c3484119840e0bd41938fde804b388406e8e27004a228471283eb07c60c346868e1d1c0208c483e81a100be16fc2e085c3027e05147158e2f1ba636f424480df05fa04643a288030eca41bc0ef48a182962cf2326c2530b1a10ac84840c7803a031a012ce21145e38540128e011c4e382c100805f0c9a170c71782f50dca3f7a326ce0b0c9a20160698d848c9b03741f08e271c4a0f8c70e859b0be2197c70a80251c020fac68683a5007a382c4b78dd304020e4c06c8d57211238a43268e2b0ce638c42ad854b1659193604485bf00be068413785fb03b61da43c888050c9a0f247f08127023a2284011496f8402017c4b74a2f945e38823a0c59b0e8128be8298d0d028200947008e151c16080402f8dd312df0bcc0c686e58ec220743c29074804b0c340128e24888705046e9430d81ba389c1f583e31a1a426c70e402581ba389c705830d0886382c71385c70352385406e83e1185a374c4b78e2f004a343411485f50bee07c40f990330b2e0e2c7168e29062a0d041a882890ce638c437283950daa2cda4b7c4431c4e171c0d480dd07c2422c68682290bea07c40f99033071638b42b58dd31b0a3854614814702fe36f4174817b158e0b344b784cf0d750c36186859b1c3a0f9c0a08d0c8e8311bc834430d9c4e03741f085c70bea08a47e14025892216ec06e83e11c4e0f9c0128e1d074a166c18683c30086035c6ab430d85ee11b41868e2d0e8219ec3c888190d65110e7058e270b8e06a470a80dd07c23f0c114909b0bea07c48198e1d0b2e09fc7168e29205a00e401b8dbd05d2355c1328ac7059a10ac1298a2f1462148c221502d81ba0f840404fc381b63432186c45b08de11b46de8e2d01be3f0a06ec0dd061a019c686806d21150c3606e8e271c420c3459e80651c020184031804d1b0a374c2df90a2a04b037c22f803301e13fee1b582ea9fa719f435d4b3da0a63432563c59b0b32421c70e430d861a019403c8077213d205e2cb85ff0cde18da186c30d00d2422c686430d9a1a38841868dd28987124417b9024861b054c70a804d004a0c34700820700ea3f4c0c6430d80d6422a0c6c2f320d5037671390531a1a1e9c71390531a1a0374118813f02960c34040840703190c368298d0d1c4e037409f814b007a06360c68e1c823703646ab40dd9c42205c204840700fe01f406e81391c4a38746de811b1c0216fc02f845f0986122418685c31c5d130e1cf83cf09031e9440e87cd098d0c3670a8e251c3a36f408d8e010906122471784810cfa1b0408f830d1c1512067128e1d1b7a117c70a8e2d05d211f4563430d84020364069887710ea355c7fd8d8482370e7c0d485c703e60bbc1878e2f0b7612243a340dd9c2a388440b807f1ba612042048e25091601742038e1d00fa0e7c2618dbd01ba38042df83cf0f4a1ea440e88030f9a1d1408d816b8322132206ecdd31c42389424581a90b8e07c40f9838b167a12cc1868e0b0352017470a8c2d1852036406983931aae3614044827f05020d74715816b0b6e22b449980230312037259eca151c160aa4593448185de0bcc2404817902e374c0a081391c4a36f48168081007a00dc70e845f1b7a355c0b28c291272428459e502d902e374c0a08e25027238540fb82291c02382c39e80d901a60e4c7178d571b0a170c044902d05de424c33e86c1024e02fa849cdbd1c2a38b4174909ca05b017c8358761103a1e1419448179c2a205c04080371aae0364705481780ba0e7c0fb82291c02382c0d085bf05e607743b487650f22200c3d68745079e122c71281471b7a034c06c80df1b0a355c81681148f4f0e9c2e2840107b51c960d487c4890338040d4872488fb11f427684808e8f117c01984c70f9e1f4c40f87df0f3a205c1da85610d651cf602f90928987037c22f8119098e1d1c3c887d4831b38948298d0d1c42374c85485bf09160e7c02e83cf0f4a20743e687a7103e1cf40a2905f1b7a037c019845f01da063426150a99c4238946e9848b00ba389c8298d0d04620e7c70081a90b8e07cc0a282ef061236f471780df2049429e01780df08be059407650a5874a0f0a851c17b20bd42862938170a13f380470a8e0b04020e4c4f6509d859a2af284dc5c7045241f6203907ca13300cc22f80df076a04643cd881d0e85425e17981dca12b10ec1e25089874a010c844503da05a40f2849d06520c23f7a06ec0dd20793f7e0d08fde902b0bd417988151c5d42462fd86149e5317ec79440bd84d605e405e508f81be0462816c1791fc10ff62e283a707fa40b2846c5750aee008a830d0610f55422e0678d84a11310ec1e0508788c638b2842c68106b9420e0b2893887bf120c1ef47eb903e1fac2b250818c8a2e2a83fc1a903e51ca639487a09027207440943f98b8a0fe483ec59b0be941ee0d080511fbf16f47ef5079861207ca83bc39d00560ed232bc5ff0cad41d61c98328a0d30e948345073a09e18ca838c67d0dbe1a6a837c26f1c1541b62548506902b12ac6e946b5902a1e72358c6b50ac61ac2834c04720d141ae0d085bf03b93e8e2e38fa2804f0ca41c98e0a804b009401580271b7a) (ReplayFast.packedGroup 6 0x38bc6e9848d004a05146de87611c3a0fec79f40279ba63804013802500b605ac59e831907f638741ce83e10cae389403383a70b6606846158c27028a36f406f845f0fa200cc3d0879b0f3e1f7c40e88030ece1c7c3a1873f0016429c07680831aae05a40b380851b0a02fc05e82fd1f4e38ba05ec05b0342077c05e8114817f120c08b8179017d021e33085d8810b016c0bd9035010e021408a8487090a0be417d866589d20cf433287dc8633195c7128b3d00b605ac0338025063205146de8e0b040a1e1402d81a1211e409c815478585fa38bc2e78f3e8ec30e742c483ef2131195e59e805b02d600942d987651c5e0bf47058205205e1da43c887fb167a195c01285db0cce1f347154319874e0c6459e40279ba6380470a82f3004a08248178761103a1e1401344c78f1a38946e9816b074e2cf40128e150f1238040d085b304120bcc81587690f221f543fd8f430bbe38742c183fb096a116c26383198906123418c8e2e8f13201459e878902d5201670a8e0b02d606a459e807f0f8a0bbc6148e2b035205ac2e98b3d00ce07c414088049853009410d905287bf0f7c26347d1806630b23c6cb3d02d6009432b87651c5e16bc3e68e2b0f1a380470583c3840a0f0a3e6c3ff0f53019c3d2c5cb1e7d1e361ff878980ce1d323b2c3ff074e127418c47458bfe18ca390c5a1211119963f3878c8caf2cf401285870b1238b48218e1c83e701941128e2683bb1e443b440dd843603720b5c16b004a38842d8839f167a077471283e9028a04e470a8dd309160f3c3d587df0ece07cc700854b841241ba0f9cb3d02d607747128e210272374c245802507d216c41cf83cf0f561f7c3fc81451c2a06a4705821b07263d0c3908e1d1c5e0e9401283e90b6240447c5905b208e160c7168e290b9211d4838866483bb2cf40a3816b804a38840f983e903ba16c41cf8b3d027e374c245905f079e1e9440e87cd02d5130e10281a11f4209bc7e641f3967a07cc71243cd8b921aea1e1c1a104de199c7e743299f9617720f9c14b03bb388419481f31c02009470a82091c4a0fa439e8e2f0b620e7c0ee83cf0f561e943ef881d0ff21f342ef8f8b20b6131c26485831c5a38a422d854b20e238c20eec0251c2a082471283e91b7a120c1e184c3004a16c471283e904121cf471781dd0bc2416c32f8e290e8a0f3440187d1099615242a58e310dbe1c721e6c65f034200942d8839f0f521d941e6865703b51d160128e2507d216c482d8e29167a36f42218e1d007a0e94614845b20d210e46ab817102ca24420eec0251c4a0fa42d887f1103a08240d0876103ba0bbc241873d0d7e38ba1e1c0251c2a082471283e90e7a38bc6de8f1f0786130e7168f8b059a11843fb88030f121f44195819b09950f0e59e80250b6236f471283e90886387401e83a50b4a0f0c26190891c52416c3f886bf103a0bbc3b0906a898736f46148d572142420a193c08f018107ce7108329004a385471283e91b7a16c41cf8b3d035201941938dd301be122c26183cf1c5e1e943d485d1103a200c3e68745098e423c22d846108be0bbc7168e1d03e616941d2803d00fe0f0a193ce210652009470a83271f0f086c7054327804a16c46de8e2507d238542218e1d073e382c1c9811b1f2e38bc2e8830f064e1fc43fb881d10061e943c483cf0656120c1668f871c593e5e01283e9091241943d587a50fbe20743fc87cd1f2e41a27c3c67d0d89110e0198f431ed630b2194ce151b7a00947108b3d06520f841f28e1d208638b417482cd004a385471085b1088638540128e0b0436277a221cb3d004a410c716858703ee382c1c9832b0f12200c3fb85db0cd238a42d0908902350ca659e8329088534361048fdf1f96177a571c1a9061e3e1a194ce151b7a388459e8d0d1c02019457183289a1b0094104903c89870e7c26143299b7a38540128e0b043640f470081a9167a0e4c3908e2f0ba241440f9840505de38742c48d0d10061e2419447218b620bdc2488721065141460128e151c16086c501503d804a2cf483790630ed238b43c890430ff638742c490109a1b00942d887f71a1a1772571cdbd01be38540128e210b62175470582350236201457184832079411627e84b695c72cf403f90450d7e38bc17b849115c541160f08ffe9c4f06a4713501b8b9e406a3e0c8250f8130b61ce85892089199671886651c5511ae1cf9050800f30b4614845b000e0b342358e2c81cf3ecc28380e708b103960728506a08f011c01285df20b6160c2c38e291c5a19f423a9047078a186c34d465784d6195a843c1a104ea076a1dac39d076941e62c385dea0eb06840ee506f834216cc84b5069808641a232bc6451c56172432b5069874a00942d8901120b6160c84a8e28a0c3167c8384f9f8b6606840ee87690f221fec40c8f9ea05306a481450539f421fdc401878920e9414624583cea05b06848285029860e1f127e1c5890b5a199c2ee4f8b8b0e4042713c5d120f10c9e1938d0d804a197c33486671c523e2c71543278bc2009206ec6690bb9009671380250b8a0e9c06e83e120a60c9c6864ac78ed215943c887ee94630f8479f43fd80e20ff2517c3a700e212ac1ee496f80b640a2450c5c50fff0e9c193c06707b50096012804d1c420e7c71390531a1a018c03280611ba638046c281a10b7e1ffc2e085c31c56))) (q (ReplayFast.packedGroup 6 0x884814449b8092429224cc49b0932141a078c0f103711f9602387e49f9710cc7d8c71f09d13e9e2dc902c9f4b03d40114fa3845a16747cfc2db039d3e1e1658f869f2f01c43af4f958b2a0eca7c3c5930371107620e83bc8eb70ae418a40f18eb603c27bec59b080617d27bdc2c506653d6e2e385f49e870ecc7b585dc9e6700b41278fba9e4b016c17990749e47127c3ef4e318b4e073a710c03507ca38840dc4e2f89d612c2716c5671e7d38ae09080e89c5316740e64e258eae1fcc2ee4e218eae1fcc808480389ea1552395c0350b2a200c16487a30e5606e270ec05f0b7e40b2401c45f07691296252906c8f0f0b241ef878706551b962e088028a97016c2a582f30dc938562d481ce9c1b0d2c13346f58f1e1bd2705c5a90399380601d81c8801700cc1ce80df001640926e9c067080202023d3c0670f4d1d6e7bd875a9ba300f420380809b7b03fc1b68d858a563c826abc5b30416076a686c62b0ced1e76140879c88d701742354c2d85720b8a615c0e9004530a63f985d8984f05ec2488990984b11d41e04c238ae218ca125c08b04952e1e100873c967b17042cb866f0be52b8e2cb85f285f3147c17c4a7380b6152a518c5cb1efd28be2c485de9063147421e48258b220ed240fc46f21492076706848d1c21206e13681da90330cfc18d48158b8617d2405c38f02fd201615d80e8900719cc2f847fb952a044c53947ef8b863f4a3d0c7a11c2e37f41028e068fdb14ac0b845e388f213f421f45e189ee15522afc5e30abe17823f3c54503011f9623a865a8fbf019c7c4479180ce1e4220fc41f01211f766118c250a0d1f6e0bd8dd08fb31f4c2c480330fe61f241da47d780ae09b42d981da8fa716242ee47ab8b960b0a21cc7ab08711f462c385e28f9b16840b547c58ce617da3dac82f1f691ece7af83cc8f63151479a47ad8a4205c23d5c7ad03ba076a3d0c7a11c1e080470147a18412086c6fd479d8b9a07c2005cf7b00151e662e982c28f23171416147338d921cca073cf4f01cd1e362e88ff08f170fb481c47898d922e1a1e1c5b3078503762c280dc898716cc26147858b66343208cc05102311e061b490148eff1b44791464d8cc619323b4c39f2075063602f818c88e7067c23944358d9210d23b0c6cd1e651d462958f5a836b067c0da41b9833e06e21d8c39d07610ede1ce83b682fb05640be41df8342077a0ebc1a103ad0f3e1cf83ce83b706840ed41d9834207620c2c38f03091bd636586f48df71b2c37d46f78d961bda379c6cb0de51b6e36486da8dbb1b2436e46f98d961be23a6c3ef0fa11d1e3cc87508d0b1f9c34247438fce1f9239fc7e70f691cee3c8873a8c071f7c30147278fbe1f4a391c7df0f551c7e40587b28dd7206c3bf4657904a195a19ec82506791ba641287b08d6320c435846e790621e022b2c7ef0ac91b8e3f6856489d31f6c27446b18fae13a2342c7dd09d1195e3ec84e8867b1e2c19e400b8e46002a301c7270015131e0ad90a0890f14847f64485899a408a22cc05f20d50bb61d382ec83eb06a40fa4443834e40320dbc58f036d10e602f8fdc88471b3437443df842a3ec21eec3a508710f6e1d28fa487b3056c79240e982be03a21e5c6cf0d09092e0d5824a83e306a40f843c58752108a0b7c15b02dd05c60ad817082ef056c0bb41d1834e07420e7c1a7039d072e0d381ca839b069c0e641ef835207ba1dfc3a5077d0f061d283c4877b1b4430143198d9a1b9a17cc6cd0dc50b0e1d383dc84d306b41614265875611620e4c1a7039106060ae8180830f05740c3417f82ba05fa112c6cd0dd505ae1d283c082d30e941de416780de2b8a08dc5cf145d045e0378fa2822b01cc7be40ed874a3e5202ac35106960c4a012c5b1073e41541e54009889e12b2003cb3d0012009409f8e151f0e2cf40048063000e38840b580591b0a017c7008025027236f40a08e250b620fa42218e1d007a382c1d281a90236015404480bf823a008a02acb3d0012001c710816b00b236140318fe10235009e32f8652800f015459e800900c61d3459e8009000e04fc70a4007817e380402a83a7167a002403183d9102a0094104849f1c4a009c0048b3d027236f402a83a700c60f6409083db0ace15dc254803d096a0f04011841f000d02fe7008055074e2cf4004806307b22054012820907b6172c715849f1c4a159c2418fa91c5e16cc7ef8f9f0ed20fbc3c88e1d0faa1fec40c84b50d661ac422d85610dda13142ed8e310a92197c38d40bd87de110a013ce1d07de009a02acb3d001204e459e83ff1c4a015470085d3004a0fec70e83e1074e00240318dbd08be1f443ce881f0f9e0f7a02acb3d07f638741ff8e2507c2009e01285b300122cf409c813f1b7a3854104844280132cf401380651ba602f402e8e210ba63cfc05f8dd3017a01747108b3d07c2009c02a8d850ba6382c0048e1500ca06a403f8c2920ce07c205fcdd3017a01747108b3d004e0bbc03f8724817b002459e802700ca05ac26385d314610216132834304d1002605e8b3d0012389401380651ba601740428e20817b2cf40048e25004e01940b580858ba60ffc79f4009804e2cf411281a91ba6021402e8e210f8a0bbc03285d3001207cc717848d028a36f479f80250b5e2cf41f083fb0e8e3872042c027167a08940d4816b0f8a0bbc03285d303e6) (q (ReplayFast.packedGroup 6 0x2eec01b81f7189e057c0b08505004606a460b808108121402282c15b02ba20f2280c15f02b613ec279816102ba155442287fb0046210442f435383ee13ec280815d029604fc1a985050352389c88f84b10f22216c3cc8c9090b706a40af815b02c2057403e8023107b210442d8195107921060c4818f108121160ad815d0c451e461ab834d02ba171c0f88b3d17763f841444505827e052c0fb84fb0a02141442285970802445c3c8484586a614141d3911d182d1fee0ad815d108a062442e450586a607dc28287fb00fa42342cb815b02c2306c5dd47fb987a0202282c35302961fec0af81610a0a102a3fdc14b06a6057c0b0815d21ae3224282cf9b182d0d4e0ae807921ae07dc0a5813f00f20184032806706a600340a284f30a02322460b882b1f5a11ea1a9c4fb0a0212bc1ab834d06a605742cb8b3d102a0a3418d8bc90a0a31645e58c4518aa111461345058a0a2f4c65b8cb1194e09d417e848d14e9141627d850509e614040ae87fb19da2f6c17e849102f625da3fdc15d0ff62f5c5f0848b05fa29d4574864b15e51fee13a84450ff6259a5e4c4fb06ae0d341468501095e30245e48bff180a303c60a848904ea32aa549c4631525313e12f8c4e987b00dc5dd4c1b8be63f9431580a4982f305c6358c1b187903c62c982cf01e1449e1ab834502b6058405380ab0082098a892c3e71fb544760af81612239448e16d847a99a7137426983d6998f423479f4c4998ca331c7d38c489957111454a4c91a1ae32266448cab07ca0fbc6534c899912325c1f48c90995732ac1f18cd2989f00ec62751218cea17ca88fc15f02c20e9401e8022a23b069c01d802297772eec06c8c64a2370cc4119511984c218e288bc8150961418e2cb90630c6d44562e08652a2270e5445643c380be0f0a799c2111e65444602983cea21f17fc7ea4c1b83fe306a886c5af0bbd442e25b8491119d4426029821300e942360af8161211915c62b8863aa20f2b44882c70315a5440e2e381f0989f057c0b081cd034e15b40114c17989e08441028c16989f30c40fc8c4e9c4b0844712847291eb1d5c3f985da8ec314941b787608903122424090648c47066c47a46178c2e188c2c05101835606a414150ff9ed200fc8664133825e04cc01150fd848a0a2287dc6950d2e1602877c23f016a43ba87cc38d0a8e04d40c150f78ae6159c35050f5871a04940bf50f38a8e049c0c050f18a8e049c0c150ef85223d061c3864b1e8143b61c6813102fd43ae0f0900304760d44339828484bb16943f290a5014205da12cc25d066e0962874c4cf21a523d60cb819111e9439e7698d3f07ce3b92872c1e1050d079e0f38316a1c718041e250e186ea0c627b9c52d1ee5433629690cca1bf0d8414790daa1bb169c0e850cf8a5a433a145c32f03ce08ca143c28b06960a1a263c101098d42ee1b690ba886b14343a18434a1b708fc12d50d7a1ae2c0286cc1e1062d435e0c78988a1ab18f475450d3820211e202ac38b03c201541424d838256054a3edc7db1b0543462908f48a19f03fc866c3751e41432e325827aa193136480950c78a86134c2aa50c5847e0a443c050c381ea430622b80e8a17f00e404047338dfe15041c480b30e6542f62a184d3096213b42aa47c38f86209a399c6410e66202285dc0ff02dd1dde2d181cc889709ec3bb844aa047167c81186368dbb145c36e41cb8b46072a85cc5a70b4608927b9c3751ee542de28b8434a16b0dd40b950b3883210ca858c6410a7a1ef23e1c7c308d142be0f590028c33189430c8580a15b0dfc37b5093864a3f02404c53d21251ba61b3868d0db513963de866d09ca1ba4404509786e6425a855c51d0aa942a60dd82e2a14f171c2f850a38c861be2415c5a121491a16342882aa1433d4c36d442da0a210b27f9cff30ded3e9629083d91e4200fc04c8fa49ecb0d9c7b286daa12f147c84b509f8b4a05aa84ec0c31b21426e22980e8a13307f471f50978e22201a84ac7110ab5424e32086f8a11f09842d181cea11706ec1725089889e12ba841c54309a6155a838c419089541be08282e6a0db01ac011506b8c861ef2403c6291ee51d0e41587430a990b7e16f863c8f7b201c37c46e98dd210ca3dcc54509c51e3e36586ad056a1e3a247c5cf07ad02de05b853f0d96192c22587b90f7a1cbc32b8747106e05f424786faa0d33ecc35050678c961be2224c53f02260f24224817ca0c715c42f84f659eca0b4282fc6f90f76112a3c7c78f0df5416e29e83c90d5a12f42268492a0ab1ab437b47778eee1ef2829c5cf0ffd414639f882aa08f169c0e5503d88f611dc02387cca07701140e4503983c20a0a6ebc59d0395345629081749a0b01c47c44d039bae341402f805d1a0534166eb8d1500b634126ebc04f00a2014c6eb50358b3a40be01d81cc8f2310043c8502d806a3e1c7b8904c82db00fc085815b02da141a79bc0691e6d40ae2df81daa0531134332426981c609a2063c069018e04da813c06d0f492096231882489d31cbc274479d80d61e72812c5b30bbd408e2bc86a0a02b01040e6449b8b52126a806c49f1efd3e8e0228fa29fe31a041344475807e0e9423a80230782026c085430780de0c1c83f4fdd808a169c17081ce903f010c1df43f787ee207a254c4a91efd3cce2c58f329f9f16a402483c09f9b15e42b486a08443) (ReplayFast.packedGroup 6 0x1041745125801a0302890d121170503266918d8b0192357a890cb850e062cb288fc67d0bf21a6a815c36d020e40aa88ec0970c1e144c2725015a21240541715117984a2c4a884c2e30b4e0b9a225c387016a192c29e8419089528a651491091509096604b861104b143be29490eea2130a641488a3ea1df189c112501b8206406a6fdcdfb1659432e1c380b5219509ee1c3864304f504d62a38135030d426610a8e3e83e307c418a4d079a26341c10a8d189c1f13fc27884789bf741545c244e5853a0e1c32184e489ef13dc70790991a4d13de27b820b042e37ea874c5e50ced417e29e905e9a5f04a485742d586a20b5413149cf939e27d414b8a849a1334bc72281fd1c2513de68481ff1a21024627b80990121438610c821d04063922869c3e51a752ba65748260996332c413050a79042428e7978bd6a11b3ffc0bf4ba797322e6c10d8ba697332e6462f821f18d90bc62f3858084e70bc413941f18ba201ac0f8508b8b861af23c1c0611ffd1bd63258b5e84e70e0417a82730de90c063c18300a0ff019483f507387c2177a7a6c539188931661c78f4c8c4b189462c506d8a2e2d4a833c3630db541563838b7ca073049c0a8503581fe43345c1502b83820b8a80dc1c105d1400e08182e28847189c2114f9b8a7a419a7a3c06100d2053a079c143030503be09583d50965000e079800301dd388608282bb1f3506161b5838f21763d1c04c809f09d613c40c28e2100453f962158eae9f6b18ac7f340bf824602fa7d2c06101013e6e08e909a9f2b06ec11a4f7182aa054403180809c4f133c227901c9c43057c15d8f4c99db02ec6764e0b8386040c1744d87a16e41446444d8194320c8c57b4d578cf60c3267ecf35011232aa67dc69b05cd325e2918c96991b17bc646410986da0422644c5170c22322267cc299055e2aa2676c0b900450f2e15e83ca861b0c343eb4cc385520a944e141759e42330c0ba4a2985320a945144cc780d6389a661c03f015132fe0ba8f21007e3ff265bc2bd06b91b062b585670d8132c612180c09957060c79a80690181329e02183c0939f0aa414c89ce994701940f740a396a2028c4a24c97877210f2648c2af054a2982646c1e100fe08ea644c09721651dc6308877098d7136c86946dd8c161b72632c6890fd51dc604b825a8e7f1cfc3b84c5d86da3c8262cc36b038a315612082628c9f193c328858088930e0c22444758b4a11d2627c3eb221131262ca8e2084bb169412e4c45870e428a043c5ad010d30f62c3910c9863014c892428b80ee0a2a613c44f21d1309629e90ee98370dac845481b80ae206a5ebc38517ad305e01a8f94904b017c81546e98a2a1ba23ebc033104912a62e584a887ef011c1fb4769840a1f5a3a8c3a72035017602e87688673056c3a8418582ba061216bc5a30671038e16b80e28b0b16942c24c158092382a607c52d21c1302611790348f3301cc3cc44438092110a602c54509b2155a5ffc17521fe02a25f0c36f020a1a641734bdb83c2400a5ebc53920a909760b4852b04b92f061b88fa4977f2f045df850697a70d2c19f826297a30db40b94bcb871640e25e4c125071a0c425d0cf3521ad2cf61a883410376098a53ac2850512022483649d18c56099a4bbc63108451e2e3618cd08673010412f81d0860700ac2c4878a86030c0c19c830083eb07d40c140e381c63fc242fc0511aad16160238c24810f1614043485b880e2282422c0350b2a0ed2420ccfb03f233e23fdcd811b0e07f467e462f93a20a644fb44fb82be058442d44058b96194a1a9c59f20e50ca619481da869b21045d08bbb187a330c53a834d07c23f9421d816102b60294126842506a6323430f8006869b2eec61e84051986056c0b080a514ea1c84126834d211a01340338065000e13ec64485c117a513ee0b0815b014a09347f2842506a6187c646434d998630f40b08721080a057c27d84f30c5e0d3442283a7004615543fd48459fca330c0b0815b014a09342128a75080a0d4c6448bd71862325c30fc59510bd0d3661e8fe5198605840ad80a50c3e093459e804d00ca01841a68bd28c5f330c61e8b3d1fca05840ad80a50c5e17c23fdc8450ff510165e8840500ce0ffc61e8cc6880b25dc2028cc302ba2eec39090d719460f946464977979232fa202cbc91796101461e8cbf17b6330c0ad816112ee2eea5edcbbb07c20d4c5ebc15b02c2029c21280a5049a32342c4885f000d10e602f843890bf00d442f4bcb9792330c5dd840f0b42010c21d84db07812f264208bc908122e825e4ccc30b2e2f2c8538bcb1986165c7da8bbb179200340ad816117ae09340524bd799862f24006804d0e422f4e1a98cc302b60584052825f000e32345e787550cb231225e8c84117412f3e01a85951f752f264208bbb1792330c5e58597211a17c25e5ccc310822eec59e8bc9806e2e8259ec15b02c20294574c62b014d0d361ab834d1f6d29d60ad816112ef097c052496780d63f8242fc3b31ee23eea21cc5bf0871216e0d380410045210606d8c648f2316241d9435399860d4c0fb8bbb0a0b0104282435386a62e843c88006907b165c8904791841e3192394cb7116ae19045b6430d8e520c32280c12d02a10d4e1a9850100c21e4462e80d317a11e46280806500c21e440698c648f232f2c1008bce8a0b168c12f81cc8a03)))) (q (q (ReplayFast.packedGroup 6 0xf94690512586de089288dc291148d28b614c82a5145944261a4833f05c943ee0fc820f1a2d437e0d390de974f14b41124b99974e2e62870d1291fcd382e6e681651ae134661f98ed0974f2e9c10c821d18fd2dfe68c8b7e85ab010c85241c386d6070c70582d505c5437e0d58262960714342858b02a197168c31d4e17a2523ff248bc4571c2d2456865891705322452865c2a505222472827c52d1ed202245ff4ff38b3e413c31d4fe58b3216741724fb9820e0efa7cac38506093d2e3568b26860b3fcc1824f3b926e02545864f1f933612ec4cf42d586d60b5274cc36f21f6089271fc2f513d1041e1b68107008605ba68cd0e11a32081410d8d129a33438468c82011a6d14ae295843c9c570cc40828f1e9a0f069c6834e17857638aa2b8c5670ae1380e0cd8197125134460cd8197120927b64f682a9052e29ea4f6c9c9053227b2687cfe51d79341e0d4823299f73b8c77c83ed1a7905a62d08168994f16846534c2b828a04fc6154cf980ce333e01d8080992300ec7d24c27832e248a10fc14f05b6054a109c213043e309c0ff82171a0d087e109821f0412341a613cd0b041637f2109cc27192207ec1098d06992339240fe8d36984f385c70182071a1d2e061a8834305d52dfe5bf8e391c7e087c6884b7f96fe349c1048d1c96ff082c1038e6e95eb2bd45934b73857603dc0744b69824e13542574b5f8b3a2052565c291150526de56589b696b3143c2868b0a96a30cc47ca49c781a234f24dbc9c7052e0a444db49c794460a844e345738ae6159c34d495380c201ac0dd911a929f254c14c82a9129d254e4b2829712a52cbe0cd819112a52cae102882495eb12ec58e4aeb85ce19f48848cfa95970a9414c82a913610f6e2f783da802f005c006810a955314ec089817c94c315f42b686a094ab0dfc1be89a693eb063c4b949a3825207ac18b48d393ea063c4ab48d182e61a8245dc5a70d39202e4988b2c8f5f149c6134443888607442d1843c81fb027c07e816e8ee73ee467b80d91a451dae01b8fe68d0b003c8924185846a08cc03f85f081472e140c28b2d032a063c5618f730c0a1a144bb80a3055e1c1c74c40a39ed2026404990cd01ea0dd40b990ff11a2234c4d180a316d202fc2898b5f229e1ebc3db86f51552457c40546f58a7a02d48ad4685830a2b0c7b98605181e2cb41bf818f19221dac38390b10dea2694867837502b61b341c78f5921e222ec52a8a1706c21a1237ac7070de91dae7b48093219a03d487f837502b61b3446888d3134629843b58aa9142e0e3c8af80e302fe0d7412280be8ed708fc86f876b0ee6432a561cb2d032a251a50bd0cd01ea457c87a4945835e27d20f7c1ef194601bc0a64185830a2e0a498c18f134906160c2831d165e2df4596837f06c60abc1cd87931e5e20245b04185830a2cb41578b2f1d3105c629580fd02e123ee08f913c8e331c640ca818f11f51c66498818913011a161bf8aeb16b22b0c19cc79717ad06165978b2b11a2234c0ca818f06fe25144d1833915ea1a1438c8185228a3b1238ccf8316d20dc45bf8b2b165e33e45548781159603fc85d8f49013213ac5a882e30376285c191871896a30d24655478186c60c7c3748f4b1f811a1657a8b7f16560d8c5978c9114c21a141c790f116be2e046c3883b16a21cc46de914507351a165308c9116fe2cac5978aa90e3208fc8a287811b7a2d4219ccb2b031e268c0ca894516fe2cbc36590f909c62dcc275852f1e922d7c56583391e4e3e0c5a88b690a2e106466786e9089a1a1219cc4e309d63d245658b5f21ea2dfc46988d116562cbc6488a61184a361c5548b510672455c38c8325142d0ce61a082bf067233b213ccf3b04f1458e0898ff4a08f04ac030815288830c9459641cba08e072c352844320761102168c35f05a11bd606286f51d492b0e561831f15d54586022826082e302840b8515fa1fe33b2563c1a1158e07628a2d1451595164e2c98fbaa2bb3da487f8bff1ffa43f2341c5cf0d050cf611f83650679456e3259070a2b33d9c2ff865492ef0dcc4bb4f1f89b63c7a8abc1e1065e2f228aac1bf04690bc62f582f0803b007400b80c09f033e04803847aa28f2cb48a38af6a2a707841c58f62a2a30e3c2bb857b0ca644b2349c69315ed453e5af90b316a106f60de914d80f608f254bc68b0fd51bd637a8aa90c822a5a37ac6430de9452e01b80a68cab159c32a5149857e0c528a3c31f15992e065c08bd716e5451618f8af4a1bb08d486e823aa28719f435e51418b8a160209ac38d02690b1e33e90f70d79095e1638256a27f2f2c1a88bdaa27b0afc5ed50dd80764372865d0cb16bd3fd61c286ad1fea2f5a0f8d0f5024a07c45e4513b808209f62ce81ce84f309f419d8278810b16740424e159fce0982024c0491c2944e62cc869c9c6301047185137803e004405347bd95ee2e14349c6ad16e91a3e31f87bc8ac31a4c2b0868ea26b0dfc404425b86c2096a4b3c28912ce0a12899c015001a02a2801c1c1200514961b786990a4a0892220c523088213f423f512b86da4052828d12b00760b8a80ac0ff202a42ea218c43120a242da20fc2450136107a898c59d0b320ba2648cc91147e0a9c59550af87723e02098c131215d1c6659787191ce944be2cf8634a25b06ac0d48284a2570b8c88481cc996f1b3c65b5129807e) (q (ReplayFast.packedGroup 6 0x24a6603805d19991b167b58928861f1b3c2e8830f0d8929c636785cf093b127435d49298b120fcc83b48bb80a21da663387691f4e3324652902717a9206e3688fa08feb1b3c36682dd11751f4e3688359069e172c81382830cb91f4636886cf074e45023d4c6cf0d9a1a6a3bcc5a90d9e1b343bc47a5a07e41ea3c8d13d09350ece21583b28ef311b434d474d893a1b12391c2f505fa300238cc6cd0e29127e367908a8447088c65e447198fa0fa463c422b88e21a6a111c3ef191d009e01387d30456088c0fb849e8a97136402c449f980e319c625854b18f50fde2d483f681bb063c0c4893280b3188c38c4027804e0f8406e8059080b127c6824059804e0f8406e811b00c61f4c115822303ee10143a6865f00b231342d987a50e4501661aa834f06260fbc64f8c4318ee318417a80588e9b0f843bc83ef0f4a1d323bcc355069e0c4c1f08c4d18d231f466e82f515f2199c3d48cd88e9b0d641a7828506aa0c4c64f8c4318ee318464d82f50cce09bc53b4723989a31a463e8cdd19b2325417a826f0b1240fc0ec44058446037451785cb004e0f84115811b06b20d3c1428355062633346338c4b18f6332417a83cf84de29e206ec7d301ba009a158cca507ca323a06ec14101b9075e0eb83e507d232520ebcca907de322a06ecca507d232f2063c587199501661c98adc804f08ac111822f03ee0d3c1aa8ac70cb2009c63f8c5118da016460580c7195a03743b283ff19ca0c4c3918d32818f009c11781f7158e19641158c7f04463144636805918163efc02f85bf104a11647ec8fa7103609ac17780c70906416467040dd845e088c115802718da10141d381f7158e196463f8c5100b2302c36883590a060d6c27c834f09e2069c595828519c216e413781d901ba0bd43418ce481bb338464c8cd518da13c427f85a30b4e337c671847708ba198c33b8a9c80b31b4402d8f2505e63e9c2d581d70fa23382013cac70cb208ac0fb86d118ce009c15885b3180e016c792904103b63e9c6418c8704d629c2013c1f7044608ac63380dd0fe61f2401385ab0b6601648bb402783ee2b1c63386590d9e009c158876903b641d413582ef018e0f3c2e784ab0d890f3e7df81f70cb23e9c83a82ef03b609ac35f86d109060f3c3a640c785de07dc56386591f4e3efc11580c7190e320c5958c7920ca050463e40c783ee2b1c32c8fa71f7e0d1c27c834f09e23f7c5f18cef165632e41c98fd9090604e40638bfb1e4201fc4948cfd02ca2f1a158c2231895016611183a70da21b3c0d38a2f0b02310c2d38c570fae04e45f440279e463ea479181f7044608ac5638c6701ba1fcc3e486590da2009c02f8059056209bc3a6ca7119650ac68b9839314f501661ac86cf069e09ac14281d90b920bbc51786c519161284654874d02722fc2013c223045645cc791800103ee319c06e87f50ef21fcc3e486d106b20d3c6238059179a45d413582850b9228bc6218791084a0e4c01382b101b2093481b8bb2a2eb13e41a7807f21ae036467e8bb294f701fc53d517398f2017c62050799896017c6524f23844608ac791907918952cae59583a7045e1b4436784f909e2069c2e586530b02168c33c91698aaa1b0a83ccc7b05ea33327d0c5cb0cb93c8e03f822304560d541a7831315c92cae1ff8f22958f319c117822303ee08ac3f880dd198129c62e4865c945f1b4436781a7074a16a42c047d3845e33023e8c26b0cb91d9e13785fb158d1c8e62882f506b20d3c2e5828519c209bc03f8a70880b0e9c6288c7f0da20d6428186cf06b613e41a784f106aa069c2d483fb0d06160467283130b960bd41428ce104de29c206ec6d10d9e069c39183a701ba16a42c085cb22e1037636880dd188231dc2d98fc30fa6320c32f840481bb0e9c36886cf034e03742c085ab0b9628bc7d08c9a81bb168c2d380dd0b66314c62b86690fa1037606e907919d51c8e8b8917322ee45d41358c7b22d2329459587670e463f642418c8f00be16243e987850cbe1ecc66651778b6216cc62351758abe197c0625169988e45a462151738da21b3c0d383a50b5216042d585c9189645cc63d8ccd0e7a32928b9d079197a410c66551719f423322194c20500be0ca27ddc2511f7545be00a83c4a2db015c102826d065145ae032803b044602028b4c58907ca4042194c5b306513d761c781831eba3cd2597c18321ad234e59788d29c630b74718516785de11628b2c46113b5457e0fd8e449fb316fc7ec4b4d85963b6252cca590c222d32837c54321113b160038f1705963b1282ac2b9065a41ba80dc31f0735186e2e283d6883b186c20e47c38dd21a343e1417d871205f2693cd2707e60fb473b4c6b8a4e31aa646c70920a9313e1978c8c955300a4627438387062aa247dc32f11f53e6e198901a980b0e1c7cd44a98a3630121abc07109510d161ab834d0c0a0d14133515b8052001a53ad12d14e91e3e1c2878e816f0e2405b50eb871643aa537c38514dd34ce24f8d328db70da436d491781ee245a8abcd2303fa38f216ac59b05a9453e73c8d2307ce3a0a8a2c5a5078144f623682e6a253351c0678db09d63341c2fa4da9819203440668cf69a6701c41614ca78ba6160221dc43b194d0ef60b384ac849309241de4d319a620f946994d279cfa0f9c7434d219d620f9c75b49c7938e36a268fcd271a3e) (ReplayFast.packedGroup 6 0x14142d18c67043a086c1028ba318f6312c01d81f30ed201c4666810917e5017666280131982017466486610bf600cc647801b199616242d8839f009a319c33b821d043608145d18c7b189607cc666867b0c2a021a02eccc50066323c0098cc10b1216c4026802718ce087410d82050cd22e8c63d8c4b03e61734666830700ba301a00dcc67043a086c5d18fad18f5004e01980270b3a319c0098fdd0f52383c3fa8c7b043208045d18c4b08123d6a009c3ad0b3a004c63380270a0a2ef40668bd50da21b343198675078e1b3c27c84ff034e006c2e38581039e331c08b8ccd2216301a0e7ccd110d6319a00dcccb075a1674009873b19921b4436686330cea33446338605191e00cc0268359069e13c427f8c4b050a09bc1008c7b1f462fcc23f846315422a3c44586ed0765004e2ce8c8f00660eb402680270da20d64367834f09e213fc0d38cc50f4633242db85fb002616042e185c7199a312c00d8bbd2276319c142826f040608045d18c7b0b223eb47d18bd519962fcc23f84451525006e0d0858d073e10ac017879b1f7e1fa47ec86a916a9004e01380131c521e8c6478033075a0d641a384f109fe099c00d8c7b1f4638c45f9847f1996118c464401b98ce009c2ce8013039e006c1ac834f043208045d18c4b0b220a2488147a3998a167401386d106b21b3c1a381a70b8216040098e290f4619cc633826719a21f64435d11318f51f66647802709e21b3427f8fa31c622fcc23f8ccb08c61b5446547a38da2445239dc6d10d9a19bc31946538da20d641a78653018a173414146c58b9a19722c8c03b09e23d247f34109858a355a019cc8f0d8a16742c8858d021200cc07583ad009a009c0d387d90f52116c70783b50f361e8c7df873b10d62e8c2048141102a24a2435c05300e91f6607586d10d9e13c436684ff08fe332c501846314122844438860b0b02179450646c58b22042407583ad009a009c27886cd09fe1b142d3847f198216c466584631422281c30587d88d8b33042d885910212013436786cd18ce19a4362459182120eb402680270da21b3c36681a7198a168c319865f0b2233042d886c58fb2116c231869b1995164636886cf10ee280a1d9c6d10d9e1b340d3859d0b02170c2f286331e1d04260138bf31fba13fc27883b308ee01141d6804d06aa069c6658591198216747d1827d10f2042466286c508562ef46338147174603448708bd48d8b1b4436786cd13f6282c43784d70daa160466885e50e2516460138bf31fba13fc27883b308ee0eb4633845b0d8a33142d880271fba332c2c8804d0cd217743f987c920ee051c5d146c5804e3f74665804d16562e8c3628f8a87672fcc1d98ba310d62ef406b8c6690f3167401386d10d9a25bc319486b804e3f746658591075a013436883590d9e0d3c36681a70a0a3314633886b0b3a280c4fe88790b02171c2e08c4b050a332413789d293fb1b4436786d519a21c6443bc5e510ed21ae1e3839f0d9a330420785b10cd227f44358a0513f6177434486071e550ece5f980271fba332c0a38cbd08ba283a017c02f07652cae0138fdd1996164402686d10d9a14142d18633177a1da432f802f12de33042d885dd0fe61f248268147197925be63d8c670cea25bc668487790ee16024f2c4f9069e04e459749d193a2310410d8c3e93a308241028c5e8c8f191c320887318ca28324b7c39513ed253e36785d106121af246ec4f9069e2cba02ed05700b9081e18982071f791f4e02f87848ed301147cf46158fe623743f545d7840e41ea2a5c26f139111c65d183e7191d01360268a76875b009c28184f1087e141421e420b994a075e5d183eb19790726013850309e2072460a843e83930d641a389d0818f2e8c1f68ca4809b009c0638049007609f4026818785623302063c04d03ae0ac4063834f0392018403284f900c6061c01386cf068e13c436683550416052c0a3859d05ce3d242a5869a83af319c0e48065189601845ea85d7004e072451783ad069e0d640308065050613e4031835504da301c30a844519921704105847103ad18564e582a914fd175e0268ca488e3061c18e820905e60c444a880b313c9075e1a3835503ae052c0a38c7720860b9a0ebc04d07c213c427f81d708e2126c7d6912284170d3c1ac828309f2061c5ec8c6d181605ec4a741c987c2009c66740c7991e32f41f18ca480e3009c1ac83470392073c2d18266809b0f840268ba3004e33e2026cb2b009a0f841fa8071018e087410585d72096310a2ebc1a70b522a7461f40c7834e323c2d48a2f153a172c6258cc9145e16ac06385db0acb199c63340c780a21fc432c80c688db17ec3308614818f0f1c3b44071809a0e9c1f086d10a060d6c27c84f1034e160c2eb8a9d0d06312c6478027069e0d54024849b018e0b74236831318fa38fc66e404d96560fcc02683e107de2e8c0d386cf0da20e9c2c085ab153a32f40a0814702961f7c6338c4b180e2fcc63d8483040a25ba026cb2b07de0fcc1f085a70b46159c2c4839d05da38b4026807100e6019c5c98b97174a2ea45d68b910b661f4c5d585fb04ea077c5388bae83bf068433d82fd0aca07740ef4b2b99822b1e0d3859d0fa11d3636785cf0e990b0e27f900d082a046c161901f21ad2a7636886cf074e329a013c02714ef29dc5d14a7ba2e2319a53bc0db18cd))) (q (ReplayFast.packedGroup 6 0x886433818f1159076628f86cd07520eac0ec40b7883202da0ecc15d03b106960d28e84843b150c25742078b1e3eea100c51f0a86154a0f9c251179d07662a28506839f0e3c87841cd89d63c820e4c5b91e49071e1f990d2838b0e3c0c1400382ca000a0d2ce9d092237820d1c58b0bb90466208838b220504264e38d8d019e3492038cd271a3d014e34c9054809b146c2aa40498bfe19543194027806a0ed2002c1a709fe13e436786d1004e013400283a5182a16a40248a2f058a014c65e810918f6068c22d8fcf18ce0694660821b0232174c7ea85d1194a33246868ccd095a199c0384119874a1b44281835b09f213c462581c5096a1a0c5d1811919990716625821b194a41e439e84c3199a172466441a5800a319c0848c7b00a632f4517804d158e170c2e38ca5199a2e1c62541a380a632f40028a2f009a068c6608ac70b86171c0d241a380a632f40028a2f009a068c66485cb0b9a17240d2cca520f2120466641a380a632f40848c7b004e001402482c5009a18fc633821b14f61fdc7ce8f8d0656132c1ca85490f1504260298cbd004e001402482c5145e16a460a804d09e213fc16e8769199611ec5f98fcf08c2068c6608587021234340d28c668213172c2e685c9194a41e40848ccc834b2db45078667040a33242e68c4a8347014c65e8027000a012416e8ccb0b521da45f9846109e213fc23d849b145e17042f28729199101762358c0080a701740298cc080bb0174013800500920d1c1aa84030e821e42029c1a31996161c02941a38ef20012029c5d500ba31ec0028a2f0b56009c02485a9182a01341a386cd06aa1a1c17383f708de32947e78fc5073e2e8c5cc8c6700a6177c3f987f11f7e3f6c0d18cc90b9a172462587d31999068e2ea863f0cce343450d8647143901760028a2f0b56009c02485a9074a013436886cf05ba01747ea81a3199633242c381a50aca17620d2c027000a012416e8ccb034628bc02e85d1199a161c33d85a9058a1fcc406869108b63f1453b41a3800a28bc02e85c7198101760028a2f004e3054026835909f20d3c0d18cc10b82100c14280ed0bee01740e441a38346009c0028ccd00920b746658c4b18ce01342c38205204a1fc432c90410286301a0d1c027000a012416e8005145e17242e185cf009a319c6528ccb1896330466485870785045e6598cef09123362084c67b20ca3f8c34840cd8d5a2882043c4f909e245a202ec09d00b901c62448a1280bb32ac86b403382822cba00dc45d169d004e63c834f06aa170c2e38cb9040e311a002c013009a009c36883590a061b3c1ad84f9069e13c436681a7075a329464783a7158e33040198005198a168c3198619153a1a0c63385ab0b96312c1428ccd199208141378fc313aa27243f883d30cb2273435681d8800b00cc1268c8f002632945638cc10b120e741d3804d004e1b44281835b09f213c40d3860500e2332c00d8c7b000a33242fd86610b5a021c3f987f107a2184c6338677043621cc3f4867b0d1633344ee81c50d0500160098ca5158e33040e68033034e1b3c3688013194a0e9c2e58581038a2b1c660801b18f60334038804d004e157c3f987f118ce00142d98c4b0f3a00be0698bd4800b332c64787c90fae2fcc6608589073a13c436684ff005e017465e8477209a117400283b11422276c3038a96805f31ec6608ccb191e16241ce86cd199a19ec0178725189606843c282f50fd23db430389ea805f0d3c1aa8313062a01cc09c82c28037004c6528ac7198201c46658033049a323c2c48b8f009a009c363801b18961c94039822105de0c246038ccd0cf616bc0178cc90f3a319c5ea86690bb21fc440986b3090612343d58cbd07fe03445d1402f8b5e19ec2c4839d0bf6198404386af0fe61fc437886ef07a21f243f5881308da184c0d18005034a1acc21384290dae40a41da401b802632945638cc100e2332c3028033049a323c2c4839d009a13c427f81a10b6604240e38117003633242fd8661010e1fcc1e887eb0c2619ec3448ccd14e219dc23b8b6c80372b1c6608589074e013427c81a700361fcc3e4802f177a319c334916d17aa01b4044881b00463d747e4401b8b66006a0e6c66918cd045e0848ac7198216cc2c4804d17e61f5c3e487f30bb2021c32f882f199104265638cc10b6606842c4839d074e013401386d10a061b3c1ad84f909e2069c34187690b0233345f985cb0cf61f5c7948cc880e3004c6528ac719820e9c647804d004e1b4428186cf06b613e427881a70b4e3f7454e86830b022fcc2d585cb199219843fa8ccd189616241a7835518f60c4c10482f50f4a278c05e8ba307fe32f2019c3ad00662ef408480711989042636886cd219501c6647842b14a2094c6334033802632945638cc1191e0eb402680270a0a01043528cc5039a0b142d38ccb00e20b6c5f984630fae00cc3cf880f0ac2182c3068a5080e3004c6528ac71982009c02081cd0b4e332c2b38505198a323c2c4839d075a0134366810900e2287c3678117093a333208bcc3d0cf616bc3f88117137621a430387e8822f1824308886d0fd101c66658c8f09e21b3427f8cbd08ee117450389bf0c22284202ec6cf093900ce2c487d7061a1f242b18c288037319c33485d8802700cc64780131982006c665807100b9042663d80cd8436319a038c04d004e) (q (ReplayFast.packedGroup 6 0x1c5c127859b007a1364852424f99a2012438c8255049e170c2e382cc849f0764668804904aa0d3c1a387190cea13c4281843d0ce60ac4367800506b2098c36883550b0217ac167831100ca440c1449037049e28d2167c1d90d9e1b4433a82b10b0217ac24f907f059b07641ac834f0ce60a1433a8005068e098c36786d105620b3c2c085e705990b3e3398359069e0a1400283470cea098c2f582cd98ce11c424d42b1800a0d641a3826307f221f212ac6cf0d9a0b1489c8253028e021a129c00504a6307c61b82cd17cd094e64282cb059e2fb2127c00504a630745da825518dd08de0028c3905922fea111c2cb157907ce3f285a505c61a720d1c4ad167d045e5d183f5197901266338cd109f213c4024814b22d10126024811719a20014111824f03e6001c66080c70422068c3f9875708e600a45d141a38422331465286690b62068a0f9c24f03e61b4436685a10e4218d431d86711982076424d865f000a1b3c063821110fe29344dc8a490c2e08dc2d581e5034628943f9864b0eae3ccc5e2424f800a0fe43908007049e2ef2111c1170092088c15883f988523312158c223078e00146608007198a2e8c108858b005219a4158847284a700141fc825318650fe6128824f17850ac63aa87570cb21fcc45d84610b5e176a111c7211746035c5de41f3800a0d641a382610e42100a024c11719820fe466880050da21b340038c8f0b2a08440248cc90b5a199c15882231f8610443f984250c76167c0f98cca8447088c64742b1800a001c1088c8f006a093423987570fe6088c7e14049991e001400386d10d9a19c41588ba307e60124126863922b244bc212826b1996305c3cd87c90cb21fcc42f843e80930fcc3388005000e00d436886cd0c3e11cc21287550eae012431986590fe609ac2cf885f199610fe61e8460856310fc368834f0d9a031423b856f22023d9c3199027049a1094158861e887f00141ac8503068e13c4366843f223111de23b865303b200dc1aa84ff011230aa23bc0610ca5111627c834f00650fe66478cc5088a0fe42d785b308c333344a78c4a888b045c66043f987f2088e11183f302962e8a1fcc0050616001a1e7c45b0c790c2e334858d006a094471241f388c22d1a08bc1d919a2001436883590d9e0d1c08b81a90b8e089c2c085f7107a40cc2cd867304c60c2c6338c8f03b213c4281843d0d9e1b440d485810b06253c6628ccb199a19ec6648005000e067c1ce85fb0b6a1fa43fe87550c9a07cc5de820f206e2e8a129c25317610c2e63381170b8e089c66885f706b219cc1a78289000a0d1c41e8263136d045e66886d106b20d3c08b830b0b8a409c3398fb6861717141e78481107a40cc63383f911420d641a78285000a0d1c1318c8f19920c2c65e83f117450c2e24e844504a20c2c2a58c52888b13fc2788477000a3064222826f151d127627f84f108ee26e4525830b088912061e7800506b20d1c27c834f09e21b3424e828504c6319c6648005000e312c662825104de198c515887b09010f3e1ac834f14e20a146338355069e0ff418d8c4b09860f3c66644c387fa301a1e7ccc905fa0f3a240c5eb0fa111c61aa834f0636312c0fc848108e20bf4666447183f230442388c0c890327144da826f0995045e08b814b14ed0c2e0fc820f172d045e66886d1090233441858ca5096a08c43668359069e0a1408b871483af075c2618aa30c822a9a261c64b0c8a2dda0ebcb5d152a190c5ad411783b213fc27c84ad0da21b3c2f385eb03ae160445988b5116222243258116896b13fc27c84ad000a0d641a3834f0bee19cc33a828504c6319c62584b50986132c13789c913960f244e644cb800a30d41288ce8898700140fc8006896b001425a81f9185e30d461c848904de289a25ac9bd13720f244e0449d8cea155438944818ce64452238c26f04a226c2185c4f909fe127c240830b095e32940ec8481093e0c2c17785c30da21b3c46e849d189611643b18757096a08c423886c30b3613342c08011214912d641e8f7d18ce126c64781f319891276633849b03f2312a24dc005000d1206367847f8b861aea230c0350f921d5c013868d037108ae00286cf068e1b341aa8599045644e2213c23513d10e9622784cd08ed0b0e0ec84fb1775099e07f90a884430e34092832d0eb507662ba857d0586056c1d2847f04ce134c29090d114c21aec11087b90a8a07642138f4f08c233ca23fc8d9033622b223dc29d070e41aa182c2b5060911be6c98e4304ea3a8a1d4c7a10752083410881f91c910ea61d481fb21310a8e15184f688db052c09f84b288c323ac44c868d119111160028c2f1842117461b4429800a001c1288c6688070d642014427913e23c435688ce876b001c87d9156875737f470382031a150ea671c81ff1cdd0e961d28101219a0ed2115c22b05c508167098e35040a38121d2c3a5075604041d444118b1200d41088f428807001413143ff800a0d641a3826287ef0fb469c43d18c4e3dca1e1c0b520e10ed62b6857d0d3a2f4434d43b38a5a0dd47b983ad88460eb21d8c373100d0eb63148bfe874f0e9c6908d3682ef0dd40bb43a98a4e11fa1d3cd3107da0fcc75643958e36028a1adc36321410cae1b38f530dd10c362a38b6886132cf460d43078dee0b9e7d5854c84cf099c29082c3915a065442642679fda) (ReplayFast.packedGroup 6 0x25dc89b42f1831e062441f42e588323f2a144c15b0d9a0dd47ac40a98022007c0528d8501510a0e45480d78e1a239a064c0c91b5233fc06b8d4e810f0a240438282859f0a2489680c6859b00141ac840304c20ac633880bc84ab005400680a684a70e3c3d84247848e1072099c38f026508de1478fc0845b16647bc40b782b202da099c5450f6204cc0c1422b9f0e19ec3aa88130d65088e17b82f31c85086e6f282f51ba9086603e80790045082e1018fa683e7022401f813283d3147c2a283751e42345487f87b10306022409940278b2a117c01341e58b2a009435a802683b301b47c440098a8600220dbc04308760f042d282248347180404683c48267076479b411783b23a6205fc1d9017d03860ec8a16818f076467640bd83b229d2043c1d9221d01d60ec8bc080df076430c405d83b2193a027c1d9026501260ec8616806707647d7402f83b21602011c1d90045004e1168b5e800301240098001005e00cc0278405009e0d3c1aa83110e9a33346258723069e0d5418889d10baa0014213404f800a0d541a380c70baa061c82182e513a208d44ef814704a500ce01780130baa012400282350092004c115802f805e00cc0178445000100be0178cd10026000402e85d52096061c38c86c3007a013c36886c480bb004c82580c6805f004c825802f018e00bc019c0130baa0124002823d1732280a017ccd10002004c27c834f006617548258187007a1c64361802f0502013e33b84d9105500be0178c66805b14543e14029807a0efa000c05d0092001436783470d9a0d540f982551692000408b801300920014367834709f20d3c1aa84ff05ca2af4129904b0f1a12b459f802d062a00a2016c5d502722e62014cae50d5a0c846434001822e412c00040258052013c03a4001822e00b400084ff0a06001427c84f10fba009412a806f0d4e068a037c117000213fc00284f90d9e1e3461c4025800a120c244848b18720c3c5fe400183b20124009811700ba09540d480050da21b3c1a384f906aa13fc2c5806f0b4a1f942c082e30b5617442ef84ad0fe61d5c00089d9157e2aec0dc81e900622acc3568bfa80030764009858b0092045c12a86cf0da206a402e806f0b4a16042d585df0fee3e343f88fbf0fe61d5c366800506aa0d1c3f282e30d46116c27f84f90ba212b4343802d010e02f48328489000227fc5a18b41004a130423981e50a1e1b6c54888211e5e301205ecc7905922fc2043c237190d01be0ec80130b16012408b802d00ba09540d481d3000a1b44367834709f20d5427f82e500de16842c085ab0ba2177c25687f1167e280c5a48abd1f7e14e40f4808708d62b942448385060901be0028355068e0124172825500de32041118cea80df076402480130b16045c016805d04aa06a427c834f0416021c12985b12022011c3f987f10ff21d5c7df8739036e11ac10c8bb7180201bc07080bd004508661658aa9182604e45d6420b800a0d541a3804905ca095455e402d80ba09540098049000a140c27c84f109fe30bc63e858b042a0b3465490110fe61d5c1ef8bf50fca336c1058f87036a00b45df87210431017612a81170026012402e8c95209600146178c7d042a162c36786cd1952312480882c504161fcc3e48757004e2f3c22d86a30b3e086666b825118d101760ec8255022e06a4009804909f20d3c166821b0b16017463b8c8b042a16c480887f30fe21fe43ab8fbf0e720f7c2358aa917de300c5ce803900de03840118c611e662ee405ec0891741017610c8c7900ba084462f405d8b62162c1819011017a2e6c3f88bed02723efc02e42198b161b3c27c84ff042a40b415882cf060632d417880350b161b3c36687c90eae009c5e781b908b60b14351859f043232ba167c58b0d9a2e7c5d68c4920220b143f987c9079e009a158c21505620b3a178c7f3221a1e3465c42cf8e5627945f842b1842a1cac816858b0d9e13c436684ff1892404416287f30f92009c22d89e517f20834351859f0561086e002850309f213c427f8c210fba001460e85b10b12001460f821b20220c0c05e87f1172a2f9c7df846b02722ff2166d04b022d0ac65fb8beb17f616bc18542558026045c65e83e92096329210cc25118c5045e0098219022e004c2ea8049000a086411c822b93a2280a10cc049000a004c2ea82350456095409c89d10cbe08641588c7b0726307461f8beb0b1616cc47a83de856300141aa834705c60d3c27886cd09fe27844eb8313041a094a10cc347000a0d5402482e3056208644eb42b1868e00141aa82e318f60c7c4ef4255869e00142ea823513a213e41aa83110306095463d8c4b05e6301a12ac4f909e227844a881930aaa279a10cc21904a5093e82984ae84571c6466842198d9e13c436684ff0d3a18f42d28478841b18f48038478841731f41658cda810f32d41658c78802733040248cd1000a1b4436786cd010e004c89c87190cea0834633820b0432001c63d82cb199508660028359068e098c1fc89b2841b076468382f0841700141058b9b041a2e52105c005041e086460f401383b2001436886cf068e0d541728fe50456093c3e885810b8e004c11985f68027171c2e1820b0bce12d40098b9e849f15dc7584087998201246688005068e0d5412782e50456021a127ccd11982093c0a08086849f334404386cd19a2))))) (q (q (q (ReplayFast.packedGroup 6 0x14e426c88c70a26055c3dc886502b2062c358884b0f7e43442328467112e03ac34690cd11d1055e46388cd0a721b2c019839d07460e7c1d086bf113a1ab424987c70f82195c2338157193a03ac425881f0f590a7e14f88ef0e0e0df41ac42fb8d0e0c3a14fc19505f6213c1bf8707053e210a17dc2fb10ca07a41bb82830dfa23bc1acc29f117d0bee474839d07420bea19dc4d10722156c18cc51f0e290bee1b185170c161c2c17d431586fe1c1c14f403389ba00ca14fc8090f760a7a17dc42d0db900ce01982fb032a22aa17ec2991f810bee432848710950a7e29e839f0742190422342838a8a14842ac403391de00cc0ff87110dfa0e241d088bf01662384111c64120bd08667d8842e840b026c0508067003d00ce45584dd0ab607e437e88e90d9213740ac83a3074200cc358882120ce1a1c10288c70dd2225c8688202840b013427a901d0407062c42541f98a7e150446041f385e63942019c8e90a32145c28a884b116e231c0199012837f06fc2f5823c83cb44840d6870d0e122e320d6d121166e1c0459c41a984820d0415f82631eae010400f40338772136c291810118d607e42f1845308a200cc04d80c70bca10520d3c3750a5a4572078c51f044900ae5668b6b0d1a2e0a012c5bf0b2a00ac0f280250e6e1cd43e487570cb23efc60b8bcf0372116441291111862144c1b2823f056a0bec078413386ea413a08bc23f0522112a070c291047e322439f820481bf0bf42488e50802300440f940c78022086205fc011026502a60088116814b004405f407580220382037c011018d0176008806e809f004402e40498022013a019c011009100be0088074804f004423a4023802200ca010c011005d007e00880228033421418c4011804e1bf445480210352088c0d381ad075207dc00880190afe007c0549139040602947038e391ce2374c6e880810812037c73383e11cda16fc22e88450f363efc2358ddb027211f418a420391520eac11141ad835a02a645483850152433c7c18282815302a41c241ad835a22a20fccc9709fa42ba0d6c1a7035206b41da8222835b007c11181f7066604fc0a280270aee06a42bf81ad0e2e0e142908f21067e0c6c86386ba8043088c14f8020804f007c01340d79082080c1078d7e804f009c111835900420a7c454402781ae009c11181a9034e05141ac8d0881af088c19d81a90446069c1d481f70aee15bc06b81ff0be9037e11181a9034e382471d81fb1cd1009e1ac8dc5044606a40d38d09067607e47228e1303ee15dc2b785f520fa0f8420484011d023a7c74580270b7e1e6c7df846b027e379a018c03101bd088e454819b044621d420188d50a42107419f8f21084e10a60a48486884f06a40d38233028e121a20ec5450352069c0c18fed01e6050411942238446218a202c521218d0fe62a2901884f708fc13d43cf9dba3c241f98d4887570c9444a435986b222a2188c50f0e861ba2141c56f0afe02a407f869b079d02a61b680ff015242ea06bc28301ae228a052c1a9034e0eac0528310877b06fc62a43ad8e4a0ef21d2c52904490aae1bf880905561e5a1c8c4d1204107360e6818286a71b7c1a943698af218da078c44d0a6e106433240df81be03c2194c61108610c3e1ba8ba6861727dc144c91103162562105c15d18b10146028820a8013133400441e9851207a2181c51b07490bc6383913480a70dbc02942cd8b3240220bec54102f9068e21b81a284e709d413942118a721e3a0e1c103038508161b4877083572f447dc41878662400a010c01f040a2204108802106e2100a010c30b21be1814010888f110e063c0cd8853111a1ee47c1852121a22214790888301d60c3c18140218356069c18590df0c0a0d34315865f0aee15bc0d48011003200847c183c105e20fe41c790f11eb20a147bf82cd1876316c650873b030e32ec2ca832919cd0bc686f860506163e0c111856f0afe14848688f210d3a0c5407588e705e20e2c1c7885710aa2164181c3910db2209c375842285e3437c302834d002200847ac82cd19e9088e0c788a8842308144408303042245441784211870a221a102c299115107fe26e855a83f306a410281f91c8a07fc75041f983f2084473140a58352069c1d581f9041e344a00fc01f080a100c7b4841d0dfa029411183750a5a0eb220ec8a908060a2420283f903360e3c1c690cf1122223444d88db06be0a6418f8fc10f263cbc20e4423863e0ad416840a59ee6029220ec8b9180a2232111c6fd0146107411188a4883b1c3c38288ae880b007c28f840306ea101484b871108462ffa202c40306ea147c20e82250c0a22a4202828906ee237c47682af216222f220ec56f0afe4344468441189a640e2178c2f110c51016476870711bd100e1c288a887f30fe442c819b10b90fe60c8818f11450d661ac88ec879f06b40d38ffa870b065442443598e06239a1aac51b09b23fb21a3c51d1fd909c613a82711c79088e38488e481af035c46a41778a5a05da10dc3470446086c6ed422385fa088c71c43479ce6088c6f2433b8352069c709915f1ce90c56473830f112908160d481a704090c4668e81fd1c710c3e34688c4861700440d581a7003e2ba486f425b905220b43b7873104b60cec1cd4305821a3fd2181c57b0ade3c9c1b8863321bd0b960ac853f05c90296008801f014a) (q (ReplayFast.packedGroup 6 0x11fa24dc999016a25b2249c03d2289121e2b38c22890304547fb84b288ff02cc54d44778bd64552239c0b501622652238c3f507de34e2222cb390e0a2cca0d0c1a1088a25f20d0c0b3016a2592005c1a100b6002a235c5cf0b86104a233c2a90c5d11962e284b288c3142c49f4335866a26aa223c50f0a2224d2222c0b114fd0e160938547070a407a04acb09012a24ca21fc03d0f9910de01e8047029d10c61b88f2087f304ac09083f8885f18747e6830e883b0abc14c8aac88132ae459b868d16390fe60d98f68879f0f3c3d743f789da38ba1e7d09f1c4d071e87381c707ee3b2a1bbc37f070e29ba0d6c12b035906ce04c81b286d304ac2578067029d0d8e607830f0c521c6a097c547071e3cd40c1812f00dd03be26a80ee866b266c3468974835b048400f41ab935a1c044d541a3824203d40a8416f89aa007c0638d828027004c04fc19b009306444c140138a8e3fac1b88013071e090479a81830172012404f916102dd03ee036801e802743cc878834b0692049c7f5839d06e2151c0cd836300260da41ce85470a92102400990f321f202bc878834b073a151c2a4833506ee068c31e8b1d15ba2ae44fb8b370d1a0c847644013a1e20d2407e90f3024e0e74793837121f2151c2a4833301f6433c7a480ff21760d1c0d6871709da026426a814b003e06ac03684b7223e0bac28280130cf20f3c0568aff13da3fe21b1c19b0a9210741988363034606b41fc43638e2e0d8c38d43f983360fe220ec54904ce0fe4204c6fd034607921fccf2716722c24544842d162d0cd6793871b03462ce45998b0915120cd459b437786c61c5a1b4c0fb01fe42ec1a3814d05c6135464843639e4e0dc40ae86290a5a3da4187877f04c602642d383c520d1068e0ae852d1ed23dcc60781a30c5a41a2133c37104cd09e63258279180909a6160847e81c7038c134830f067b15ac1b441d788ee11ac23281df1ed20d8c04d81d703c71c441d941d783be119419e81e903c6075c0628e9286c7077c232833d03d2078c86683f90266075c06287e71b1e04e40678d28867b11ac0ef846503d2425c06281d708e23a4a19bcd731ace118c6a941e9871e07a2169cc0f061e19c40d342578eda0d7c1bd823f04ae0cf20d9c09f003d06c60d881b3066d0ade322907083bf2de41bb81df090e2c9a0f1c41d086d077e5938467085e10241bb852121a202fc1b88f271f0600bc1ec8f21087e18f4239809301d62c9c1b182a903be111c8338821104e20a479787b70dd61c7c06d818f072625c44c889a112aa262c7b282d3084614f420c90b30df210c40f18077056e163c2228d1a885f10bc1bb440988122c9c230818f133910262048480890f0a9452f4481964e066c0ca8940886f289c14c8a3c885f10bc593440986ee10241528b268813102452f8091871e09041b880fd039a086403780a501223cd20e6c11d01ea0732204c377085e0ddc20e8b23150628f47938b051652102421b447188e22a0c1578aa288e30a6414e8b2486030c0441a42d18efa0b421bbc37716f1114e26e90aa86ef2c9c0ca8b2708ca11c40ef87b908a6250c3dc852121a23fb426c837688ef11c4593437795922d9c1bb8af088eb0cfc67e44738a2a145c5a54471831e267a235cb2708cf06544a1443f887e2b22232cb7508c3066c59340fd86e203f221fc68d16cd0cde19b843e88b706444cf445386fe0de457944518d9e3e62225c1bb1e59111e1bf837d134102fe29080be83bf1c0c5bd40338066077a222c0330ecd10fe01986e2887b00cc3f443378066180a19ac6430c160a743c4866d066e0cd479c4437885a2c42218c6490de616ec223441f80de107a217c299154910b637a87bb1809109e2998b5c883b0a9456544098e021c345944253871e094c0c1811d00dd06a602e81a8879711541e544038e3a028a1dcc07b11f601dc00f43ab8efa108a194c74b092d0c562e183a10be509761ba832904ba0c540bb43a382563da4050c09b0142007a1d0c5990b2e0c3a1cec173067e43c21bbc31f06550d1e044814f1e8e00dc00f4329808e1f94415830e862b10ec18740fb88ae04bc07d8804853f02940bf4219871e01bc0bf42038f821f8c2a640338066235c0cd88aa83f30dd429681b702ee011c2c283c10b420c3a0c5c543215500ce4558033116e080c2a281f90a3a062c80b88e88317086447784d90972231c0ca87030a2a062c4258dbd112d08660198203068e22da0fcc8e1117e0c54477415787ae3e242b3800d02d500ce14f88e10066055c84a403386ee00cc47781f9098e3e0c04988e9073a1c0c10c832910a1086628b86cb073a0e8c1d081590a8208621cfd0f3024e41242278385895e173c17640bf86e20f6404c8f21013e02fa1acc51f06b100ce019837782ae3fb429081951095062e1ce83a30dd21a347e340338316231c01981f90a42431c86b84bd1199080e0c7886483f3080c432418b91de1b2c14f81f9118621842a083770316211a1bbc39d0a260e8c1d081590d621efc23380eb08ca148462e90cd11261a3447141f9918e144c47786cb02ae0e741d183a110ca05642a086b10f7e208423380eb040614840fc88e90e061ba462e889686b31c442ab41f982b200cc1ce83a307421c441ba8c0f0d0e09742328c930f7e07e4358415791de134c36584b9084a0e741d183a1119a) (ReplayFast.packedGroup 6 0x3da403a837501d603d40ba8469048a1a1c1ae8c0f061e0ac407140a983362ce2043c32f21b101be18f833880a716444a6404b809614247a4819b0a1a1444495806f009614247a4819b0a92014a037c04b0a123d2423040538b02111a025c04b1e9213ac5e890cf058a027c183838f21e2014c079806f03362bd2037c5490e2e3c0a029c1930096433c5e882c5013e0c1c6de90bb1e9213ac1c78f351ffa014c083903721e2152489980ff06da40542bd849d0ae640c426f8f7f2262103a029c33120563e6c29985eb2061012e1628623060e0e3c878804b09c60ae487a8221065a34bc09284f501722f2407b81ed04fe0a04074404b8a92012c38b84f9058a188c183838f21e2075c35f85ac80970b1431183070a920dbc0258087065a0494029806e810f064c02580a9058a188c183838f21e2021c0eb40a9858a188c183838f21e2075c25c8387097e041471086990ec21494701847d0ce230541dd8b81059d021e27c853105ce066c613406f871e43c40bf80b9017603dc0a8814d09be414415d80c680970b143118307071e064c19880a90156012c71086990a4a2f847cd862100de021a025c2c5060e02a42a4826f024604740658331017201bc07b81c100f614cc1ed804a832706441628199060e064c31185af090614c48678bd11e3e16c20ccc5490e3606648678bd11e9236f42758639013e0e3c87884e3084e1afc78c8f110336148c59d8af5161a10d427b45b1833626142d8895a8333188c1c790f10332138c15c90f504420cb4697812509ea02e43d98bc901ee07b413f80e981d206ae0a68fd3059e00ec174419989f2188c1c790f103ae152438d86bf035634440cc8eab05523fa227cc197033624da0d5c623071e43c435f81d70a921c6c27c81ab0b5b066478c44f983ae0e1c25f8e2b1c05066627c81990b2109be198838f21e205fc05c80bb01ee16b40a841ab84de06aa180c30117ad09be0cb894d127a249c320826e8b6310d4584452b86da0cc42958005185914ae198836d057223ec2958d2f2056007a2d6c4df00fe0532299c1c1229913de27b8a528087010c84f452b82c214ca294c52b0982411224ec0b9017616b21c3c1d715ea06541c344278a6a109a123cdf509223b8a054c36f0c4e43bc29486970d2a013c12386770bce02a2073c52d01ce0c3a22dc49d095d06ae0cb894a8327064c183845a832716dc0c883070b62004c0c981ab0b7a16fc216895c8b7f064c18385b10356431400981ab0b7a30944cb45bd935e43144b145b1a19e16c22dbc1910b6d16ee148900e8b6f0c1c4c78dbd0b63065c47e45af9b7a188a0c9c30712d6064c54445ad81ee0552173c2e717ad0c1e0cd83071511168e419829390460a4c56045a18d5a2ad2183c30703362ae22cac06b21d910863258420860f066c0cb830689f31a9c1108522870f12ec49f43078a920c1c0f290cf12650c1e4998b3901fe317427584e3219e36f45ac836d02e614d41c384f900262bd4291830689f303fc62e84eb09c6433c6de836d02e642ec29a8b590afa43cc0eb8af50a9a1f843f18f2f10462f5c27c8ad68b231ab4493426f8d5a09ba2c7c645163516363848ad28b030dbc2c04585a1022d922c0c6990ec243bc38d457f806e402a230c51108c115f63428ffc8af736f470b90ba8a83150408986ad1f2915e608f91488aef11c469e4575868220622b7c34101d111c6238855e874f34fc67d83e91a750afe4af856f12e5084e10983a684230d9411f821081f30afc07c909a874f0e9c500456f835e255a2b6c441159901061ba852d217201022b5c38521e5021e1a882bd010d0846325821083e30e340f845638c421a8213bc32d0ac509ce139827686730dfc19c429b8c860a6c7524565805643522b1c2b9225511062208a1881ef03dc081801e8ac314b47a490b51ee6408c6074559847e0a3c7a044e5a14e42da111c419044513861a1824502e911ee2ac83d686e711ec27084e4844b0dcc31685990449157e7698ef907e234fa2acc1d90b96412c143454b882a1714206453f95b20f2456a453d951a074486d4533848a0aaa291cf4b15b914663f085179e5e2a2459c8c05162d143e5eb8978884f14c4213450592d6192c4ca44cb81662c5a222ca690e12290a11cc1e104710aae1c58fd6835300140d4429395a242dc51a42718a921114646870f1715015602a895884df14d417386f284db09b41388d8b04de3622136ce931cb609b46d640df891a037a02dc707055500ce02d803281af035c3fd4045808a132a133c33104cd09ee149827a874704841d142738d9609ca12dc36104b500ce2de8032859f0e3c1674503842a1e1a27fc3730c52089227ec37b06fe0df44b644fb8a92079227ccadf216e28da11bc361046d13de533860b14d5132e2658a87054e288a265c29d05222902210c643162909261488a4283a3446c546417788420922022c2af05320a94515404183a201140208176835309040d44345869a132c1a244db8b8a12b2266c3a10be1130e5b18aad0c962e2a24ec49d096511ce2398a99016625aa161c4c30be506a60f581a905860d72265c605224d06a616081ed035102162cb808489870f4c2e184b2898313ac82e44b789da13ac25744b58ad617e224fcd951cd6034469a449d88aa1af201cc03d007211e224dd04b20a60c5a23fc49b0162))) (q (ReplayFast.packedGroup 6 0x1ee412b84830d7e15141628b37219a42d47b490ff02c603d404d8f2708a6028405282cf0082011412e8de500d601b40308e111cfe31c46398e431d1234b40fe802482c7027c3dc84830d7e095c8668163008a04cc3f38d930272033c69641638026433407a8f69216a0dd429081b721fe1b340b181790f72120c35f8257033a1d4c3ab8545058a056c126802f085e02641e282cf0a0e01ac03082650cfe03c416b824b04df0a74599424b9c8639fc6968e1103fa2f3a0d0c1a1222e28fa0d0c0131e4e068208fc01304c62e0c04f819105320b14241852d06ea42d47b4811f0dfa0f441d88c0f197e44cc7e690f721ea19740118f85033211ba08fc013013e06441af82c50906047c1258199228e0bf43c98f2f009214e4856424ba19a03ac7b490b506ea1b341af82c502b60e3409290f5211a01ac099862721de1dfc34390f704963f4c1ae831705660c74137411f8026433407590b50a5a064414c835f058a120c27f868721ee047c7e98af70026064429684ff0d0e43fc7b48099014a433407a81b301d60d7c162838d0b2a079c18d856d056609be16882fc83432c1c2168b128323004c1ca40b78dfa0a0a04fc0b7013e06444d6896b0e0606844cd8f8312c230944ca41a1832226b429c809f016e1c0c27e86e910423cbc28286f88323063c05b40e18da6100a05bc98304c6027c36982c5016e064406181a1041a0384544420d89b2148408090ab09ea4074106824904ae36c2124c4c702e6040407980a10252053c0328574832302dc54482491512064404f40e196122c5c0708a42816f3e0c05b8b1c832302c41628190816f027c54485151e4e2ce405b8b0883c7004c555419980261ef20c8c6d30321045e28a844d07b2024c79386c91612182c0f1409f822e09bc04f411785160a540cc809f0522425c0c789ad132a258408b898e856f004c4984293831e26aa0ccc199051726ac0c7809e8333027c0cc826f831e25aa0ccc09f052a063c15b81991352031413741998532063c86680f5216a0dd468a835f058a1bf4037899b135225e42268f4d106620ec3e0873105fa0a4c18e8959033201044b0828b223a02844c74199a16a266c86680eb06ea34540498f27005e263c094807706e6144c0a986050972066215bc09f0557063c4d64295802624c404f420381660bea0cbc1130d5a35f204fc09f032e080c1318b3705231c441e842039e4e011406180c503da06846c74197813e065c148898515162c2c1018f83148a045c58c4291a16a3da40498263212e1c447b9829112f625944ad811712f90a4630286cb052229f45408a7f089a144c172429196120a4451d8117161d0a4628980b7816e2c5a131c0131659065e0cb809e84072c2c58f8513016e2c620f1c2e5162d065e4c18b33151202c4321829d018603146c7409f813e2cda0c8c4090c7a427204fc013013e0dd45988d151e4e026c0f181d1130e2a340588b35018603141588d8e813f2cdc0cb86fd1ee618140c8809f163642d47b4809316422c3452384190a260d94219873f0a79064658d90b50321066e00980a2832f2d9459b80c31ed242d40498191032e1c447b98605130e2c84586847f089a144c5f282e4832f004c5984191818614dc4c38a8d16422c3459a847f018a0564158844d0a26106415b8bdd09d1027e0099097166101265c280138336065c59c8933032201240098091013d004e0c8804900263e0c57a8f27160614d414a41ed8842080a002c15b01fe0cb46168005055506a6120838b08a23d8c0f681a900ba098a101ca870c8229fa0f3c32f0af206cc09481e683230c0427d90cf0322163455c41918a92080c18082c50dfa15240f2819b032214b41ba8c0f076642d47b483b121ee3f3404484450046260c03a90f321ea0c1c0eb83050522095c05a8d9286271dec82d4301832e0c02188c32f03c22f6c18990dd025a1fba183cab10e122a22182cb650e122c5a180c9330e122532029c05312850bee6d88d7b09223682173c6cb0d922e32169c1ad2186007a12bc25716710b3e0528180856310842c7429b86ee2a341c08ae0852b14642a6429386be0a54849428f8ace15a480242718d5a0c02137c7070535095e241852283a328b40e841c18a8e070208ec35f023908e607f852a843312e4238420384e237ea012c3e70049073614782568383133c1cf40198d9e00620ccc2fb08d1064e307868e82ff40ec7008154809726b4287899e8093066c025804882bf04b47a2411f875604761bc901a81f30cbc11c40f3823e03e2072c10b02be0392071c0ab0ee5012e071804b1fd642d4079819b16122c5c6c38b36820f0ad418f8ff4820b060c074c2b5063e0c12071c19b148502ee6fb8f0109163bb2054cebd04a239aa037c35f00dd012e0548b5701c6012c054819b0175038e0548b7081772a046128a3a809702a47f580c70096296c5a78d8716ad012e0548feb00962dbc03ac0c7071e057436690cd0a5a01d41ba80f502ea09141ae8ff105a6038a054c0a901d203cc05481cf03ae02ec082819b097614d41888b36820b12ec29a850b0096153414987e281773fac0e781d7089a12ec07980a90a6a142c0258203017503ce7f580c7015203a60cd80cb962e2a246128a42818f05c4063811d083e0292063c38f0432060c07a81cd09ea15ba05dc38f02ba1b34866852d21fe) (q (ReplayFast.packedGroup 6 0x3e63dc829281e71364080852101f102d67f08bca80d30094027805b0716037c3dc8b37130602d408084d901e63e0c2638a43162e361c0598069161102d63dc898302b22ce41c4853905ce229c59b8521163a113428a86e910421d2479786b10df21bdc20b863f0bfa1aa43558117148602d4584817108862c5c059841b02fa001c088810f0361045e0ad837107b202640d44069841a0284034834681f342ac12484f51f01037e290815b06ea42d484b82910e22138400c8c0f0ac63dca02dc04f00b6037c369871501f20a0c08b40f981be1b4c38a805b009e2b7459c8bd7106620e4411874f0dd22c7425480871305037e02d804f01f204a457d8b8901be2e32094c02503d2045e0c789ad12f2037c4d440f980b6013c012826b04ae2cdc56e8b3903d242d415a853917ae260c58e91630a8220d441c8113089a0c84396874f02fa125c24a80b3097a10e205eca3915ce361c57640b59b0e2c5a043c4cb0705016e02780250f72021c02d80b5031e26a44d6899b0dd2208479782f1132902d6012804f010e016c1b387b91666260c58e8b39022e290c3068733162d021e1c587b90a4242d408084d902e6131c38a83430aae13d423c901d0b4a1a747af896680b702d41af804f0f72009424180bd135226b44d58f6901f20104043805a81f31ee44d689a906be05e402dc959064a016c4ca40bd831e02d602780b5216a432205ac0250716013c3dc8483166e2ccc4c18b39219a43fc7b4853b071203d405a8a4300820a9c04389f7035e03e405081eb025202f46e78149028a207418a82a281f3290c1538b090326069a05ac7b913063c9c5848b17071202d205ec38b1a5e268c1a882c1079a02f2043c025090623ec1978087014201dc69789a304d203e2043c02503c223ec86683750d9a0e2c290848302b632fc270817503f215841468451011a0f341328507010e0d5c2a78139105e103437280f882f30e2c8a987b303cd058e0c789a8809f004c0278acc823b004c50c40e199121cfc12c409f854a01ba027c09f01c2027c02786d309061c5c35f81991e31013e0098025009e031c405404f8026027c369811d009e00ac5a98f8314c6361c5b0411d813e038636981e4809f004c0708263013e1b4c012804f023a0a94091844116a6025e1528611012e096c85b41238716078419787171d52437418886810bd61a7208ec01314c5013e009802507160384131809f02b60dc4120809108a22954027844120da0d6c15488d2809f454c0f0832f08ee013a070c01301c2027a073c71d0335037e157806e816b02cc11140a38762028a04fc013004a024c0488075170500be00989a4804b009401790d1013e29b2052c55b028e44a204fc02f21a20094052809f220a2b4c06f8a35184a2b12052c483005e02d43dc80250d7e434404f837b05322b4c5688ab50a7216840528acf0e0e190c622883710761dd439880df146a08fc1b0827b046e31c413940dfa1a23c9c560842d158902d60178025016a00bc8688025016f063c4ba40b5a1a22ae204fc02f21a2009455c4071885a264a017c0131556120c0128093013e1afc0cc802f0da6079438b807105323aaa017c013004a00ba04fc01309c613ac7a48acc805f40d401740938026202a017c013159900b600989f4804b00940168093013e02d40808a9e804b00940168093013e1ee405b86e910422ac48518a78805b00b4017809f004a024c3dc80df016a040407340df8dfa12a408e40c594b218343058a4e805b00bc04f802501261ee405a80eb0a8a02dc226802d097242ac14c80c4805f120c04f802501261ee401786d3058a1afc12b80df016a040431e840916422b6c51d8b0f19e2084206fc09f0126009405b80de823f0cfc65f40df8dd2145c41040b58a4215143d684751e4100be04f8025012614843dc85450da60b141b88f27005e3e0c07e8f21002a048c167806b00da02d406f811d01cf0a64073411d8e062dc2073caef00de2dc206fc299016e03163c08afd15ce10b457640b589061afc31e840904ae39946fc8ef709163c7426e81490a7e0bcc763409380262aac01286d3013e120c05a81e50e2e0a6404986bf03323aaa049c01305321b4c38b81e506ce1b2416290f5018a05cc0808f83098e0d040498fff0afa16540308bc9063a0cbc17e81cb0f2a31d46e28d09039a270a062c01305321b4c38b81e5058a159205ac0250da60794038c01303422cc2012c025155e027c03887b9004a0294544835f1562107453c8aad063e1c1c19c407180262aac012c09f023e1ee4012829900e20a0c37e8b8d00de2bea038c299013e1ee424186bf0a8a0b1486690b51ed243fc05280f5016a3c9c22980a10136010412e8123059e01ac0368061018a086c11985f700e22b92062c429219902d604f90cd01ea02947b490b506ea1b3429085450906056c05a813302ea1f9c046850701ce0cf413240b5a19a03d487f8f69216a0dd4366829906f614843dc8545058a120c0ad802f085e026409180c5078a0b3c283806b00da099433f80f1181e181437e80b500de2be48588aec816b0dec24186bf15fa0ad418f821b023a05243c981a50dce02d417f848b1d1102d62c280df1bc5009608f809f0f72095c14d8025014a2cec29c8b19016a192c37d88370eea1cbc2dd83c3148a3c9c58540a58e220a0a012c09f023e) (ReplayFast.packedGroup 6 0x1d41d086a10cfa009c00c90cd004a3da409991330ebe12cc096813b00dd009e03a8019216a43dc26683a10d4219f42fa86df21fe429486680f5004a01047b4800503ae052409e823300e604cc879802680e702840398528804f004c099802721d601be8a3849e804f027c0374019a19a03d487f90b500ea0e8401280411ed20dd4296800503ae056c26a8027181e3dcc87b8fcd0d4210ec01184550d0203bc80f80a105a63f8440b8561011617bc00c8119050e234c23980d6804f00140eb84d51ed2433407a90ff00ea0e84012804106ea1b340ad871b0cea17bc2f2877f061e008422a867d0d0203bc80f82d3004e022c1ae8119076a234a03ac00503ae01d405f80eb01e604fc0a5814501c2149c713844f02e6131c3d7803906821694803816b2182081425940f381d600140eb80e10087040471384c7099e1ebc079804281c3004c07080750c7a00ac0f28f1681e705c40a787ed013606b2075c00503ae03ac1ce809281d7004c07080bf00ea009400281d70c7a00ac075807f066638040f290f9010e38da075c07501c2039e0f28013005618f46a580db009d02fe0098075000a075c07080e7017e03a4075809281d3149c080844f098e133c01c83cf0346054409580a0817f039c0708075000a075c03f8071017e0e740f280b4817f00140eb84d5004a039c03f817f017d039e00980e100ea009400281d701d2133c07380eba1f207948a380b481cf004c015863d03ca02d46a5914700e2039c06d80cf0246030c6dc40e9802600140eb8153024e202a070c0750e2d023600980710c7a00ac70c8087812e063c05140758026433403a8145029242d4046825d016e2d1203ac013219a03d401280411ed200140eb809300ea43e4879809f228e04cc0508061010d023600281d709aa433407a80251ed202340a2841307aa028409990f3012502367b490cd01ea43fc0128041000a075c0b7808921e6023409c807f00e20adc009898101461f6a046cf6921fe433407a816f011a135429686cd02b6054c2528412817f01c413180bf1c0e063c04b40df9ee6303c1ba852d004a00140eb87210f5e43dc7e684cd00460f4425991331e7d031e0098a3314ca0cac52b40bf8026330a05ec4cd1ec2119205bc577043234642af40b5802618f40158ec8816743dc350867d0ffe12ca058c5e50802101c25987af22861adc35040a580fe0b0a051c013147e251455b409f802628a204bc013057d021e11e8e071a3a39bc10b811c80e3004c2b6406f856e004c54289810162362a035c013168901a606d80d31a01009600281d7080a0092025c409031e0cd2012c02504c6004c0488930804b012c0f2801306e205cc025863d00563c9c00281d704c61c5c0c7802521e6007475480d901b635e46a580610365012e29680690dfa012a034c0131ed202641b88173085e00140eb8f2704c60f141ca8069031e0092034c01306c6433407a8f6903663c9c1b8817303f20fe4296815b21f2151c8799147058e3ecc036806b00c212cc07786a102920e842d381bf0425013e00985648097004c0514025802625a44c68071134d001602590d1004a120c027800500de36f485d838f03ca3d2403484eb1e6a40dc0cc86bf0e2e353406d8eaa80df004c02590d1101501a611c8276800b013c02590d106da009424182410122001485d80990332079435f87171d56034c06d8dbb1e623532027d0cf0097012c01280c700d1012e025804f00de021c04b9107031e2b4c29c89750f7216842d190ac812f012c027802503d202da043c04b157101be0278025017e01a602580b7157101562a282528097012c37e804f00aa07fc034828300de0aac381829280df2b7412b898316722c5c58081130a7602cc1e4844902fa139c1944069809e012c37e805500d207fc012848303d242d48668f69181e0f441d9909701d603d434390f7226602241eb813700de021c0c78979133626544c483130845021e24186bf135a080c5b2406f89061afc56e898316722c5c059819680d31bf4141805b00d20aac383816280d3433485a828309061afc56e825713062c74089853b089a07fc58084bd092a1f2c3a38383015e029202ac04b0dfa013c01287b900aa01a404b804f00961bf4012805503fe021c3dc806913ee2c5c0378f8301e6290c58481af05420382037c48308f601ba043c025009e012c3dc86fd00aa016c0348483189e11ec043806f012f1c0c155406f962e2c041e4806e810f0cbc3dc852109b23e0c26380f31e7a138405a406f8c7a102477540699356063c59b405b80b601a43858703171501a659986ff1671016e5c48b8d0e0e2cda02ac38b02b60dd485a90cd21fe303c7b980f50b3e1a841608451048a007c2ad81491a5d012e027802500b60154034818f010e025c02580910a8a031c1c7818301d202f2025c483009625e4419806f10460a9437489611f06266a04bcafd135a0c7c04880c714d2025c5aa4087810e027c4d58afb0a8a0e3c082409f83d2425c4bc809f12c1021e5c681e9135901a602a802515ba2ce403489830122031c03a8a431612139459b406996722b745eb88390e9e021a02ac025009e016c3dc838b01be01a407c818f135a14e402a86e913363e0c0798961216e263a02ac9ad06fe0d7c410882d1e5e1cc437c90ad0c7e1a9c08b8961054a0e6c18e832500a9)))) (q (q (ReplayFast.packedGroup 6 0x24047b1820b0c4a194403840d7800a021c0eb80d7039e234a0c8c193055e0644043809883272ccc15689f683230abc1548195121d047608e82a904c5062e0ee87d4830f348c0358e78811302247f0812f018105fe03f800a801b0034852417d8a42001484181d682f3420c0b2c4ed07ee414c10e40dd81ba23ca09fc54307f603a425740af831202ba095c92f031e23e206ec18f120902b606e80ac8223056c76c40f99c66388c08b8e1e80df150c074824f2179002e03780dd001601bc05640bf92fa065447b40af832a25fa056c8fd032a260a050ce7d1d0e045c74d409f9cf605ac73b406f810e027a005c09f010e04fc04f854503060e3c3f381791f4a114c005806f0732065415480a080df027c09f87e7015e15140c1838f02f23e94005854508a61ee40ff86fd032a02844a6893d124209e4216806e8143241c48988ff085a2422041c9f913de10b44f8400b828a052c09f809f0a8a060c1c787e700c204440bc8fa50182020c2298fe70f72328c1a5833f0142098407c82dd08a61a7c0ff8fcf0dfa002c05680d9066d02b6540829713e5002e0568d591ac235546a8800b1ab902b679d80ad02ca3702056c92b125a10b448e40a182f204fc04f87e7028a052c2a28fa508a63f9c3dc8183071e328c19f834900c226dc056869f06b20ccc05082eb181240bc3bb828e8143447c7f990bd0256075c05081a501fa122c6f240ad83060e3c05680bf1b86358c7208165120a248c0ea891c82f304fc04f854503060e3c34287e68223027c3dc8f7a81f30d2c19f8110813f098c0a2814b013e03cc01180051e9236f40eb84ed09d6039c48b80f881670f84059406b87e201aa0bac3f300d505ce1f7806a82e30fb4035416f87d601aa0b5c3e900d5058e1f3806a82b70f94035411787c601aa077c5b3022d015e02b80ee80e719bc03940df8b36037a09bc137224905663ef861b016d05360d2848b0912379207ecddd034a123474440e780ba024c07e800503be42ec87981cf0af903162ae80e6814b130c05280c481db03b405bc0b7082a01aa09bc51f01f904c61e4806a82573e2451890e91efd044e089805380a6065405040eb882603ac0354129881e071c0354125875e01aa07dc08f01f5048e25a881480d72c040358195010e24e208fd0d10049046606e8334822f29cc104903e8227351c06d8e968223423c034410f8e220802082cacf17121a345b6410189a6053a07fc2630532078a07ed0cf00b903e61b481b281c30cb407040f5943e283c34689de81e742ec01140ef8b72421a05ac1e50e2e02d2076c5f30a9617da075c3a719f60fd41f58ee4817f02fc0f68b3481d313b440140e7890a0e4485240c78a3e0892046c08d01d9031654c8641156102fe0f682b1151902e641583bf0cb60e92058c4ef0bc1029632185848143148c12b8b28812f156c18c85548093031452e4043800a075a00cc049017e025c21681e280270c7413180190026031c0c7805d008242ec017800501fe36f40eb90f3024e40dc0a6401984c6010c00c809f832a013a021c2b904c60c740c88397032a03840528059024a138c87a80b917b614bc0578043013e02842ac80b081c30ae400280ff06da2f4486781d7185a2bac0968501062e053426a916a81730ae40f88221024a138c87a90f9179204c427a80b90502174413f8b7301ee06aa06fc407007a4292009c013228d035e00989ce818f004c6c040bf80262d4a05ec013098902ce00984c88163004c48c40a580262522051c01312190286009893a813f004c48f409980262df204bc01316c1023626b8fce810f14847a4802280eb13440c540738b2e1d12038c6cf0da20082037c1d5124901a619f8e0c80bb004c5614041802600b4020805900d20e5402e804321ea1afc349806f089618a438b81e51d56034c6dd406f8696090c14f404380ba010c1208243003a254c00f405d86d60cc40de81c3030e179c15e805c80d3004c4a481951661009e0348026809f004c4a3404180260dac0208349030e0d2c016805921e60e54021c44b1f6a3d42020c02d21e20162016c025000a0cc413380ff03ae0aec85d80fd013206cc0d68077029900ae00281d721e6047c87840279a56033c6c84023800a075c2028019804a00140eb80750032008c01681e50082004c01590f9228e009c05a40419c4e1ebc166840710b611b4074402b8026302431e802b1c6e010411880868083004c31e802b1812023405a91471d5204b404f80d9077244fc0448d78805b01d400c80230e2d009e1188332804700140eb90cd1ed20e8485a81470272008c60780df01620292011c3a1004619d418780b10165008e1d080a50179006600281d70032009c011804301cd009e03a800503ae13540118027020205540a7819b025a17bc1994027804600140eb8019004a009c0e781e5013e013a013c013003200ac31e802300ea00940f28d4b033617bc0388dd711a638dc107809701460df406381af0059008e38b801980ea009400281d70a5a0dd48668f69074242d487f8019214a009c6078f7321ee3f3426685f500460f443378133226643cc3af8041029204ec259404180260104872806e8083027c8a790d6804f01d4013830f0cea1c6a013d0b500ea0e8487f8019214a00140eb86df0d42115433e802700820e8c26084b08083004c00281d7216a) (q (ReplayFast.packedGroup 6 0x3342ce80070062166c2cc85ed0ace160c0fb80990ffe0bb430d8f970142120c013803300d6015c6ca8dad039235ea035ce471cba345c72d8dd900d639543a88e5f0b6a0bdc115405780ae350c75f85d700d63c4c3a88efc8067393476b80571b31009e3b18757037202a43b187570372009c7608e471a6a3afc6ca8de900d617ec13a80331d721d4476140278596009a04cc59d000e00c42cd85970b3207dc06987630eae026473c40d38062166c2f681f701a1031e0638d1681a339ac73c8e3d1d06045c02f818d08b23a347ef8ddf05de3a5c25086c0819b167400380310b36165c2cc85eb0bda159c2c182330ffe20bc066826b04da03ec06140cd83ee094406687550cb2034472388251d6503460fb8251019a1d6440087550cb203444128ecb1dd63ba416580570cc619348488da1159e35ac21283091c2d03467268e4f022e001472a40cd813206d4054cb4d1d5d016e13590011e1501462cd85970b3217ac2f6819b05f20144114904b0176032402d86d500e219ac5c4407181b639e202dc0711db9014601885970b3217ac2f681f705f2016c0284099806a2f3c0548f871d2a094478640859d5e3acc0b18d3480a31674003859b0b32160c76e8e611d8a00d40dc87550cb2166478b85971e221674003819f0ace160c3da8f150b7217ec02b843d1b6619ec1768f191dde459c25a4049810e02b2018c049000a00c2024c59d0462166c05080070062089c2cb85990bd617b42c181f7019a02140288d411a7a081c22e875d1f260edc024809880a30334065806b1caa3bec10387550cb2014477e9027021103360658ed51a72393410387550cb2014476b902701a23662065c0cb1da234e40b78eca8197032c03581631dc5032e69d81171a7903260668ed4818f39340b18e4e817f02fc76b4031846216742cd85990bda07dc0038e791d2a061c74680db07fa377c01881491b8100c62318030815f02bc09540859a8a01ac77f4049884a089c118859d0b2e17ac2f681f7000e012412683ff068a2f3c3aa8659010a031c06587b50191032e2b485670c363cfc2a18015078a12642aa40c78b3615a42b381871d1a348c0b18e830c363cfc8b78498810b17b42f58231044e01240638085084a159c290851b04aa3cfc06d85ed0bd610942cc859b0462159c04282551e7e02ec0fb859d000e09345e787550cb2089c2cb80c920020ef41b580d68193032469d8d171c3a350a064c163017e014472740498b3a1094003859b0b2e16642b380d3085601241d080f101560cfc1a1882f1abe0a1402240498856109409280c9019602ac024825101b7348c0b18e82809310940248303008503261768f3f22660322069ce911a82033417680d11b55033677381631a81032e67b81631ad502fe0b18ee881773bac6a281631db102d636f903c8147150c39283ad04390286003915b006a34e204fc0cd1429026e6878d64809f0e1409a402f805e134c096832d02ca054a017c0e1009e0624017408389d613b4041402fa1f200ba041cfef095901c66a481631ddd00de050809f02b605cc742402d8176091c24684891bdd007e00f802c8027004c6cd8da302b636d2009c0131b2e05cc6d24013822e05ac6ce4005803a004c26e84d50009004e009802d09a6007406980db19fe075c043803703b204c469d40419db63bb40b18d46805b00740208059005a01360118dbd01cd010600f811c8027004c00fc087003a02b2009c11d003a0134009800583ae001402c401380f601dc00e84cf0026020c03889170082007c02c80e7013603ca041c147003a433402c4071829602d201bc0bf031e00da026c07109a6075c0438077029600747c480d31b2a01346d0407189a6052c03b8087003a03640eb8f891fc235ac6b2804d82620e4c05f8037831224b200ec03701ba021c3dc801d009a134c0a086bf0fce014c06c87831ae90136038801d010601fc3ef80d901a60074041807f00e203742a290ab0f72021c026835501be1afc02980cb01461dac6cf81171b6d013606c80d3003a020c03f807101ba151485587b9010e013435f8053019603940b581171dc1039678d815b1dbd032e6b7876b1b4d013600e808300fe01ec06e8545215601341df4083806e119c01b8a89052e00dc317407181ba1514855801d006e43cc3428061019602040ff86fd00e22a2414b808280e301c4065c0dd003a049c01b808700fe023c0bc81d10dfa24540ca80ca803b03742a28087006e057408680ff02260cc408390f1024e43cc1a7814f0d0a0074072810a820f041c06e40ff81ba1ee404384d301fd044e08680dd0f7215140438037215626dc19980ff06d643c409390f30696087c3428e14821b037408281078f72021c07f410589a63dba07fc6bf022503ee01b841d04de2a22047c54502ba134c878812721e61a1400e833f06960d3c047833101ca042c0a783471fa1039628d844f211203ec283408fa1e20d3c1a590f3024e134c2a290470822054c00f808900fe023c7a881650382039206ec03701fd026604c82af04c5035e08282af0811033606689e8806f00dc0e781d7000a017201bc1cf01b2036c04387b900aa1afc0298d75006e351a051cd77022e35a2038c191054a0a64154819507320e4c06b80a301ba246c47f85450f720e3c0e789030306075c489810d04e23fd408381d30566) (ReplayFast.packedGroup 6 0x4c08480e900061754032801b010242fc2b581730076038c6e580bd000d006e08480ad0046175420583d300fa16240588011021a03a408480d70016033424184e3024e07d480f90f301e6450c044865f0036019c2d980ef041201646fa40679caa356c72e845d0116025200dcec10136006c75c40658006004c01e8063021202b42ea802308160f4c00580cd0906049c0fa8eaf1da237b407b8e4c80c7008c00fc0e9021204aa001c03d00063b4c00f803b00c5007e3d38023019a021403580e9007a035c00584ad095e3ab470d8167045a04e47258ecf05d207ec07a400380460334042806b01d2042406b800b000601f400f8401095a0c34257822d0272018c17480af0096372422f8ef280c7008413e401f803e3a3a013c0dd0159000e0118013016200f4008810d01d2042406b800b002e003c04090bf0146452c01d8151000612ac3d380071d76395c6e68e0b0189000e07480cd090612b409281230005004e01e800b0046018c823806700f20194879801700e6009c0098e531be605ec75b82f312f101ce2ea801301be01cc0b98deb0166392a039cdf11ca201cc0bd820912a1037e75681731d6903160fd890312160bd422f8f1a817b0854144850280073b3477880f91b8e35b4164845f000620443e780bc80e707cc6f8403d81ae00f403985a9018902ce0bd820901e101ce003807301da002c759407381be0334076803d00e602cc00b800f1f4a02040d682cf1b4a01946f9817b1ca607ec078c2f312a102ce039811501be033401180ed001603c408f80e9092604e409683ad05d23bd46e381031ca501ce08a80df019a008c076803d0016120c2c5821500e63dc42808151016603a439383ad0ff2043c2d9907280e7008c076813900e5045601180ed1dc5043e7298dbf1bfe0f7c7c880b282070b240fd916480b3016405940f794e6062c05940ed807a019c1fd80808117283c1918aee804f12cc2e180cd08b50056013808b1da5003e00780150101038e75d81731d71022e08b8ee4804f013c0b581731d95008601180cd012e008c01380e308020f54084802101ee022a010c0230122009c071840102120084055808b814e053a010c0e30b8a009c2f480110046024433981770042100406680f1021205540a984ab07960b84045402781c6171401180270bea0cc407687a701c5009e07180270206002c03390bf2261040e07180170046009c392859d021203a42b583b5061503b67cb815281c7042401180cd01d212bc053c127015901ce074810e809b017c0b08f54808f0334018805509b500fe018805508c90046011802f012201ac02f80e3026e19d424380310206008c048802f00d6017c09b813101ae038c0238675090e00c4206859701da057c1a9863900e613c407480b10212054c3b98121019a004401f816d04be029c026910921fa045209bc02f01ae038c0238023012203a406680b7028a04e407f84af20c2173c033813503ea025c048801d0cbe3a547ba8e6b1c7a377c2c380ee826319d42438ae300fe00c2071c0e30262039e0738135821202b2098c02301d204240bf812b8ad602b2071c0d701c610ec3b940e380460244017805f00d602dc33a8597090e038c2f84103805e035c011817f008e038c05b4047808e0f72071c67501e502ae196814901d20cc409d80cd095e0f5407b82db02060b640a280ff08d603c435e84b5018a02dc41e80e281171dcc055808b1e59038e01784f3021204ac5e980e2825732dc0458772824b3ae475781171d65013e7688ee302b63be200cc04f0031028e0518018806b00d400c410182020062024c0490031047e09f8018823b05f400c4113a0de0062087c21d0031023e0478018820b041400c407580ea0062086c831003104262028018820f043c00c40ffa17a0062046c08d00310316062801881d303a400c40b18162006204bc097003103f68418018810f021c00c40fb88a60062079c33b003103c6855801881cf104400c400980120062072ccd300310386809801881bb1ee400c40db8fce006206bc4850031034e7f6801881a33ddc00c40cd8a860062064c54f003102fe26c80188173146c00c40a989ba006204cc7110031024e2a280188123156c00c40858aaa0062041c553003101c62a8801880df148400c406b8a3e006202fc51d0031017676d8d4702ea3c1a02dc1711a8d01667c7907280af047c00c404f88ae087200bc0170047134c00c4017825a005c0118153010600be8638018804704b40378018802f04b400b849b065e002a00bc12d002e43e485e8022802f128c02786b91e7e04b400b802382a60cb40114017825a10148638485029e00bc00b40558bee009c7b04051807a02e2026c185004e08d200cc05d0032024a011c02300b100ae3e280270dc900960a680fc803300646de80228033006408f852100550066026811f1e4e009404890cf03ca006201ac07b00a900c62fb85f1004f00c42ce859b0b2e16642f585ed000e01440138229209601c405d80c9010a0b2c3da80330cc62b3c09b8714806702fc6a140278b3a001c018859b0b2e16642f585ed0ace07dc0138ebd1daa3c3472c80351f0e1d5432c80330ffe0bb46d5882f00ad00ce0188597004e3af42cc8f0d0b3a001c0fb859b1daa00d47c387550cb239642f585ed1dce017c41280d11f4e016a013c5eb105e))) (q (ReplayFast.packedGroup 5 0x3400740138092037400986bf003a007c74b4011802235d2009c063015203a40098135020a0c341e38002802701d406b80a902fe005407f801701ba004c25a80b7086e0f0200bc0a9020e035c0bf801502020b7c04880ab01d2033425783d5021204646a280d5019e35cc7f08dae802b049c09a40138bde0084199401181aa351a002c023003e001474b400d8152008c0068010801f003c78340118c36123c02e400d804602fc0728f890ace0032007c05b1dd9001e2e280308003001c0008013004602fc0a08169001e04a42cb8f61003e0102007c0bf02d2050401183fd0236007c02e4007813219d4000801300e2004405f813d0282050c0b481291a661e6408d857104762dfc02e8431004e027a000c013019201c400086750132005400880bf008600640a58147001e001c00b80ad01b600d400d401f8086009c02940178022052c02187990eca0c5c00280531d2d001e0a3814b008602fc00387990eca33e41d4831705d2027c07a80051d4d001e003801719220ba407a804b0752060c06e838f03dd003e302834d0b3e40c431e8ff30d360dac7d982e30376003c87140198002004400a86750252010c3b982551f11005600f8012800f3c140888eea800300040098015003200a401590630062171c2438d030dbe1b8401680330176029401885c7018e17dc0fb85ab049a09ac0ed87630eae001c12f8772800f02842c98006805b02343e6872117be1a12014c129003f02fc0b44019802a007c31c81330031007e009814700e210c400cc0150ed610fc0008019003e35c406c8e8e803f007c0ad8e8301b235aa00fcd6701b239e200dc0c30046037402986bf1dda3c1c0ad8eda8033004c030814700e2418c01885f7045e10c4243876b0dc22f7c65840158026008c02180c9002d000600980c900e21bf4000804902ba036c0c1806d03b20e3c19384988027006400980150b2e3d8401885c5090e03a4065806b008e034c0eb802d015a04e486640158032005400881588027006433a8013002a0f1c0018158803310fc00981690172038407480b4802719d40094017830202b2009c0eb016e004c0b44015802a013a009c0d702ae0562004c003078e008c066805f01f6020c00586fd089e00e408980090002007a005c023010e002c053803e8017006c0058023010e004c00780ad039e43cc82380c08027021c00980350159004e03b807b0036000c1e38023010e005c009813900321204085803716a20112009c01b01ce002e00183c70046021c005807b006e004c056401f819a06b4253804c803700a402f802e802704bc04780448007000c011807f003d000e011800b007a) (q (ReplayFast.packedGroup 3 0xc0038055000202fc02082d50021000e01180030092037435f4003804602a4000801f001900060a08087015a036c030809303060cfc0e280030026000400480fb008600142bf800b017e1c54028832701a1002e04981c50026001402280010012075c07d80dd0fbe1afc01240058026000404980db00c2060c0e280030182027403486310e29000606d809303060cfc000806f00ae32fa000c093038a036c0c180dd0006004c002800103ae008c2b5844f0015000600980010ed6120c00f86bf00d2011474b40058126004c05480968007003c06e800301221afc002400f823a02b2001c023000603f41e384b6801b) (ReplayFast.packedGroup 0 0xc0098001012d000e04980488003008c00f80a90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23084 : (runProg 6 (evenMask 217) (s23084,get4 s23084 0) p23084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h76 h80 h88 h96 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z994,Z5377,Z994,Z994⟩,⟨Z1854,Z6252,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4358 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R Z5535 u96 96),Z1193,Z1193⟩,⟨Z2188,Z6516,Z2188,Z2188⟩,⟨(R u113 Z2928 113),(R Z7651 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z498 76),Z5075,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1384,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2324 109),Z6745,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3267,(R (R Z7801 u40 40) u104 104),Z3267,Z3267⟩⟩,⟨⟨(R Z772 u80 80),(R Z5263 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5865 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z7083 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1017,Z1017⟩,⟨(R u109 Z1917 109),Z6364,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2771,(R (R Z7531 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z291,(R Z4530 u96 96),Z291,Z291⟩,⟨(R u8 Z1213 8),(R Z5571 u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2225,Z6568,Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R Z7677 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5112 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1415,(R (R Z5737 u96 96) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2359 109),(R Z6820 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5302 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5998 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4148 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5460 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,⟨Z2795,(R Z7574 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4647 u103 103) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2263 u60 60),(R (R Z6608 u40 40) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3049 u124 124),(R (R Z7709 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z600 76),Z5178,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1485 93),Z5777,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z6858 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3420⟩,⟨⟨Z923,Z5321,Z923,Z923⟩,⟨Z1761,Z6076,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4239,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),Z5499,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,(R Z6456 u88 88),Z2152,Z2152⟩,⟨Z2841,(R (R Z7611 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4711 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5662 u96 96) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z6660,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3199,Z7757,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5219 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R Z6975 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3498⟩,⟨⟨Z967,(R Z5352 u96 96),Z967,Z967⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨(R Z2653 u60 60),(R Z7336 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,(R (R Z5387 u60 60) u124 124),Z998,Z998⟩,⟨Z1864,Z6266,Z1864,Z1864⟩,⟨Z2743,(R Z7503 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z4382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,⟨Z2952,(R Z7658 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z504,(R Z5080 u103 103),Z504,Z504⟩,⟨Z1395,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1395,Z1395⟩,⟨Z2329,(R Z6794 u88 88),Z2329,Z2329⟩,⟨Z3274,(R (R Z7807 u40 40) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5274 u60 60) u124 124),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5426,Z1025,Z1025⟩,⟨Z1941,(R (R Z6370 u40 40) u104 104),Z1941,Z1941⟩,⟨Z2775,(R (R Z7541 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1218 8),Z5577,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2233,Z6576,Z2233,Z2233⟩,⟨Z3011,(R Z7686 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z546 76),(R Z5138 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5742 u96 96) u127 127),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2363 109),(R Z6825 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5307 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4178 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R Z5465 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1999 u40 40),(R (R Z6418 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2804,Z7582,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4664 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1321,(R (R Z5640 u60 60) u124 124),Z1321,Z1321⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6616 u40 40) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7731,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5186 u127 127),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6862 u40 40) u104 104),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z930,Z5330,Z930,Z930⟩,⟨Z1770,Z6106,Z1770,Z1770⟩,⟨(R u113 Z2612 113),Z7262,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4253,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5507 u60 60) u124 124) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R Z6468 u88 88),Z2159,Z2159⟩,⟨Z2853,(R Z7634 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R Z4723 u60 60) u124 124),Z455,Z455⟩,⟨Z1357,(R Z5681 u103 103),Z1357,Z1357⟩,⟨(R u45 Z2312 45),Z6676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,(R (R Z7772 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z684 16),Z5230,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1509 29),Z5843,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6999,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨Z971,(R (R Z5360 u60 60) u124 124),Z971,Z971⟩,⟨Z1826,Z6184,Z1826,Z1826⟩,⟨Z2666,(R (R Z7345 u40 40) u104 104),Z2666,Z2666⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5401,Z1002,Z1002⟩,⟨Z1868,Z6280,Z1868,Z1868⟩,⟨Z2754,(R Z7510 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z244,Z4450,Z244,Z244⟩,⟨(R u8 Z1204 8),Z5545,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2209,Z6542,Z2209,Z2209⟩,⟨(R Z2970 u60 60),(R (R (R Z7662 u40 40) u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z530,(R (R Z5085 u60 60) u124 124),Z530,Z530⟩,⟨Z1407,(R (R Z5726 u96 96) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R Z6806 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3304,(R (R Z7811 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5286 u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u16 Z1620 16),Z5960,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2530 49),(R Z7115 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z5436,Z1035,Z1035⟩,⟨(R Z1947 u40 40),Z6378,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2780,(R (R Z7545 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z308 8),(R Z4558 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1223,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1223,Z1223⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,⟨(R Z3022 u60 60),Z7691,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z555,(R Z5143 u96 96),Z555,Z555⟩,⟨(R u76 Z1453 76),(R (R Z5746 u96 96) u127 127),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2383 45),Z6829,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3339⟩,⟨⟨Z900,Z5313,Z900,Z900⟩,⟨Z1733,Z6048,Z1733,Z1733⟩,⟨(R u49 Z2578 49),(R (R Z7150 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4195,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z5478 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z2115 109),Z6428,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z7598,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z359 8),Z4694,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1330,(R (R Z5650 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2273,(R (R Z6628 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7741 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5196,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1493 93),Z5807,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,(R Z6905 u88 88),Z2473,Z2473⟩,Z3467⟩,⟨⟨Z934,(R (R Z5337 u60 60) u124 124),Z934,Z934⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z7309,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z5522,Z1158,Z1158⟩,⟨Z2178,(R Z6485 u88 88),Z2178,Z2178⟩,⟨Z2868,(R Z7640 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1362,(R (R Z5695 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z6701,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3229,Z7776,Z3229,Z3229⟩⟩,⟨⟨(R Z719 u80 80),Z5241,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3533⟩,⟨⟨Z985,(R (R Z5365 u96 96) u103 103),Z985,Z985⟩,⟨Z1833,Z6200,Z1833,Z1833⟩,⟨(R Z2675 u124 124),Z7363,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R Z5409 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u45 Z1873 45),Z6352,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,Z7519,Z2764,Z2764⟩⟩,⟨⟨Z281,(R (R Z4460 u60 60) u124 124),Z281,Z281⟩,⟨(R u8 Z1209 8),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨Z2991,(R (R (R Z7666 u40 40) u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z5097,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1411,(R (R Z5730 u96 96) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z6812,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3314 u96 96) u127 127),(R (R Z7817 u40 40) u104 104),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5291 u103 103) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),(R Z5984 u88 88),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2550 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,(R (R Z5451 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1967,Z6396,Z1967,Z1967⟩,⟨Z2784,(R Z7567 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z340,(R Z4630 u103 103),Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,⟨Z3045,(R (R Z7705 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5154 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R (R Z6840 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3357⟩,⟨⟨Z907,Z5317,Z907,Z907⟩,⟨Z1749,Z6064,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z7171,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4210 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,Z5490,Z1118,Z1118⟩,⟨Z2133,Z6442,Z2133,Z2133⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7607 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4700 u60 60) u124 124),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1345,(R (R Z5655 u96 96) u103 103),Z1345,Z1345⟩,⟨(R u76 Z2281 76),Z6640,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3180,(R (R Z7745 u40 40) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5205 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5823 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6959 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3491⟩,⟨⟨Z958,Z5342,Z958,Z958⟩,⟨(R Z1813 u103 103),Z6148,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2649 u60 60),(R (R Z7324 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4308,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1171,(R (R Z5529 u60 60) u124 124),Z1171,Z1171⟩,⟨Z2184,Z6500,Z2184,Z2184⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z489 76),Z5066,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1374,(R (R Z5702 u60 60) u124 124),Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z6734,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,(R (R Z7797 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z724,(R (R Z5255 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z7035,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩,⟨⟨Z990,(R (R Z5372 u96 96) u127 127),Z990,Z990⟩,⟨Z1847,Z6224,Z1847,Z1847⟩,⟨(R Z2680 u124 124),Z7395,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R (R Z5379 u60 60) u124 124),Z995,Z995⟩,⟨Z1858,Z6256,Z1858,Z1858⟩,⟨Z2731,Z7495,Z2731,Z2731⟩⟩,⟨⟨Z194,Z4370,Z194,Z194⟩,⟨(R Z1195 u88 88),(R Z5536 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),Z5076,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1385,(R Z5718 u96 96),Z1385,Z1385⟩,⟨(R u109 Z2325 109),Z6766,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3268,(R (R Z7802 u40 40) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5265 u60 60) u96 96) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z7084,Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z5420 u96 96),Z1018,Z1018⟩,⟨(R Z1920 u103 103),Z6366,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,Z7533,Z2772,Z2772⟩⟩,⟨⟨Z293,(R Z4534 u96 96),Z293,Z293⟩,⟨Z1214,Z5573,Z1214,Z1214⟩,⟨Z2229,(R (R Z6570 u40 40) u104 104),Z2229,Z2229⟩,⟨Z2997,(R Z7683 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z543 76),(R Z5127 u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1418,(R Z5738 u96 96),Z1418,Z1418⟩,⟨(R u109 Z2360 109),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5303,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6000 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7138,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),Z6412,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2796,(R Z7576 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4659,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,(R Z5627 u103 103),Z1304,Z1304⟩,⟨(R Z2264 u12 12),(R (R Z6610 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7710 u40 40) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z5180 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1486 93),(R Z5778 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z6859 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422⟩,⟨⟨Z926,Z5322,Z926,Z926⟩,⟨Z1762,Z6084,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7234 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4242 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R Z6460 u88 88),Z2156,Z2156⟩,⟨Z2844,Z7622,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),Z4715,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5666,Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z6664,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R (R Z7769 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z671,(R Z5221 u127 127),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R Z6978 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩,⟨⟨Z968,Z5353,Z968,Z968⟩,⟨Z1820,Z6164,Z1820,Z1820⟩,⟨(R Z2654 u60 60),(R Z7339 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5388,Z999,Z999⟩,⟨(R Z1865 u104 104),Z6272,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z4396,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z5540 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,⟨Z2953,(R Z7659 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z510,Z5081,Z510,Z510⟩,⟨Z1396,(R Z5723 u96 96),Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6795,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3279,(R (R Z7808 u40 40) u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z780 16),Z5279,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5427,Z1029,Z1029⟩,⟨Z1943,(R (R Z6371 u40 40) u104 104),Z1943,Z1943⟩,⟨Z2776,(R (R Z7542 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1219,(R (R Z5578 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2235,Z6578,Z2235,Z2235⟩,⟨Z3016,(R Z7687 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z547 76),(R Z5139 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5743 u96 96),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2364 109),(R Z6826 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z7147 u40 40) u104 104),Z2575,Z2575⟩,Z3649⟩⟩,⟨⟨⟨Z87,(R (R Z4179 u60 60) u124 124),Z87,Z87⟩,⟨Z1091,Z5466,Z1091,Z1091⟩,⟨(R Z2001 u40 40),(R (R Z6420 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2807,Z7588,Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4668,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1322,Z5643,Z1322,Z1322⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6620 u40 40) u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7733 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5189 u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1490 93),Z5796,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2454 16),Z6882,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3463⟩,⟨⟨Z931,(R Z5332 u103 103),Z931,Z931⟩,⟨Z1786,Z6118,Z1786,Z1786⟩,⟨(R u113 Z2613 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4273,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5508 u127 127),Z1148,Z1148⟩,⟨Z2170,(R Z6470 u88 88),Z2170,Z2170⟩,⟨Z2855,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z459,(R (R Z4724 u60 60) u124 124),Z459,Z459⟩,⟨Z1358,(R Z5682 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R (R Z7773 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z714,(R (R Z5232 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1531 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩,⟨⟨Z979,Z5361,Z979,Z979⟩,⟨Z1827,(R Z6188 u88 88),Z1827,Z1827⟩,⟨Z2667,Z7353,Z2667,Z2667⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z5404,Z1003,Z1003⟩,⟨(R Z1869 u104 104),Z6284,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2756,(R Z7511 u88 88),Z2756,Z2756⟩⟩,⟨⟨Z247,Z4455,Z247,Z247⟩,⟨Z1205,(R Z5559 u103 103),Z1205,Z1205⟩,⟨Z2210,Z6543,Z2210,Z2210⟩,⟨(R Z2972 u60 60),(R (R (R Z7663 u40 40) u88 88) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z531,(R Z5087 u127 127),Z531,Z531⟩,⟨Z1408,(R (R Z5727 u96 96) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6807,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7813 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z787 16),(R Z5287 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),Z5968,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2531 49),(R Z7116 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),Z5438,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1948 u40 40),Z6384,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,Z7546,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z309 8),Z4566,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,Z5588,Z1254,Z1254⟩,⟨Z2239,Z6588,Z2239,Z2239⟩,⟨(R Z3023 u60 60),(R (R Z7697 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,(R (R (R Z5145 u60 60) u96 96) u124 124),Z556,Z556⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z5747 u60 60) u96 96) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2384 45),Z6830,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3341⟩,⟨⟨Z901,Z5314,Z901,Z901⟩,⟨Z1735,Z6052,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R (R Z7151 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4198,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R Z5480 u127 127),Z1111,Z1111⟩,⟨(R u109 Z2116 109),Z6432,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7599,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4696,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1333,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1333,Z1333⟩,⟨(R u76 Z2275 76),Z6630,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3158,(R (R Z7742 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5197 u96 96),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),(R (R Z6909 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3470⟩,⟨⟨Z936,Z5338,Z936,Z936⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z7312 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4297,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R Z5524 u103 103),Z1160,Z1160⟩,⟨Z2179,(R Z6487 u88 88),Z2179,Z2179⟩,⟨Z2871,(R Z7641 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z485 u12 12),Z5057,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1368,(R Z5697 u127 127),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6704,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3232,Z7779,Z3232,Z3232⟩⟩,⟨⟨(R Z720 u80 80),Z5242,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),Z5853,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩,⟨⟨Z986,(R Z5366 u96 96),Z986,Z986⟩,⟨Z1834,(R (R Z6204 u40 40) u104 104),Z1834,Z1834⟩,⟨(R Z2676 u124 124),Z7364,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,Z5413,Z1007,Z1007⟩,⟨(R u45 Z1886 45),(R Z6354 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2768,Z7522,Z2768,Z2768⟩⟩,⟨⟨Z282,Z4494,Z282,Z282⟩,⟨Z1210,(R (R Z5565 u103 103) u127 127),Z1210,Z1210⟩,⟨Z2220,Z6556,Z2220,Z2220⟩,⟨(R Z2993 u124 124),(R Z7667 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5099 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1412,(R (R (R Z5731 u96 96) u103 103) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6815,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),Z7821,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5295 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1628,Z5988,Z1628,Z1628⟩,⟨(R u113 Z2551 113),Z7130,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R Z5457 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,Z6400,Z1969,Z1969⟩,⟨Z2785,(R Z7569 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z343,(R Z4632 u103 103),Z343,Z343⟩,⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7706 u40 40) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5167 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1474 29),(R (R Z5752 u96 96) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R (R Z6848 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3359⟩,⟨⟨Z920,Z5318,Z920,Z920⟩,⟨Z1753,(R (R Z6070 u40 40) u104 104),Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z7172,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4212 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,(R (R Z5491 u60 60) u124 124),Z1119,Z1119⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7608 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4706 u127 127),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1347,(R Z5656 u96 96),Z1347,Z1347⟩,⟨(R u76 Z2283 76),Z6644,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3181,(R (R Z7746 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5211 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5824 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6963 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3493⟩,⟨⟨Z959,Z5345,Z959,Z959⟩,⟨(R Z1814 u103 103),Z6154,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2650 u60 60),(R Z7332 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4314,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1172,(R Z5532 u96 96),Z1172,Z1172⟩,⟨Z2185,(R (R Z6504 u40 40) u104 104),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R Z7645 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z5068,Z491,Z491⟩,⟨Z1377,(R (R Z5705 u60 60) u124 124),Z1377,Z1377⟩,⟨(R u109 Z2321 109),Z6735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z7798 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z729 16),(R Z5259 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩,⟨⟨Z991,Z5373,Z991,Z991⟩,⟨Z1848,Z6228,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z7489 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z996,Z5380,Z996,Z996⟩,⟨Z1859,Z6258,Z1859,Z1859⟩,⟨Z2734,Z7500,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z4374,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),(R Z5537 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2193,Z6524,Z2193,Z2193⟩,⟨Z2942,(R Z7653 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z501 76),(R Z5077 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1386,(R Z5719 u96 96),Z1386,Z1386⟩,⟨(R u109 Z2326 109),Z6770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3272,(R (R Z7805 u40 40) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R Z774 u80 80),(R Z5266 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1023,Z5421,Z1023,Z1023⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨Z2773,(R (R Z7539 u40 40) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z294 u72 72),(R Z4538 u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1215 8),(R (R Z5574 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2230,(R (R Z6572 u40 40) u104 104),Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R Z7684 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),Z5129,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1424,(R Z5739 u96 96),Z1424,Z1424⟩,⟨(R u109 Z2361 109),(R Z6822 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6004,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7139,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4170,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z5462 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,Z6414,Z1996,Z1996⟩,⟨Z2797,(R Z7577 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4662 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1307,Z1307⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6612 u40 40) u104 104),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3051 u127 127),(R (R Z7711 u40 40) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z5183,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩,⟨⟨Z927,Z5328,Z927,Z927⟩,⟨Z1763,Z6088,Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R Z7237 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4243 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),Z5501,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2157,Z2157⟩,⟨Z2845,Z7630,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z441 65),(R Z4718 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5669 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u45 Z2303 45),Z6668,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,(R (R Z7770 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z682 16),(R Z5224 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩,⟨⟨Z969,(R Z5355 u103 103),Z969,Z969⟩,⟨Z1821,Z6167,Z1821,Z1821⟩,⟨Z2660,(R Z7341 u88 88),Z2660,Z2660⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,Z5399,Z1000,Z1000⟩,⟨(R Z1866 u104 104),Z6276,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,(R Z7505 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z4402,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5541 u96 96) u127 127),Z1200,Z1200⟩,⟨Z2199,(R (R Z6538 u40 40) u104 104),Z2199,Z2199⟩,⟨Z2965,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z512,Z5083,Z512,Z512⟩,⟨Z1401,(R (R Z5724 u96 96) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2331 45),(R (R Z6798 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3280,(R (R Z7809 u40 40) u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z781 16),Z5280,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z7111 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z5430 u127 127),Z1030,Z1030⟩,⟨(R Z1945 u40 40),(R (R Z6372 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2778,(R (R Z7543 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u8 Z1220 8),(R (R Z5581 u60 60) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,⟨Z3018,Z7688,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5140 u96 96) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2365 109),(R Z6827 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z4180 u60 60) u124 124),Z88,Z88⟩,⟨Z1095,(R Z5472 u127 127),Z1095,Z1095⟩,⟨(R u45 Z2084 45),Z6424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,(R (R Z7589 u40 40) u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4683 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1323,(R (R Z5644 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2269,(R (R Z6624 u40 40) u104 104),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7735,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5191 u60 60) u124 124) u127 127),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1491 93),Z5798,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u40 40),Z6883,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3464⟩,⟨⟨Z932,Z5334,Z932,Z932⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,⟨(R u113 Z2614 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4277,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z5518 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2176,(R Z6472 u88 88),Z2176,Z2176⟩,⟨(R Z2864 u40 40),(R Z7636 u88 88),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1359,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6694,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,(R (R Z7774 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z715,(R Z5234 u127 127),Z715,Z715⟩,⟨(R u93 Z1532 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z7003,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩,⟨⟨Z980,(R Z5363 u96 96),Z980,Z980⟩,⟨Z1828,Z6192,Z1828,Z1828⟩,⟨Z2670,(R (R Z7354 u40 40) u104 104),Z2670,Z2670⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z5405 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1870 u104 104),Z6286,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2757,(R (R Z7514 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4458 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1206,(R Z5560 u103 103),Z1206,Z1206⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨Z2979,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z533 u12 12),Z5088,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1409,(R (R Z5728 u96 96) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2335 45),Z6809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7814 u40 40) u104 104),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1624,Z5976,Z1624,Z1624⟩,⟨(R u49 Z2532 49),(R (R Z7120 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1950 u40 40),Z6388,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2782,Z7556,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z310 8),(R Z4586 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1255 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,⟨(R Z3024 u60 60),Z7698,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z557,(R Z5146 u96 96),Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5749 u96 96) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R (R Z6831 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3351⟩,⟨⟨Z905,Z5315,Z905,Z905⟩,⟨Z1736,(R Z6056 u88 88),Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z7152,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4202,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R Z5483 u103 103),Z1114,Z1114⟩,⟨(R u109 Z2121 109),Z6434,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),(R (R Z7605 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4698 u60 60) u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1342,(R Z5653 u96 96),Z1342,Z1342⟩,⟨(R u76 Z2277 76),Z6632,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3169,(R (R Z7743 u40 40) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5202,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6920 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3488⟩,⟨⟨Z941,(R Z5339 u127 127),Z941,Z941⟩,⟨Z1800,(R (R Z6140 u40 40) u104 104),Z1800,Z1800⟩,⟨Z2628,(R Z7320 u88 88),Z2628,Z2628⟩,Z3732⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4302 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨Z2182,(R Z6489 u88 88),Z2182,Z2182⟩,⟨Z2877,(R Z7642 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z486 76),(R Z5062 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1369,Z5698,Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z6708,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3233,Z7784,Z3233,Z3233⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5244 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R (R Z7014 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨Z988,(R Z5368 u96 96),Z988,Z988⟩,⟨Z1838,Z6208,Z1838,Z1838⟩,⟨(R Z2678 u124 124),(R (R Z7370 u40 40) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5414 u127 127),Z1008,Z1008⟩,⟨(R u109 Z1905 109),(R Z6356 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z7523 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z283,(R (R Z4503 u60 60) u124 124),Z283,Z283⟩,⟨(R u8 Z1211 8),Z5568,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2223,Z6561,Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R Z7671 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),(R Z5104 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1413,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R Z6818 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7830,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5298,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z7131,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R Z5458 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6402 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2786,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,(R (R Z6604 u40 40) u104 104),Z2244,Z2244⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7707 u40 40) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1483 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2396 45),(R (R Z6856 u40 40) u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3413⟩,⟨⟨Z921,(R Z5319 u103 103),Z921,Z921⟩,⟨Z1759,(R (R Z6072 u40 40) u104 104),Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R (R Z7207 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4234,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1121,Z5492,Z1121,Z1121⟩,⟨Z2150,(R Z6450 u88 88),Z2150,Z2150⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7609 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R (R Z4709 u60 60) u124 124),Z406,Z406⟩,⟨Z1348,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1348,Z1348⟩,⟨(R u76 Z2286 76),Z6648,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3182,(R (R Z7747 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5214 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5827 u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6972 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3495⟩,⟨⟨Z960,Z5348,Z960,Z960⟩,⟨Z1815,Z6155,Z1815,Z1815⟩,⟨Z2651,(R Z7334 u88 88),Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4318,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1173,(R Z5533 u96 96),Z1173,Z1173⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R u113 Z2921 113),(R Z7646 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5070 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1380,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R Z6736 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,(R (R Z7799 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z750,(R (R Z5260 u96 96) u103 103),Z750,Z750⟩,⟨(R u29 Z1556 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z7066,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩,⟨⟨Z992,Z5375,Z992,Z992⟩,⟨Z1852,Z6240,Z1852,Z1852⟩,⟨(R u49 Z2693 49),Z7490,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z997,Z5383,Z997,Z997⟩,⟨Z1860,(R (R Z6264 u40 40) u104 104),Z1860,Z1860⟩,⟨Z2742,(R Z7501 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z207 1),(R Z4378 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1197 u88 88),(R Z5538 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2196,Z6528,Z2196,Z2196⟩,⟨Z2946,(R Z7654 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z502,Z5079,Z502,Z502⟩,⟨Z1394,(R Z5720 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2328 109),Z6793,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3273,(R (R Z7806 u40 40) u104 104),Z3273,Z3273⟩⟩,⟨⟨Z776,(R (R Z5267 u96 96) u127 127),Z776,Z776⟩,⟨(R u29 Z1568 29),(R Z5868 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z7095 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,Z5425,Z1024,Z1024⟩,⟨Z1930,(R (R Z6369 u40 40) u104 104),Z1930,Z1930⟩,⟨Z2774,(R (R Z7540 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1217 8),(R Z5576 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2231,Z6574,Z2231,Z2231⟩,⟨Z2999,(R Z7685 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5135 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R (R Z5740 u60 60) u96 96) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2362 109),(R Z6823 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5306 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4175,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u40 40),Z6416,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2801,(R (R Z7580 u40 40) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4663 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R (R Z5635 u60 60) u124 124),Z1315,Z1315⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6614 u40 40) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3105,Z7730,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5184 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1488 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z6861 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3430⟩,⟨⟨Z928,(R Z5329 u96 96),Z928,Z928⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7259,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4244 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R Z5505 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2158,Z2158⟩,⟨Z2847,(R Z7633 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4722 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5677 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u45 Z2306 45),Z6672,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,(R (R Z7771 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z683 16),(R Z5227 u103 103),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1507 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z970,Z5358,Z970,Z970⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨Z2661,(R Z7342 u88 88),Z2661,Z2661⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R (R Z5400 u60 60) u124 124),Z1001,Z1001⟩,⟨(R Z1867 u104 104),Z6278,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,(R Z7506 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z4414,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,Z5544,Z1203,Z1203⟩,⟨Z2205,(R (R Z6540 u40 40) u104 104),Z2205,Z2205⟩,⟨(R Z2969 u60 60),(R (R (R Z7661 u40 40) u88 88) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z525,Z5084,Z525,Z525⟩,⟨Z1406,(R (R Z5725 u96 96) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6800,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3284,(R (R Z7810 u40 40) u104 104),Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5282 u60 60) u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5922 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z7114 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5434,Z1031,Z1031⟩,⟨(R Z1946 u40 40),Z6376,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2779,(R (R Z7544 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z300,(R (R Z4550 u96 96) u127 127),Z300,Z300⟩,⟨(R u8 Z1221 8),(R (R Z5584 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,⟨(R Z3021 u60 60),(R (R Z7689 u40 40) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z551,(R Z5141 u96 96),Z551,Z551⟩,⟨(R u76 Z1447 76),(R Z5745 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2382,(R Z6828 u88 88),Z2382,Z2382⟩,Z3335⟩,⟨⟨Z894,(R Z5312 u127 127),Z894,Z894⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R (R Z7149 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4187 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5474,Z1107,Z1107⟩,⟨(R u109 Z2110 109),Z6426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,(R (R Z7597 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4684 u60 60) u124 124),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1327,(R (R Z5647 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u76 Z2272 76),(R (R Z6625 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7738,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5194,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,(R (R Z6893 u40 40) u104 104),Z2467,Z2467⟩,Z3465⟩,⟨⟨Z933,Z5335,Z933,Z933⟩,⟨Z1789,(R Z6122 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z7308 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4280,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R Z5521 u96 96),Z1155,Z1155⟩,⟨Z2177,(R Z6476 u88 88),Z2177,Z2177⟩,⟨Z2867,(R Z7637 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R Z4727 u60 60) u124 124) u127 127),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1360,(R (R Z5690 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6696,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3228,(R (R Z7775 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R Z718 u80 80),Z5240,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z7007,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩,⟨⟨Z983,(R Z5364 u96 96),Z983,Z983⟩,⟨Z1832,Z6196,Z1832,Z1832⟩,⟨Z2673,(R (R Z7362 u40 40) u104 104),Z2673,Z2673⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z5408,Z1005,Z1005⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨Z2763,Z7516,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4459 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1207 8),(R Z5561 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2215,Z6546,Z2215,Z2215⟩,⟨Z2990,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),(R Z5091 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1410,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2337 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7816 u40 40) u104 104),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5290 u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u16 Z1625 16),Z5980,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2549 113),Z7128,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R Z5443 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1960,Z6392,Z1960,Z1960⟩,⟨Z2783,Z7565,Z2783,Z2783⟩⟩,⟨⟨Z320,(R (R Z4611 u60 60) u124 124),Z320,Z320⟩,⟨(R u29 Z1261 29),(R Z5603 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,⟨Z3041,Z7699,Z3041,Z3041⟩⟩,⟨⟨Z564,(R (R Z5147 u96 96) u127 127),Z564,Z564⟩,⟨(R u29 Z1470 29),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),Z6833,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3352⟩,⟨⟨Z906,(R Z5316 u96 96),Z906,Z906⟩,⟨Z1737,Z6060,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7156,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,Z5489,Z1116,Z1116⟩,⟨(R u109 Z2122 109),Z6440,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),(R (R Z7606 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4699 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1343,(R Z5654 u96 96),Z1343,Z1343⟩,⟨Z2279,Z6636,Z2279,Z2279⟩,⟨Z3176,(R (R Z7744 u40 40) u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5203,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),(R (R Z6951 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3489⟩,⟨⟨Z957,(R Z5341 u96 96),Z957,Z957⟩,⟨(R Z1812 u103 103),Z6142,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2644,Z7323,Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4304 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1170,Z5528,Z1170,Z1170⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7643 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z488 76),(R Z5065 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1370,(R (R Z5699 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R (R Z6723 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,Z7794,Z3234,Z3234⟩⟩,⟨⟨Z722,Z5252,Z722,Z722⟩,⟨Z1553,(R Z5859 u127 127),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z7020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3543⟩,⟨⟨Z989,(R (R (R Z5370 u60 60) u96 96) u124 124),Z989,Z989⟩,⟨Z1846,Z6216,Z1846,Z1846⟩,⟨(R Z2679 u124 124),(R (R Z7375 u40 40) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z5415 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u109 Z1906 109),Z6360,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z7525,Z2770,Z2770⟩⟩,⟨⟨Z290,(R (R Z4504 u60 60) u124 124),Z290,Z290⟩,⟨Z1212,(R (R Z5569 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R Z7672 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z5110,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1414,(R Z5736 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2358 109),(R Z6819 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5996,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7135,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5459 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R Z6404 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R Z7572 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5616 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2247,(R (R Z6606 u40 40) u104 104),Z2247,Z2247⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7708 u40 40) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5175 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),(R (R Z6857 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3417⟩,⟨⟨Z922,Z5320,Z922,Z922⟩,⟨Z1760,Z6074,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z7218,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R (R Z5496 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2151,(R Z6452 u88 88),Z2151,Z2151⟩,⟨Z2840,(R (R Z7610 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4710 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z5661 u96 96),Z1349,Z1349⟩,⟨(R Z2289 u124 124),Z6656,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3195,Z7752,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5217,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5828 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨Z962,(R (R Z5349 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1817 u103 103),Z6156,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2652 u60 60),(R (R (R Z7335 u40 40) u88 88) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4330,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1186,(R (R Z5534 u96 96) u103 103),Z1186,Z1186⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R Z7650 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z497 76),Z5074,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1383,(R Z5713 u96 96),Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z6740 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3266,(R (R Z7800 u40 40) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R Z771 u80 80),(R Z5261 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),Z5864,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z7082,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3566⟩,⟨⟨Z993,Z5376,Z993,Z993⟩,⟨Z1853,Z6242,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7492,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23084 ok23084)
