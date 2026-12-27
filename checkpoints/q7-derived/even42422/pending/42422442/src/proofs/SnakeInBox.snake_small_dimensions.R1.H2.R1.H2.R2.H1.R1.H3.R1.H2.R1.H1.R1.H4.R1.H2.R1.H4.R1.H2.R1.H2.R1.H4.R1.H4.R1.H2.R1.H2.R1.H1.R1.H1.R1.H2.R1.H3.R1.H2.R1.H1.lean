import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9371810772940340330536) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 1130533261190987832) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 9445561718239270469668) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083657170948) (lf 3178869) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 138551351017536) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789254) (lf 6051171642093026263048) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68726792478797) (lf 8560172056890246201400) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944596496403) (lf 95668786282536) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189365801) (lf 1130512367516958732) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 8781713103371979554824) (lf 14430150867) (lf 14430150867)) (lf 1135041811574325428)) (node (node (lf 1253401) (lf 7084333434206809341976) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1130512368188047382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 9445561709443177447444) (lf 2056413) (lf 2056413)) (lf 141304359002305))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613892) (lf 7896026213243641315372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228309023) (lf 1130538759554515012) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1098969576328527910) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 129752774959212) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 9002677715489687502856) (lf 15638012101) (lf 15638012101)) (node (lf 1040495) (lf 9445777908613570691140) (lf 1040495) (lf 1040495))) (node (node (lf 99516339658901) (lf 139649520484396) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 738675560569667598) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 8707691942095406694412) (lf 14832803989) (lf 14832803989)) (lf 1144050110474928310)) (node (node (lf 12416393367) (lf 7379454319987958022172) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1130512369127571492) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321693) (lf 747680004737122326) (lf 6510321693) (lf 6510321693)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 1130533264412213352) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 9445795906519405789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 105563317338136) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 85221278351368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128656552321162) (lf 747672308155727880) (lf 128656552321162) (lf 128656552321162)) (node (lf 8657952873) (lf 9445804931310846591046) (lf 8657952873) (lf 8657952873))) (node (node (lf 17044108140551) (lf 117660629778496) (lf 17044108140551) (lf 17044108140551)) (node (lf 101716973625493) (lf 1107970730014720014) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 747675606690611214) (lf 16577650899) (lf 16577650899)) (lf 114852675792889672121417788)) (node (node (lf 1946329101) (lf 6346436652957855711262) (lf 1946329101) (lf 1946329101)) (node (lf 864792845361676440) (lf 1130533259983028262) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826911) (lf 9445615753738217619478) (lf 1826911) (lf 1826911)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 105565330604086) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565911115726917) (lf 1130538762238869612) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 128108608430249) (lf 1153029265336860720) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86871016292486) (lf 116558702215196) (lf 86871016292486) (lf 86871016292486)) (node (lf 25841409253391) (lf 1107970729612066824) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 7231952413996934955016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056519836713138)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 1062934734143586324) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101239497) (lf 738671705970737172) (lf 15101239497) (lf 15101239497)) (lf 9445881521099734106302)) (node (node (lf 855771350710796430) (lf 7379472340983537303592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 138004279394352) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 6789149506826970382372) (lf 17114587295) (lf 17114587295)) (lf 3309861)))) (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 10773348927599102173188) (lf 9298077839840896450600) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12685058221) (lf 1153059505665212472) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 9002902910864219226148) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 138551887888456) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8707502788712033533960) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 9445777902016500924472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 112161460944936) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 1130533258238197772) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 9003083039456151584776) (lf 14430134419) (lf 14430134419)) (lf 65427854778423)) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 1130533258909286422) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 9076689878363098628116) (lf 2056415) (lf 2056415)) (lf 141304291885248))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012546469894) (lf 7527172396562072010796) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523341855) (lf 1130531063107223622) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 9445561719338782097446) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981860438154) (lf 698134917183275016) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595131529) (lf 7305586267904576503816) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 9445795923012080205892) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 138550143057966) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864371) (lf 137998239137806) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 9003056020057410568204) (lf 121510330671253) (lf 121510330671253)) (lf 1040507)) (node (node (lf 12416393353) (lf 7896026204447548293148) (lf 12416393353) (lf 12416393353)) (node (lf 101717107974313) (lf 1153059504323035172) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 828744798566744086) (lf 8389369933) (lf 8389369933)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583082487942) (lf 7084369478396991160372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8657575985) (lf 1130537662458789992) (lf 8657575985) (lf 8657575985)) (node (lf 15638257831) (lf 882806686598234160) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 1245208) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 882790748243132424) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 8707610875103090622472) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315726385) (lf 9076861061328427384936) (lf 7315726385) (lf 7315726385))) (node (node (lf 30238650327059) (lf 139650862661696) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 1130485979774369812) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 1044913185855242254) (lf 16577650887) (lf 16577650887)) (lf 9445872513900345000124)) (node (node (lf 103914386137229) (lf 98966650126366) (lf 103914386137229) (lf 103914386137229)) (node (lf 516123) (lf 1130537658029604902) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 8707908120375079010326) (lf 6510338079) (lf 6510338079)) (lf 3162391))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 117659958689846) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276964864197) (lf 1130537662861443182) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1049465172316979368) (lf 1107994367903711280) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206178758790) (lf 139648446742556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 698136016963354636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6375923727) (lf 9445561702846107680776) (lf 6375923727) (lf 6375923727)) (lf 64329148440629)) (node (node (lf 118208171532435) (lf 7084252369413516525592) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 1130538756333289492) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159665344712) (lf 8707610881700160389140) (lf 123159665344712) (lf 123159665344712)) (lf 2105473)) (node (node (lf 8191210140077751713934) (lf 7379481348182792060968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 138004682096688) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 9445480653445977653284) (lf 17248821471) (lf 17248821471)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 1130531062973005892) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 9076861023945032040484) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044928033423917192) (lf 139651667968076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512069) (lf 6124985639985762959368) (lf 13490512069) (lf 13490512069)) (node (lf 139104127393965) (lf 9076897063737167347768) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477613) (lf 1130537656284774412) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 8707529812508821061644) (lf 51132995510293) (lf 51132995510293)) (lf 140204310421687)) (node (node (lf 3825410069) (lf 105563317338136) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558569) (lf 1130538756467507222) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 9003074038853966594068) (lf 1728667) (lf 1728667)) (lf 141304157438144))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 138550008840236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114341567) (lf 1130534361642156102) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 8707755006783841157158) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403964965) (lf 698139315229851656) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 738665108900970504) (lf 15638012041) (lf 15638012041)) (node (lf 1144045712696983726) (lf 8707908146763358076998) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 1130511268139532302) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 666610813397794830) (lf 65426781003847) (lf 65426781003847)) (lf 2089211)) (node (node (lf 253979) (lf 7822284264148849655836) (lf 253979) (lf 253979)) (node (lf 101717107875993) (lf 1130504672680280102) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305037) (lf 1107967979624464406) (lf 15101305037) (lf 15101305037)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 1153059508886437992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1098979471933243440) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 92369446043676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1044920334828765192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480331) (lf 882780298319101960) (lf 15906480331) (lf 15906480331)) (node (lf 1657395038999380016) (lf 9445804952201567518828) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 84022336846697872777953286) (lf 1671244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 137998641790996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9445624756539425865742) (lf 135804116066455) (lf 135804116066455)) (lf 70927023792239)) (node (node (lf 990895282651873428) (lf 116558836432926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 1153059504457252902) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 9076861016248450646038) (lf 1040479) (lf 1040479)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 138550679928886) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276964839556) (lf 1153059509289091182) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925227) (lf 1153049056546455600) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 100066161770526) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 1130485979237498892) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754990080014) (lf 8707754990291166740488) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 13724904574675183108148)) (node (node (lf 118209782210711) (lf 6198817661073102192664) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 1130494776001740822) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159531028632) (lf 891794094777827348) (lf 123159531028632) (lf 123159531028632)) (lf 8658083937)) (node (node (lf 4362330137) (lf 7084369471799921393704) (lf 4362330137) (lf 4362330137)) (node (lf 4362575917) (lf 138005219033136) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 1044925280483147812) (lf 942181) (lf 942181)) (lf 3375405)))) (node (node (node (node (lf 80273610948740) (lf 3375425) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229436549) (lf 7379508371979579588652) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 1130534361507938372) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 9445840941416167948324) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 7305577260705321746440) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413930401964) (lf 9445624786226239815748) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 1153059502712422412) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 7305649320498383061004) (lf 14295916741) (lf 14295916741)) (lf 1144050111280365782)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 90170355744804) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 9445831925420820168724) (lf 1810525) (lf 1810525)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 1130538759688732742) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 9076843010646034153510) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 94568200896536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 738675560167014408) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 8707601867903835865096) (lf 5167996939) (lf 5167996939)) (node (lf 1144045712696983726) (lf 8781713137456840015942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 1490998) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1130531059349127182) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 8781325797102559870990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 70926889558125)) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 1130512369261789222) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832803997) (lf 8560117995003019984918) (lf 14832803997) (lf 14832803997)) (lf 3195149))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061863) (lf 123157382692916) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044942872669356080) (lf 1908841) (lf 1908841))) (node (node (lf 3154370575) (lf 100066027552796) (lf 3154370575) (lf 3154370575)) (node (lf 1433647) (lf 1071941932593037320) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 1071931485487235080) (lf 15906480325) (lf 15906480325)) (node (lf 16443662515) (lf 9445840982098098176110) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279848181766) (lf 1835104) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 891797948303196180) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150809) (lf 9445804900524521013262) (lf 14430150809) (lf 14430150809)) (lf 115457101795695841518534718)) (node (node (lf 2080563215) (lf 139648580960286) (lf 2080563215) (lf 2080563215)) (node (lf 1564851) (lf 138001863180336) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 9076897045045469675542) (lf 17114603743) (lf 17114603743)) (lf 3178789))) (node (node (node (lf 9740205143286557491204) (lf 3375473) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335525) (lf 116561118134336) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858438) (lf 1153059509825962102) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726059) (lf 1108019656671526960) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 1294366) (lf 14161207443) (lf 14161207443)) (node (lf 1071952929991475342) (lf 137998104920076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1671368) (lf 8707908112678497615880) (lf 1671368) (lf 1671368)) (lf 1135041812513980628)) (node (node (lf 7896026205551489900690) (lf 92369177608216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 1130504671606538262) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1153002877057630228) (lf 778315) (lf 778315)) (lf 8658067521)) (node (node (lf 6509797401) (lf 7379562412976084877352) (lf 6509797401) (lf 6509797401)) (node (lf 8389107765) (lf 1130512370469748792) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1107975676205858852) (lf 1925349) (lf 1925349)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 7896107275837910876200) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 1130534360702631992) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 8707745998485074772004) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 92919001325703) (lf 3195253) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 139650862661696) (lf 128104447402121) (lf 128104447402121)) (node (lf 126458200121478) (lf 6124958618387998687240) (lf 126458200121478) (lf 126458200121478)) (node (lf 8389501005) (lf 9445615772429915291704) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465171) (lf 100066832859176) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 1044920335097200652) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309199059) (lf 9003074032256896827400) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 1677910037) (lf 9371729699350954491928) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 1044920335768289302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 8707745989688981749780) (lf 1810587) (lf 1810587)) (lf 141304358772929))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 7527136367765052981292) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341879) (lf 1153029267149291588) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 1107976775717486630) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 130852286586990) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 9445399573259522048008) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 8781713136357328388164) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525703317) (lf 105564793733166) (lf 117108525703317) (lf 117108525703317)) (node (lf 1089971177462849682) (lf 747682759824424974) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16443416773) (lf 8707745985290935238668) (lf 16443416773) (lf 16443416773)) (lf 9372058511608756486326)) (node (node (lf 101715094446217) (lf 7527046286976412385308) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 1044925283906158628) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241820749) (lf 7305658333195195957270) (lf 6241820749) (lf 6241820749)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3490127) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 117659421818926) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362543153) (lf 1071984265065775208) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 9445804913718660546598) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 109961363914776) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 137997836484616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 9076897071433748742214) (lf 7449944113) (lf 7449944113))) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 1130538755930636302) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 8560036925811680657422) (lf 14430134423) (lf 14430134423)) (lf 114852565098911132447113276)) (node (node (lf 4093878285) (lf 6420223629252828135454) (lf 4093878285) (lf 4093878285)) (node (lf 499763) (lf 1071947981182058534) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 8560181045397803286550) (lf 6510338135) (lf 6510338135)) (lf 3391763))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 7896107283534492270646) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512800755716) (lf 1153051257381847148) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474212521) (lf 1044943972181000240) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95667109314694) (lf 123155772080156) (lf 95667109314694) (lf 95667109314694)) (node (lf 34637770711055) (lf 1130538755527983112) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449698375) (lf 7305739390291907379208) (lf 7449698375) (lf 7449698375)) (lf 2007157)) (node (node (lf 118208171548823) (lf 5829873772398985314328) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 1071941933398343700) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239449) (lf 8707601874500905631764) (lf 15101239449) (lf 15101239449)) (lf 9445881521099733975230)) (node (node (lf 999886538786652302) (lf 7527046293573482151976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 129752774836272) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 3326245)))) (node (node (node (node (lf 1161938600137375748) (lf 3277113) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 116559507521576) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12685058205) (lf 891820488761327684) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 9445624768634053771300) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3277175) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 139651399532616) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 9002650693891923230728) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 9076861034940148318264) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 1071941932861472780) (lf 4362477615) (lf 4362477615)) (node (lf 1089988771796639890) (lf 9445804897225986129928) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13798732086116386258998)) (node (node (lf 3825410071) (lf 7084369463003828371480) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558581) (lf 1071941933532561430) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 9445624759837960749076) (lf 1826971) (lf 1826971)) (lf 1157564759124213952))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109426215) (lf 8265060173910305767468) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953575607) (lf 1062958374113345606) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 8707745999584586399782) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1130480481410842632) (lf 1417261) (lf 1417261)) (node (lf 1908937) (lf 8707538817509052563464) (lf 1908937) (lf 1908937)) (node (lf 140203773485231) (lf 9445804930211334963268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626117) (lf 139649654702126) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 828747553117241358) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9076842996352382992396) (lf 134704470204565) (lf 134704470204565)) (lf 1007731)) (node (node (lf 828746454143238280) (lf 100066027552796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 91269867372582) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 882787994900496406) (lf 6241755165) (lf 6241755165)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981128999046) (lf 7896026217641687826484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 96718788228421268288241712) (lf 1108013062084804712) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577847527) (lf 891813885987192880) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095354028164) (lf 138548666662936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884109) (lf 1130511267736879112) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601153036) (lf 9002758780282980319240) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8657936433) (lf 9076897090125446414440) (lf 8657936433) (lf 8657936433))) (node (node (lf 47830836371475) (lf 1638472) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 738675560972320788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 1152999578522746894) (lf 14430036119) (lf 14430036119)) (lf 9445872513899808129212)) (node (node (lf 121506572181645) (lf 7084369466302363254814) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 1107976778201088038) (lf 417835) (lf 417835)) (node (lf 778327) (lf 9076843001849941131286) (lf 778327) (lf 778327)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 9298122883533751631926) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965060) (lf 1108016360619688046) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1049465172316979368) (lf 1153030364848504880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 92369580261406) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 698139315498287116) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 8707745983091911983112) (lf 7449665551) (lf 7449665551)) (lf 68727329169461)) (node (node (lf 118209782145171) (lf 7379400274593406222360) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669491) (lf 1153059503249293332) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159665344664) (lf 9002758786880050085908) (lf 123159665344664) (lf 123159665344664)) (lf 8658083965)) (node (node (lf 2080612377) (lf 7379508369780556333096) (lf 2080612377) (lf 2080612377)) (node (lf 2056347) (lf 134150821412912) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 828752495148138532) (lf 1843421) (lf 1843421)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 139649252048936) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091037) (lf 1062957274601717828) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 9445795905419894161444) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 123159530176596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646791) (lf 666607514862911496) (lf 1646791) (lf 1646791)) (node (lf 1135037413930598604) (lf 9445840952411284226104) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371656237060) (lf 100067101294636) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 1107970729880502284) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 9445408582657800060940) (lf 64327135043605) (lf 64327135043605)) (lf 140204310323415)) (node (node (lf 31337759285257) (lf 9371810764144247308312) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 1153006726825377814) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 9076861015148939018260) (lf 2056395) (lf 2056395)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 7084369475098456277038) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 1098987171132375110) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 9445624769733565399078) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350181) (lf 1130484879457419272) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 6789140484234552836104) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 9003056051943247773766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822122132367603810436) (lf 1474612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 891797947900542990) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 6124994650483552600078) (lf 47834326425623) (lf 47834326425623)) (lf 2056435)) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 106115288703145) (lf 882796796832153638) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980386013) (lf 1153003976569258006) (lf 16980386013) (lf 16980386013)) (lf 3391755))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 109963242962996) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922748) (lf 1071986464089030764) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1107986671322202160) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707908) (lf 94568469331996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877763674252) (lf 1130531058946473992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980237) (lf 891787497708060680) (lf 13758980237) (lf 13758980237)) (node (lf 7986913395) (lf 9076897092324469669996) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517438318590189256710) (lf 138552156323916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 1130504671472320532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 9076842997451894620174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634747998)) (node (node (lf 990895282651873420) (lf 117658348077086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 101165472088112) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 9445795897723312766998) (lf 778271) (lf 778271)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 139650191573046) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 1108019656671526939) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1108015258624950320) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 105563719991326) (lf 12013707411) (lf 12013707411)) (node (lf 131404458745999) (lf 738675560435449868) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101173961) (lf 9002902895471056437256) (lf 15101173961) (lf 15101173961)) (lf 139104664576181)) (node (node (lf 118209782145159) (lf 6420178589958019465240) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 85222217875478) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 1044916484390125588) (lf 761939) (lf 761939)) (lf 8658083905)) (node (node (lf 6509813785) (lf 7379517376979811090472) (lf 6509813785) (lf 6509813785)) (node (lf 8389140541) (lf 140754333728816) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 1062939679261065252) (lf 942183) (lf 942183)) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 7527082324569524437036) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362592287) (lf 1098986071620747332) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 828753594659766310) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 8559955857719852957704) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 8707908145663846449220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 698139315632504846) (lf 12148170899) (lf 12148170899)) (node (lf 16443416787) (lf 828739301008605196) (lf 16443416787) (lf 16443416787)) (lf 1144050111280365750)) (node (node (lf 101715094462613) (lf 6346436651858344083484) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 828752501791981604) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 9445840932620074926100) (lf 6510321749) (lf 6510321749)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 7379562416274619760686) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 1153030366660919366) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 9445777892120896274470) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121271134789636) (lf 95667712540696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 59926403915789) (lf 1130493675550572552) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 8781388844198808289288) (lf 876619) (lf 876619)) (node (lf 7449976937) (lf 9003074066341757288518) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957885309060) (lf 138550679928886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573477) (lf 1062934733740933134) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996332616565440534) (lf 6125057700878335901710) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 114852675792889672658419804)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 1044926383417786406) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 9445561710542689075222) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663433) (lf 7379562420672666271798) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 1108015258624950299) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 1062957271447273520) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9961448981879698046982) (lf 105563585773596) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 1130534357481406472) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 1098953083654111240) (lf 13758931085) (lf 13758931085)) (lf 16577880275)) (node (node (lf 87421443301523) (lf 139653010145376) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 1130512368053829652) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255881) (lf 6789077440436839301140) (lf 15101255881) (lf 15101255881)) (lf 141304358953199)) (node (node (lf 86441664369572064459407374) (lf 6420241649148895789096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 108862053597232) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 9445831926520331796502) (lf 15101321375) (lf 15101321375)) (lf 3195173))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92919941079177) (lf 9371900858127027437632) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129735) (lf 630578717843881992) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040943819) (lf 1153055653616320560) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 138549069316126) (lf 14161436819) (lf 14161436819)) (node (lf 1071961176664260750) (lf 882790748511567884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1835212) (lf 9003056017858387312648) (lf 1835212) (lf 1835212)) (lf 1135041812513980596)) (node (node (lf 7896026202252887867526) (lf 7527046284777389129752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 882790749182656534) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 7231952420594004721684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70926889394241)) (node (node (lf 6510092317) (lf 8265006128515753967656) (lf 6510092317) (lf 6510092317)) (node (lf 4094009373) (lf 1044936279022436408) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1153011673150652452) (lf 1990885) (lf 1990885)) (lf 3211569))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 10773132750418941878276) (lf 109962437656616) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953559197) (lf 1130537659237564472) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 9445615761434799013924) (lf 1876069) (lf 1876069))) (node (node (lf 92919001325701) (lf 3309941) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 117661166649416) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 639585917098639368) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 9445624779629170049080) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 1130531059214909452) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 9076861008551869251592) (lf 14295916691) (lf 14295916691)) (lf 69826975162455)) (node (node (lf 13745439023113) (lf 7084360455804573614104) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1130531059885998102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9002893894868871446548) (lf 1827027) (lf 1827027)) (lf 141304224555201))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 1153059506470518852) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 1153012772662280230) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 138005084799003) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 6124994647185017716744) (lf 15638012101) (lf 15638012101)) (node (lf 909359) (lf 9003074065242245660740) (lf 909359) (lf 909359))) (node (node (lf 99516071190661) (lf 109962840309806) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1130494775464869902) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 8707754992490189996044) (lf 14295802005) (lf 14295802005)) (lf 2056315)) (node (node (lf 10268876937) (lf 94568469331996) (lf 10268876937) (lf 10268876937)) (node (lf 11511056563710483300376) (lf 1062939682415673380) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369941) (lf 8707610882799672016918) (lf 8389369941) (lf 8389369941)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800968704134) (lf 138550143057966) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 70922862534705) (lf 1130534363923857512) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577798375) (lf 9076897053841562697766) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 116558433779736) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 828747552714588168) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 7305658325498614562824) (lf 59928551661581) (lf 59928551661581)) (node (lf 8657952817) (lf 9445831952908610863174) (lf 8657952817) (lf 8657952817))) (node (node (lf 47830836387863) (lf 1572928) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 1153059502846640142) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038151) (lf 8707610878401625505806) (lf 14967038151) (lf 14967038151)) (lf 141304224719085)) (node (node (lf 6241361933) (lf 7527046288075924013086) (lf 6241361933) (lf 6241361933)) (node (lf 516147) (lf 1130534359494672422) (lf 516147) (lf 516147)) (node (lf 794719) (lf 9076689879462610255894) (lf 794719) (lf 794719)) (lf 3195157))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061861) (lf 109963377180726) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910847266820) (lf 1153059509154873452) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 128108541542600) (lf 1062958370958917680) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95668115988618) (lf 1277980) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026049777679) (lf 1153006725885853704) (lf 61026049777679) (lf 61026049777679)) (node (lf 5033746447) (lf 8560117987306438590472) (lf 5033746447) (lf 5033746447)) (lf 68727329415253)) (node (node (lf 100615582834823) (lf 6198808653873847435288) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 1130537656821645332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295834777) (lf 9002749779680795328532) (lf 14295834777) (lf 14295834777)) (lf 9445881521099197104318)) (node (node (lf 999903581552459926) (lf 9297933724652820332584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056371) (lf 138004547862576) (lf 2056371) (lf 2056371)) (node (lf 1585337444088922204) (lf 8707610890496253411364) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 1130512371275055172) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 9003056033251550101540) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309476966532) (lf 3309943) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828755251310133384) (lf 9298113888429124780108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 5534689829625983565832) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 9445795916415010439224) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83417800140907063963435012) (lf 139649252048936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 1130534357749841932) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 9445831918823750402056) (lf 1744981) (lf 1744981)) (lf 13798700558169410289718)) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 1130534358420930582) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 8707908119275567382548) (lf 1728715) (lf 1728715)) (lf 1157564759124213952))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 112161729380396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575599) (lf 1130533262130511942) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 9445615762534310641702) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3473791) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131685) (lf 698136016694919176) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646729) (lf 9445408580458776805384) (lf 1646729) (lf 1646729)) (node (lf 140203773452463) (lf 9445831951809099235396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 1130504671069667342) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 9076861010750892507148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007723)) (node (node (lf 1269787) (lf 9297978754052024352796) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 137999849750566) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369885) (lf 891795194289455126) (lf 8389369885) (lf 8389369885)) (lf 3260681))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 100067638165556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115624304824) (lf 1130538761970434152) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1044936275599491120) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 891797947497889800) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601103884) (lf 9445480638052814864392) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8657903665) (lf 9445840978799563292776) (lf 8657903665) (lf 8657903665))) (node (node (lf 47832446984211) (lf 116561923440716) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 1130494775867523092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 9445561706144642564110) (lf 16577650839) (lf 16577650839)) (lf 9335178535360133824700)) (node (node (lf 846763051944411276) (lf 100066161770526) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 1130538757541249062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 9445777883324803252246) (lf 8523604055) (lf 8523604055)) (lf 3326231))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 9371909859828724056118) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649892996) (lf 1130538762373087342) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108541313192) (lf 1062977062656868400) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1543675923) (lf 94568603549726) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971407) (lf 1130484879725854732) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504262754990112838) (lf 9076680864566774104072) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 64328208916533)) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 738675561106538518) (lf 105015777091751) (lf 105015777091751)) (node (lf 117661972889752) (lf 828743699055116308) (lf 117661972889752) (lf 117661972889752)) (lf 70927023841377)) (node (node (lf 4362330141) (lf 7822230227550390878248) (lf 4362330141) (lf 4362330141)) (node (lf 9224227824150015983770) (lf 138005084799024) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2105569) (lf 882795691481890852) (lf 2105569) (lf 2105569)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 6641611587432091074604) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 1130533261996294212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564517) (lf 9445804912619148918820) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1044936279962468488) (lf 139652204838996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012103) (lf 6789068426640514777096) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413930598572) (lf 8707755023276515573828) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681343016) (lf 1130538755796418572) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544200348022960848916) (lf 738667307924226060) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310323383)) (node (node (lf 3825410057) (lf 109961363914776) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 1153059503383511062) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 9445795896623801139220) (lf 1663131) (lf 1663131)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 7379517380278345973806) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 1130537660177088582) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 8707908129171172032550) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997285959254020) (lf 86871619387416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 698140414741495816) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 7305649318299359805448) (lf 630859) (lf 630859)) (node (lf 139654017663150) (lf 9076843028238220197958) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957885309074) (lf 138550545711156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 1130512367651176462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 675618012652552206) (lf 52232641372183) (lf 52232641372183)) (lf 2056427)) (node (node (lf 221195) (lf 7822338307344378200092) (lf 221195) (lf 221195)) (node (lf 106115288703129) (lf 1130511269750145062) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 7231952421693516349462) (lf 15101304989) (lf 15101304989)) (lf 3457291))) (node (node (node (lf 4764852231) (lf 3440987) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 7822338320538517733428) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922744) (lf 1130534364192292972) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 1153022668266995760) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1062934733338279944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1044909887320358920) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 9445831973799331790956) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279848181778) (lf 1736788) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857885867424645268) (lf 882790749048438804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255893) (lf 9076861011850404134926) (lf 15101255893) (lf 15101255893)) (lf 115457138711704186634616894)) (node (node (lf 8117414155484147122316) (lf 9371954882630858309662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 138001057775664) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9076870023447705403414) (lf 8523603999) (lf 8523603999)) (lf 3473695))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 109964048269376) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839069255) (lf 1130538762775740532) (lf 5839069255) (lf 5839069255)) (node (lf 16040960235) (lf 1153051255569743920) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 116558836432926) (lf 14161191059) (lf 14161191059)) (node (lf 855780147877691534) (lf 747682759690207244) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034056904) (lf 9076689871766028861448) (lf 15034056904) (lf 15034056904)) (lf 139104664461493)) (node (node (lf 6715326495144419672198) (lf 86871619387416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 137998776008726) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 1062930883168043028) (lf 761931) (lf 761931)) (lf 70927023611969)) (node (node (lf 6510092319) (lf 7896026211044618059816) (lf 6510092319) (lf 6510092319)) (node (lf 4094074925) (lf 1130511270958104632) (lf 4094074925) (lf 4094074925)) (node (lf 1594336947366314084) (lf 1071946878650023972) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457325)))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 1026919682631073957) (lf 7822230229749414133804) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523358271) (lf 1130537660042870852) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 882796790993518630) (lf 15638241477) (lf 15638241477))) (node (node (lf 80396297311661228071944203) (lf 3441021) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154468875) (lf 85221547401228) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 8707529810309797806088) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 9003056050843736145988) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108525670547) (lf 1409068) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 698140415144149006) (lf 16308936883) (lf 16308936883)) (node (lf 14295916693) (lf 882782497342357516) (lf 14295916693) (lf 14295916693)) (lf 1144050111280234678)) (node (node (lf 10268893333) (lf 6420223628153316507676) (lf 10268893333) (lf 10268893333)) (node (lf 35737953443865) (lf 882795697320525860) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 738672805482364950) (lf 6510321741) (lf 6510321741)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 105564793733166) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114325151) (lf 1153059506604736582) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 9003074048749571244070) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 98966247473176) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 747682759421771784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 614411) (lf 9002749773083725561864) (lf 614411) (lf 614411)) (node (lf 8657952877) (lf 9076861042636729712710) (lf 8657952877) (lf 8657952877))) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 1071941932995690510) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 738668407435853838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792889672658419772)) (node (node (lf 1269899) (lf 138548935098396) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 1130531060959739942) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832738461) (lf 7305793441184017317910) (lf 14832738461) (lf 14832738461)) (lf 3260685))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128487) (lf 7527136373262611120182) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042086981) (lf 1108015261108060268) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047028777) (lf 1098986069003108400) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911371) (lf 109961632350236) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060967) (lf 1098963530357309448) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480269) (lf 1107960283043069960) (lf 15906480269) (lf 15906480269)) (lf 16577880243)) (node (node (lf 100615582834835) (lf 2064508) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 1044920335634071572) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101255833) (lf 8707538824106122330132) (lf 15101255833) (lf 15101255833)) (lf 140204310388959)) (node (node (lf 105014031999119) (lf 6641602578033813061672) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 138001997414448) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 9445840933719586553878) (lf 17114587351) (lf 17114587351)) (lf 3227941))) (node (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 117660629778496) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661167575174) (lf 8707493781512778776584) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943787) (lf 1153056753127964720) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 1130511268005314572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1835208) (lf 9076842994153359736840) (lf 1835208) (lf 1835208)) (lf 1135041812513849524)) (node (node (lf 7896026205551489900678) (lf 94568200896536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 1130511268676403222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 7305739396888977145876) (lf 1827037) (lf 1827037)) (lf 8657838145)) (node (node (lf 6510092313) (lf 105564391079976) (lf 6510092313) (lf 6510092313)) (node (lf 8389107757) (lf 1130531062167699512) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 8560118002699601379364) (lf 1925351) (lf 1925351)) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 10773348923201055662084) (lf 9371846801737359360040) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16980123837) (lf 1130538758749208632) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 8707755005684329529380) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 3342709) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 123158724870216) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 8559928836122088685576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 9076843020541638803512) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 1062934733606715404) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309215443) (lf 9445795890026731372552) (lf 16309215443) (lf 16309215443)) (lf 69826975031351)) (node (node (lf 31337759301653) (lf 7822230218754297856024) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 1062934734277804054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 8707754996888236507156) (lf 1827019) (lf 1827019)) (lf 141304291885280))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 105564659515436) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 1044943975603830854) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 8560118003799113007142) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 135250333098102) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 6789077433839769534472) (lf 13490495625) (lf 13490495625)) (node (lf 8523735143) (lf 9076861041537218084932) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235077) (lf 1425454) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 85221681004558) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416725) (lf 9445624755439914237964) (lf 16443416725) (lf 16443416725)) (lf 1024123)) (node (node (lf 12416393365) (lf 7822230220953321111580) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719541) (lf 1071946881670430756) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 9445480645749396258838) (lf 6241820701) (lf 6241820701)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 1035927981531660455) (lf 139649654702126) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8657575993) (lf 1099005862830047336) (lf 8657575993) (lf 8657575993)) (node (lf 15638257863) (lf 9445840942515679576102) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 1130504670667014152) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 8560036922513145774088) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8657936489) (lf 9445840960107865620550) (lf 8657936489) (lf 8657936489))) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859460773) (lf 698140415546802196) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038103) (lf 9445480641351349747726) (lf 14967038103) (lf 14967038103)) (lf 9445872513900345131228)) (node (node (lf 85837127663780156267462668) (lf 7822230222052832739358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 1098969578946330662) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 9445624760937472376854) (lf 8523620447) (lf 8523620447)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 116560447045686) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565911115702276) (lf 1099009161364930670) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108541542568) (lf 1098987168514752560) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95668115988614) (lf 138548935098396) (lf 95668115988614) (lf 95668115988614)) (node (lf 91277957943850287122169894) (lf 1153059502443986952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449862215) (lf 8707691939896383438856) (lf 7449862215) (lf 7449862215)) (lf 68727329415221)) (node (node (lf 100615985488019) (lf 6346382606463792283672) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 1107970730417373204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101141145) (lf 747678905225494548) (lf 15101141145) (lf 15101141145)) (lf 9408965512754617893054)) (node (node (lf 999903581552459918) (lf 6715398561528040243240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 130852286480432) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 9002758795676143108132) (lf 1843423) (lf 1843423)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 1044942876092203076) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 9445777891021384646692) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 3342711) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1044936279962468516) (lf 123158993305676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512069) (lf 6051198663690790535176) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590605) (lf 9445804923614265196600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371656237074) (lf 95669054717996) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 1098963530625744908) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 9445840926023005159432) (lf 46734814781461) (lf 46734814781461)) (lf 13798732086115580952630)) (node (node (lf 1677893641) (lf 7822284261949826400280) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 1130537656955863062) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 9076843000750429503508) (lf 2056403) (lf 2056403)) (lf 141304291655872))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192706764806) (lf 116559775957036) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953575583) (lf 1071965573368102982) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3506559) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741897609229) (lf 1130481580922486792) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 6125057697579801018376) (lf 15638012041) (lf 15638012041)) (node (lf 139654017663206) (lf 9445840959008353992772) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136348821) (lf 112162266251316) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864357) (lf 882790748645785614) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 9445795892225754628108) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 237595) (lf 7379562406379015110684) (lf 237595) (lf 237595)) (node (lf 106115288719513) (lf 828753601303609382) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 1044917583901753366) (lf 15101305045) (lf 15101305045)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 7822284277342989189172) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1153049058358591592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1062950674377408560) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 86871887822876) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877763674276) (lf 1130512367248523272) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980293) (lf 828737101985349640) (lf 13758980293) (lf 13758980293)) (node (lf 1657395038999380072) (lf 9076870070726705397868) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 47832447049751) (lf 123158993305676) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 85222083657748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 8707745986390446866446) (lf 135804116164759) (lf 135804116164759)) (lf 2089087)) (node (node (lf 990878240020267148) (lf 105563719991326) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 1153012774474874918) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9003074039953478221846) (lf 6376054815) (lf 6376054815)) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 123157516910646) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404100) (lf 1153052356893474926) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108407095464) (lf 1108013059601662000) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 82814444134824463330082835) (lf 95668115193886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458746023) (lf 698140415009931276) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754990112782) (lf 9445615746041636225032) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 13724936101522781798484)) (node (node (lf 118208171532423) (lf 9297861658262689251352) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091735) (lf 747682760361295894) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159665246360) (lf 882786895388868628) (lf 123159665246360) (lf 123159665246360)) (lf 70927023841345)) (node (node (lf 6509813789) (lf 98967321215016) (lf 6509813789) (lf 6509813789)) (node (lf 4362575925) (lf 135250333057072) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 891802890870849572) (lf 843877) (lf 843877)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 125905424130181) (lf 7527055302971760164908) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592311) (lf 1071964473856475204) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 9076897052742051069988) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294652502148) (lf 3375485) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936279962452104) (lf 138553498501216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512009) (lf 7231790284410349322248) (lf 13490512009) (lf 13490512009)) (node (lf 1067481769849749676) (lf 9076689904751377694788) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 1153006726154289164) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 6789140486433576091660) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310192311)) (node (node (lf 10330428896601853558792) (lf 138548666662936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542185) (lf 747687708499165220) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 9076897043945958047764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 7896026214343152943150) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 1107994370387132486) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 9003056034351061729318) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 92369177608216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416805) (lf 1130485978969063432) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 8560027915313891016712) (lf 7181279307) (lf 7181279307)) (node (lf 139654017630382) (lf 9445777909713082318918) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230218758660702340) (lf 105565330604086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1044920335231418382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 8707538820807587446798) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 1286299) (lf 112160655638556) (lf 1286299) (lf 1286299)) (node (lf 101716973658265) (lf 891803996086911014) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832804045) (lf 7305739397988488773654) (lf 14832804045) (lf 14832804045)) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3473755) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 116560312827956) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441906360) (lf 1099008061853302892) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870068535266164902) (lf 891820483057057840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 98966515908636) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 1130533257969762312) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832738501) (lf 1062924286098276360) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 9445840980998586548332) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 1753174) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1130511268542185492) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 9076870019049658892302) (lf 14430150857) (lf 14430150857)) (lf 115457138711704186097745982)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 107762541953072) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 9445804904922567524374) (lf 15101321431) (lf 15101321431)) (lf 3244321))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 112163071557696) (lf 57728185999369) (lf 57728185999369)) (node (lf 5839052807) (lf 1153059509691744372) (lf 5839052807) (lf 5839052807)) (node (lf 15906726091) (lf 1153052355081388080) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260774) (lf 85221546786828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034056904) (lf 9445624753240890982408) (lf 15034056904) (lf 15034056904)) (lf 139104664330421)) (node (node (lf 7895918115861830975622) (lf 6420223625954293252120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 828747553654112278) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 1071938082557001748) (lf 761883) (lf 761883)) (lf 8658067553)) (node (node (lf 4362313753) (lf 100066832859176) (lf 4362313753) (lf 4362313753)) (node (lf 4094074909) (lf 891813891691561016) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1098968476816900132) (lf 1892581) (lf 1892581)) (lf 3408175)))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284316102788) (lf 7896017206044386557996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228309039) (lf 1107993270875504708) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 1044926379994775590) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 137998641618964) (lf 11745468587) (lf 11745468587)) (node (lf 1646789) (lf 8781316786604770230280) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 9076843027138708570180) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 138550008840236) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 1130485979371716622) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 891789696731316236) (lf 117112149942421) (lf 117112149942421)) (lf 1112522164304265398)) (node (node (lf 10268893321) (lf 7084306414808068325404) (lf 10268893321) (lf 10268893321)) (node (lf 94298575369917379513745432) (lf 891802896575283236) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8389402717) (lf 9445471638550141501462) (lf 8389402717) (lf 8389402717)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 9371846805035894243374) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 1062977065811017832) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798631) (lf 9076861025044543668262) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 100065759117336) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651620) (lf 1130494775062216712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9445471630853560107016) (lf 13758980235) (lf 13758980235)) (node (lf 7449976881) (lf 9445795924111591833670) (lf 7449976881) (lf 7449976881))) (node (node (lf 17044108140563) (lf 116561118134336) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447573) (lf 1130534357884059662) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 8781388847497343172622) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 1062940781927301158) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353181) (lf 8707745990788493377558) (lf 16980353181) (lf 16980353181)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 7822284278442500816950) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 1108015258960576620) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282128667113555558440) (lf 1107993268392067120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 112160655638556) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 1130537656016338952) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1152996279987863560) (lf 130305886822541) (lf 130305886822541)) (lf 16309182643)) (node (node (lf 87421443301511) (lf 2080894) (lf 87421443301511) (lf 87421443301511)) (node (lf 30239992635415) (lf 1130531059751780372) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430052505) (lf 9445408587055846572052) (lf 14430052505) (lf 14430052505)) (lf 9445881521099734106334)) (node (node (lf 122606218043535) (lf 7084324435803647606824) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056383) (lf 127553751547952) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 747687701318516772) (lf 14967038111) (lf 14967038111)) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716168335497) (lf 123158187999296) (lf 101716168335497) (lf 101716168335497)) (node (lf 126457260597382) (lf 5460875831733246869512) (lf 126457260597382) (lf 126457260597382)) (node (lf 1941613) (lf 7305793459875714990136) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 94569274638376) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 891797947766325260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 9445777875628221857800) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292)) (node (node (lf 7896026205551422750854) (lf 6715398552731947221016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 891797948437413910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 8707691946493453205524) (lf 1810643) (lf 1810643)) (lf 141304359002337)) (node (node (lf 1297071879068287000) (lf 9298023796645367906344) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8389107741) (lf 1062950677531951160) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 8707691955289546227748) (lf 1990887) (lf 1990887)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p29252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c2cb503d85ba08b281dc6010df140e6350895ea06f01bc7aa50358daa189c30150338c4e148c7dd5031831201f2817c363203140b631e853708f140ae802804f10e601f43d7c85b0f5d40a60cf805f01250e16328806309010e0e1c183d90709054e02881d902a5409e30d866aa04b10c478f502385b608b406d87e90f8322243e050218a96120280fc011001a05d280ec00d02ed406e12f822d1f9e01f280cc63700ae08ba80bc0ed030e0d64117901582ae404e3f587cb90ee1f2a808c28b096202521aac06908fd0d461aa83d106a13cfe0378f3ea01f152423d417d89421874332417982fa00540bc500d872e1c02805c03b04351c064c4839d14a11bf638085fb0df91a7600b80bf1dfd1a6634e85f90d31402644f87f590fe1fd2803c1cf01e23bfa802c6350cbd400e31582228a3f147c2cb50018cea1ac21b8c6270df5079e1ea83cf0bb6079a1b5c37106d60fb27ffc43306f93bde17487291ded3ff601382bb040d3fee07881369ff3027c0714ff7813e03327f7c0f1013e00623c5c7310e5e1e2a390c6d50dfd1c7638e85ff0e413c360dc8f0d0b2d047608e8fee9feb194c126481f916220561e6881f10293fce1b38805915622444024ff18c961d6c38d4fef8b723b6a0e9c1b703a53fb604f80ca9fd706f40db80ca910722544414fe9813e03827f3c75b0d5d3f9615080189fc70d6c1174fe1885a11327efc2d90d653f7602d84789fb7013402d8cf29fb30c641f64fd787aa0f9c1664fd5808204ca7e9c64f0c0538be026804f1c5d3f460c4836300ee08bc7e7c6b50f4d3f3607c85430a153f2e1ea85969f93063c4594fc784fe193c03082489f8b01ec3edc7db1f8722543d447fd91121ff27e0c6b510d93efe03d8fbd9056224c3d348479122211a43dc72710f53eee2538fb9806e11ba7dbc6030e661b6c2cb4fb58c86199a105cf3704153ece20c844a8e77167c39d4fb1912620aa7d7c35b13e51cf6393873c9f5b017c0474d5b831e06240ca8d5a9f5722d40f688c09f530764475473b8e4e1cea7d3c2350d653e965ae818f03062b4402f8b829f473e8c55a818315613e8e0c78189168d3e8639383f90e793e7e32186649f3b1ccc36b85969f370cb43068f99805608227cbc3a10fca224c4034f9581e204ca7c9c1e5087a10e407340d38bc210f43b240cf819e003c0694efd886a3bf27c8c7310bba1c5c3b1474b87fa1a243a041e5837207922bac675027513362ec874a899313242ba84cc8e971cc43c1845788621d9222ac5bb0e9504ee39787490e961b543108602826b04d4008813a812f115c1e78454812b025c00680948f330104235479780161e643cb4f8f8cf613027c6c0a309a603327c4c06d1f113e2e776885c9f13154432884829f0f18742344f858c3e09f43344f8386e60a041254f818c1a081a7bfc54909013df61bd8f669e6b000479a4f7b86420fb27bcc31906fd3dde020813690133da44044f75912621b27b9c0f102f51d9e3988766901721dc4054f71808600627b7c5010b2d221619d834707d91f1644a87c48f3b1e744424b3f967e2cf42cb4f6d8c56010c2364f6b90b6209a7b4c8950fb53d9e36a871e9ecb152c249847c9ec712547b0c64708fd3d7e2a5849309013d7607983ec8fc700fc1a481368f3f1e7c3f140a9837a02a279ac60b0cbe3cd42324f5b814e03827acc64d1eaf195417b4ef9841e00623eac7a30fa9210677c88409eab195423f4f538ca6092a7a8c0f102e93b7e2da8ede825b103c0e84127825a047400c41198232049c00c41d18b7207427a7c65509053cee0db8f3a9e9b19541264f4b880a114a7a4c8250f7722243dd4f47880e114a79cc1b71e7120f6453883c8f8f21dc3e34875911221d27a2c5b3081a3d0e397874a9e8322544114f3f8caa092a424c8a710911e8e3d188408fe7226c3f94f3d9132217a427c863109d1e863d0884c9e6306dc7984f3b8b7a3ce620281d29e6f209c42d87e09dc316f47704f318b7e3cc23b0c7310ec13cd6411889510dd3cce0dc81bd01c13cc620981d290f3080c6f846d190f21b42400c80111222272797c64b0d5d3cb614f82f69e571914332466f8bee1c6a336c66d0bee19ba794c5ff0c021aba783c5f70bf21aba452c64b0e3521e645288a710f121f63d1887c87f70fec7834f279dda225a792c7290ba21a843a94f2388061132790c3b908993c7e1da8ee49e3b037407880df00313c6e06181d29e330a7c1694f1781aa0bfa78ac3d305ed3c4e39784110d221d32788c06501c11f4644d87d09e033c042254f0f81be079a786c0f903c91ffe44d87fe9e1713fc29e4f098d0a0b02783c5ad0d0a1d02782c3191e070a7c20483ec9e03226440d48dd8816048476d48c3918607dc46e4eff83a6073c20581369dfb06e40b081e49df7186c33248658c4e11ba35bc7d90d6b224c3f240e78d6a17f435b40e581ca004c073481d9162112c3d2c7a510391e563ca88650be93bde77b87569df321fc4564ef7915a1fe643f87f89deb13cc4a54ef394ca0e2c5294ef181e20062777c1b903cd21ee368874110f6226644d88988fa7229c3e94eed914e2292775c44d1dd30f441bf4ee78aea13ba772c40108993b8e20482ce9dc306dc0638edf881e074a059c91d016625420e8c1b70246074276ec6010bfa06e40f2816302c21c7a76dc1b703a1) (ReplayFast.packedGroup 6 0x416400b90e4a1ff190402d86b51f6243f482c84790132053400550fd8c82016c833c6b520ce08b2851c2f10c9e093278dc2f11e35148629090a2a1f703b40c381509efb194c7be4679875e1132162c3ed01430b1433c80a0a1f3130c34940a181420aa287bc25910b543d62178452a037192c80d4f498c1e026c01482b901723d2423148138c86186433341c5886e0fb20e1c1c3038a204a879c5b30e8d43c6311869286d30da40bd482b80ae20aa877c64d090543b60a58796a1d710f42f08eeea1d3182c32f50e78986118281ac675206943961ab817aa1c7184c23250e1880a3b6a86fc31b01f9437632290849fa33f446fe8de104ba37aa862c5bd039d411e8238478a167176c0f148658a562192843c06308f941fe2f081e8a0cb12fc0544ba1973e2e842cb49c9939a0e344e444d5814613547c7504580a60b6c31b822ca083410482c502b8c321992811c62308d9406e7948718a02b3c1c7cf5013886a40362ed8eeea00f16d40e74fd19fa237c412c8de29fa309841398dde9e37193c1244f0f8caa1202784c04b1fa13bfe31b9012914f014c811489b809a406a44ac48b2055224e0db9006911706dc77f48898c6e431243fc05b202917c602c85f090ef0ff4784486b834e4112434c0492165218e026908690c3016c832485b80b641fa42cc44120191d2e393874a90af16f478d47438e4e1d0a0e3c1af038d076e0d881da90ab10e478747598e521d623aac7290ea91d4e394875287f71c9c1fd473f8e4e1cfa3a0c7270e811d5e39487568f87218c3e1484390c6218241dc8631085205e431883a8f63205c3d8479b90b61e6a419c85b1065027643f809c907321fc41c47b591361ed23c9c89b0f2503be44d80ee906f226c41b480f914e203a429c87711151f5e44487d68f7322543dc400b9126002a2fac86b0be9214643485f48af721542bd481190ae15ea407c8510af51f0e42c857a8f6b214c2bd43cd90220f323c9c80f079903be3e180ee813b1ed404e400b8f26002a3cdc79b0015436e3008694a0eb06dc83a50d98c9a11ea808c1a92021416602d90589ffb18447fe44558e5e11527cdc26d1f353c8e2168f2288af1cc422b4f6580da3d927afc06d1ebd3e163248f849dbf06dc76f40fd837603f2370c7330dc11d7e398875e8ec71cc43b147658e621d920e6c1b70399073e0db81ce83ab06dc0ea47498e5e1d223a3c72f0e8d078e0dc81e283d306e40f441e1837207823a6c72f0e993d4e0358f52a14319448504f8380d63e0a7c8c4371f21034e39880d29e9b01bc7a64f138b763c4a86bc4db08d943560e088e4a1a705c411980e49f83056c00c42d78c6e3f0411742d185a20f4c16b48138af60f344098858a1a3018c867c64d08fd43360318f54a197126c1c2c54907093dd633a86928fcb18d43f28f752009209e31188269e0b10cc782481390c6204a864c2ab0169431e1928136a16f018413f906092e307644b847ef902e1fba415c261216d1f963f2882b045e11e41ab852f02f542d60e080b68a231b4c29b83630a21413632590b4911b00dc25390289047029c07147cd84c24132288c1570e1a22343e6450f805a21bc43688951126208c415846308ca11e4288850f0b9612d4426c57b109a14f2862c2611fc63f067e0865ea187003c0714f5386f63d4a860c60b20091a762de869ca01f19448074845913621127a7c06d1e9d42fe7ce859701f303e428550bd80de3d3a294c0f50b2d147e294851ea177144c23250b98c12197a85bc6371efd42d63ad8718912314940d3856c909b21344488854a16718dc84350b18c124012830c65320c11ece277809d107e226c3d950af8cea3f9a856c7450d2542460d19090a1573f3c03b50a98fde17d440b886aa14f191c852c48508fd40860369020a14714742cb50a180da1544240501780ae405a84fc647213b018c23f509b8c26144c37847bf91261efa84cc18f00ed425e027818501da4052837c1a120dd425600b80e8a02b0d8c29b901520b1424e0d290918066024a847c5230ad9422630e9088910f1fbc3788817110d201e3f28893100e42360c583a2a1171ce454050898a4a415a406c8a7101a0f32843c25b20a9421636a8718a1070cc42898110a1031804359507f86b2416283ec1a520f700cc047449d8c8e127423f50798e1a22343f750778f8220ba83ac5b9039d41ce2fc86b292eb07644ba507187a60bd23e4c8930f913dfe1ac822e904f00f47bf45f18be217bc29b902d06ba20cc413870ca0df15341bb8178a0db0ddc1df506b8dba0fb2834c0ed02ad408632384992041419e16c80e2a0cb0d8c8169059208341044194f7f89be11b2447c64509323dfa446c817111d219e44a88670be9209e42d888c8f3b1e744135063809a3f8e31f8fe2810319d434b407f80fe0004040506186ea092a82fc02308c9417633a86b2a077066c7b943a388860e8a7e1d03b0d251c3e15383ec8e173f0c41145f38e1e17cc385505b8c7e0d8c11750578082415a82cc641045d3e0e3248f82a0af1294237505585b608b2829c2d901d1414621e85e103c9413e439865ea09b0d641988f972031412e00686270a4611ba824c5250265411e7a0882ca08b149c1a28136a027062c1ac826102a2404c11750438e3a1c7c32584cca083216c3f6503f8c0e197a2a3c64b0e46180435c45438a8e)) (q (ReplayFast.packedGroup 6 0x409a887c27d221d44062978482a07b18ec81e47b79ce63b3c16b8d051aaa1edc35a91491c7e13ac75e806f1ec51ede8a68e8b22aa0b5c6828e7300923ef476787a70f6e01ec03b91571a5a026c8808d93225613ac75e5101a2ae34b424282d71a0a4564753848922023af28acd1550c3a01048a9846d1c22130c15a80b8a2af433475e82d71a0a44068109100a2ab0b5c682801b0042007c7088d9322a70a1c30f9151868208828a6c2d71a0a45348a7c023003e3a9c8448d92a29b0b5c6828e731d9e01247de91470f521e9c7b486b5229238fc32484eb1d7a12547c28e1122973bec8a08ed2a29318ec4315141865e45028a3c2d71a0a01ec03b818d032637446c9902121123af42448ea6a28b01b47b051438c2e118a897c647225d44de31d801d226d450630a8208a2070c641c04809890a19b21d0c809074104468818110a19b0b5c68290cd091200f4753513f8c3a44f6252866aa27708947458dd1070627ce1ac89f2a2731874753513785ca01ec89acfcf045944ce30f866aa26312ac336512f892a0d52896c647093219aa895c2d71a0a061488ad0211ba142ee85d8ed2a20f192433551018312374287fc65504913ef616b8d051f7a38441338e72a19b0b5c682848509124452833c2d7031234127dec2d71a0a3ef471f825b1ce53ef612782d71a0a39cc13a8ec90c3e3e66324866692cf3ef403c42d7895a0b5c1278f9885af259c01882d71d1606a48338ebd213f018c24d808ea0cf259c01882d71d1606a483386350c823b2471f84b105160184049506785ae3a2c83390111d91419e4b3803105ae3a2c0d48e7320ce004c030805d1c7e355482287e71ed212b404a82851c22427c2438ea709b611ac06685250556364c0158f80a13f39cc83380611c7e01746aa9045095a1fb4419804705ae3a2c0d484790a5e1b34880856ea0cf259c01882d71d1606a4256808e92cf0b5c7458e731a5a259c6e89067049e0a14145827f1c223b2471f82b5004e18dc02b8f810fb21ad482a8d5500ba427c242849b21fe3af284fd067049e0b5c745827f1c7e39cc4b38dd100ae0a2c7648637050a38446968027056a3e043ec86b520aa355402e822d05b206a4861808ea0cf0b5c74581a91f5b12b404a4967895a34b44b38f9985ae3a2c0d4809492cf0b5c7458e73049e0a14145827f1c223b2471f860d0c6e40a43ec86b5208a355425690671eca3af2446c19f1f591f7e0e0896685af1f7c71f82d71d9212c44468641213d22367cc888ca053009c15a82069f333e6470886150c2e43327ccc2d71d9239cc3ef8e3f04b20e2414490291ba20e0c1ac89f6911b0b5c7648e730fbe38fc12c8389111a37441c183591efe1f9c7b48f991c220a244fb4f9985ae3b2473987df1c7e09648838ea7206642247698d9306623e62883c7df1c7e0d647398259224a364c0d2818b1319223616b8ec91ce61f7c71f8259033e408475e805b220e355482a87e71ed2223475390291c2244940178d93041200cc0788325065e04dc2938ed2a24b00b41968208a05312c401a82892051223616b8ec91ce61f7c71f8259206642244468ed31b260a241988f991c21441e16b8ec920423af42588e730fbe38fc12c906780b6017c0cf8e73011e003c00d80350062384469682b5040e419c3ec4f7f80ae3dfa16bce7305ae3af4031849b220d44862a59086a19b3a9c8198ed285af39cc16b8ea7094e21c63668ed70a1f17b427e42d78fbe38fc02d86371ce6096462d8c5f0c16121c80282d706b23744287819f00be1f940788d928fbf12b473991211d9209cc4388c5b18be44b413d8e110c1a1f7c197832d1da6364c8198033034a149c7538137005e03ac0788dd1219a18d42438059200a21bc4368f410f2e3ec42318465097211e42d184ff0b96145c2bdc8470af51f7e8908ec9225a09ec708860d0fbe44ac6c947dfa25a09ec7088e7322423b24139912500c23e6c3ef880b225e023a896ce7322423b24139887100c2424c6c989ef06620cb47698e11006a44a63148220a24b00dc01a8ea7225a3842890c87100c239cc6308c5d09620a0c8908649212638448138d9304ca3b4c19989ee90e344a44388ec909620a0c324902690e344a48198ea7064a01841c48e7304e6182c8968e11006a09ec8928ebd090e4014438880b225e12b4049512f9ce606041d2c443074944b63058061223a44b48975129864a0e2476991291c220d4430a912aa25f3d5475e512b80c23844739826522560a0c764912d20f944760178487223a0822896c4850936129c75e8ea7200a00bc882d10510dd44ae2569092a25309ec01a8061095a0242893c4ad2051449613d803500c2126c32a8f3f2052092418c84330701448e2fb847ea2430a2401a8061221d447e30f821ea23b3da44379004a237026c15a802700a203b40e080b500161eda88cc1c111a5445e02d86412079441e3619106a19b433475e51159d4e187486b5113806a0b42888c617040e3cdc232510f8c92187c125824904423c1410f510d8c560882885c03709460242884c62b043d441e8678ecea13f427c75e51059ed2082224ec0630939440e3e387dea20317b476b50c78242102c2de8eda900700bc23282090a1a431a1b3c63704c608b2195c7a90f4e3da435a8209040e08b411783f506560a6c20f879310060d9a872c6b521fa) (ReplayFast.packedGroup 6 0x1bfa432ce8b00120b5c6828d55009202dc753802300f61e9c35a82ef1c7e39cc16d9045222a3b223ccc4050899054e4cb876b1331002627382d71a0a02dc753848d1d92190c2448ebd090a11ec29790211ba20bbc71f8d5500921e643d387bf0f9206240ec81530012036c16d8e728f3302dc75382d71a0a122475e848d1d9240846e880231aaa0b8e0249166816f21c41778e3f05ae34146aa804918b6317c02080b71a5a06fc84485251d922194708802105c201ec24284db0f310b8630680210c6e01243d487a71ed21ad47c0820910d20d9c117831707ea0b841719153901a1fc4160486590e2149405b8d2d09b645da0dfc87105de38fc16b8d0504aa097c1318e111d16454c76440b7a3123b24438804123222194769860905de38fc31b82d71a0a098c6aa809b0a4a11bc235862b0986384405b87e7231502de16b8d05003a1ee47b480b7228208240df8e8b232b0c948c9c1a70269464624282ef1c7e0b5c6828d5523123b2431b82631d9e1e9c35a918b90c639ca8c4d08910e145a682a8e72a2570cb4102487190e239ca88ac2ef1c7e0b5c682825f1aaa012488a822c90e3364c16b8d0510e23a2c0c982ef1c7e097c00f8d5500920b6c89580771d921e9c35a9055222b08a43208359222a3af2438cd9310e23b248958e72a28f18ac8b4512b85de38fc16b8d0504c6007c6aa804909ce41143f687af00ee01ec0c2848b1ba23af43268f5e90e30b5c682801f05de38fc6aa804909ce190c4388e1104aa451c8958ebd0c8239cc82a87ed0f5e01ec8aac48902fa3a9a8a3c2ef1c7e0b5c68288711c22095400f8d55009201dc1778e3f05ae34144388e1104aa007c6aa80490f4e1ad4739905512ee19047698ebd0c36139c321905789321992438ce73050e187c273864305ae341400f82ef1c7e3554024825b10e244ac75e864110c619ac3f684851f0b1ebc03d48719aaa0bbc71f82d71a0a096c143861f003e012403b87a70d6a4154320912d1d790bbe16b8d051aaa01242738e7310e23b2482b8e8b22aa3e0c14091951ba23b4c1778d93030a25dc8cc8e1092ef099c30a833300ee1f6c10442ef90e23b2482b8e8b1ce60b5c68289711c22099c1774971807e454a177c8711d92415c745828122aa0b5c6828d5500920bbc3f087af101201ea177c4e710e23b2482b8e8b232a3b4c30a8f831ba2455416b8d05040e06244388ec920ae3a2c1408f851ce6139c182897705de21c476490571d163e0c6e882811f0a35540f08970a0af3e144388ec905ae34146aa8e73009209c482b8e110042451c3d487ab1ed21f5c8a08ed3231237440c6918b064a0cb46c98527232e04d28c4c2d71a0a065403588711d920b5c6828e7304e2415c70880211aaa01248a387a91ed24504769861b1e823e14273864f23160c941968d9301e2199424291891a5a40a430b84a11d4d462623880391d4e200e30b8802a30f177c777505790e23b248c384e69f0b21c47648d551ce606048c48ea723223a2c82b8e1109423e1282bc61d23160cb41978d931da614ac82b51918c3a464c2735189830221c476482d71a0a3554739804909ce008c8c88ed30c264624745919b1c22099c03b87a91ed2082419981a71b25466e14091998c3e3ed28c4c2d71a0a008c2738271228e1ea47b491412311465e0df81d9088607fa8cac61b23270a047da519190e23b2430d84e70c9e463e2558664a31b121433246d98db20c8a238c0390a56006423880bf0271462e16b8d0504e2008402480770f523da410482050c2e0ad475387b71a59462670891878c3e09f47da43a387463a2a85dc6050c5618a485d8ea6a30b01ac1b9824aa30700fc3148349044121c6273864f10e23af48c0c06f22e545fe2f184fa9daf00f423548719dae21c4753517da19a34b2438ce73093e21c276bc2d71a0a122c73982751aaa0124011860b00f61ea47a0846309861b3476b917b8bda13ea8bcc60d205145de315804308e145d60518f8ea2e7124c23f42a985520fb233ec67d055144e616b8d05090a122489c8668a2e3008c03e516f8f5e21cc16b8d05091640128b6c6010bf21bfa8b5c6310cbd455e8278ecf803a012403d44e789ce3b248ab8ece8923152c2488f0ea2d3010c2375167831201da2a2c5450a7e165a088c1110411413e3d7904e9e9f152c7a7516585ae063c6825163891e456a8b0c18f00f9455e3618e72a29b182c8af510f8a4a1e62866c62b093e456a3dbc61d0942456a273c7b71ce63ef476782d71a0a318462e91571d7a013c2738485219a12246968ea7003a42246c991610f521e9c7b486b5207a38fc3248067221e384415a9029040a18541968ed3229a3a2a8b0d0891b260b5c6828d2d003a4262273cecf22ae3af431c82d71a0a013c7398fbd09ce3a9c30e91611c7e0b7411687ed09421ebc8ad807b003a34b28b0c4e71d4e455c75e82d71a0a013c3db8fbd18c231740339161221f010c88751618c3a12848ad8d2d1ce60b5c6828e11004201ec3d48f6905a20ad4814820513c218541408ed31d160cb46c9804110c9456e01e90d689cf3b3c8ab8ebd0c720b5c682804f1ce63ef462d8c5f004601ec27184e70f521e9c7a08f690d6a3ec481e84791c7e456c70886172052457e23284630b4613fc8aec4cb107220428adc64904fa456630f8666a2af44bc3db514d8502))) (q (q (ReplayFast.packedGroup 6 0x3844764832b22c13b260ff84e70132190c30286649c23139c00481ff0a6a3af404c87d7092a05443218fbd05ae34140c2807d0f4e1ad41cf89738d6617e433248718fae1ecc24a84e703fe054404c86431f7a0b5c682819300fa1ea47b4914a8fc70a7414647d789ce00240ff85351d7a026432182d722aa34123d9ce1109ce07fc04c861f1f3d125604c82d7229e3412238c0651de10e8e28f846e873f05447de800909ce0b641788e3f06db190411643479f8a40a20ffc4ab0131070e078819d02f50546273809900120b5c682804f1d7a125429a4099821a002427382d71a0a0264023804b009a013c6e88e3f1d7a193c1788f4d21a6120a04cc099068e3af2075c0f30645026616b8d0501320db44388e1081330b5c6828ec9091618d41b68e11021a3ef400484e711361ea43d387ab0f5e1ad47d887c90ffa21cc23c8f1b073e04f40e183671c7e019c1788279053a39cc745835721723b4c3148099035600fc1a4844304460aac18a4099801202640eb90fb02a2364c07581fe813303a44b9809921d90a7603390a283ff149c3f141c386da384416b8d051d92122c44d87a71f6218d435a84791e361eb4405810d1f7a002427381c31c7e019c851827906ae0e8c73941c39d9218d416b8d050916226c3d38fb108f20e7c29986b51e36172c3d587d71f7a002406a84e70d3e316c62f9059083e0d7c0a7814d001612f414e8e7308e2070c0ff4471897a1eca1cfc0091d9218d416b8d050916226c3d38fb108f214bc6e88fbd0d6a0e7c71f905906ae01942388e8b1ff206840bd4ff99ba23ef40048065002e43f2295c065212a05fa0ffc30b03fd11c616b810d07120a521cfc00900ca0db470882d71a0a3b24245889b0f4e1ad431a8fb108f23c6c3d788730f5a202c3d587d70f521ee408684e721460bc413c8e731d1611c46c9836d1c223ef416b8d051d92122c31a90b91da618a41ab800900ca110c1cf83250a563fe4696452b888607040ff81d701d2003c04c90c9044511c61b68e111f7a0b5c6828ec9091618d43d7887321723b4c314800900ca00fc1a480f122de088c3058ea708e214ac7f282d3081e04e278dc52f06da384408682d71a0a42ec8618dd11e3609e48334f1b85ae04347de8e3f052a41641ab903b1e35430e0868fbd05ae34140c681471d16416413c8e3ea1773ef4004806700ca38fc6e8814720b1226e7de82d700f634121b6c10d00120b5c100836d00ce0a421b6cec906da3af444d8d2d05ae34147de804f091639cc6aac0211f8a45e244dc2d70402043400484e7013e0a44408c2f101c50db6100810d0012139c16b864d00d2120c4088d2d013e0a5c14890a305e2226c1b680e90bbe079244dd0a305e205c4074434789ce0d1c00448119d92139c326800900d2429416b8d05004208040868fbd1ce645e414b82910fc2428c3d7837300f6012c6e847f780720332086c4e7001204341a3c4930a69043675e881109ce00240df8e3f0c820d1c16b8d05021a3844010804d1f7a035434f8c5b18be01ec3d487a71ed21ad4103820920b208b41fa8317083e0a6c3c987f7060a0ba2442c7af10e64012408c811021a384430b860d1d4e128476448658bb21d8a408c3471f7a241a1a3c00909ce0b5c68284850a6a3af424583471d9114d603490ce868f139c3219138821b139c16b8d050a6a043424290cf1d7a122c76486432265043629a84e7021a3af419dc493219d0bbe24790ce821b04341778ec8858712ac81341dd8a26438a086c2d71a0a3ef46aa810d03ba364c01f918306823b4c1108609102107760868d5509ce00240df8e3f0c820b5c682804d1f7a007c03e87a90f4e1ad411682d903ba0d0c76986091129077616b8d05003e3d0485d85350012430c110410d9aaa139c00481bf1c7e190429a82d71a0a01347de8c6118ba3a2c432913b1b26007c03e889b0f521e9c3d782d91e821f1435a8fb110e642ec82c847906ae14bc85c8ed322ca182c75380430442087c192833b068e043400b888503ba05fa086c2d71a0a007c0048c6118ba03a47b881dd01d60fb408682c3038234b28b2cfbd05ae34146aa88652276364c00f8894910b003c0528885044144ee29a8fbd00120b5c682918301e23b4c3048895004600747538d2d013e3dc26aac2d71a0a3554833c1951d15355616b8d051aaa0d040c78d929aab06048338dd11aaa3c6e8b28d929aab14d416b8d0509ce00240df8e3f009a3ef401f80f1044218143f2453585ae341400480651ba2062429a48118c563a9c01188948a6b0b5c682800900d23af41778ec90916139c0df8e3f0c8201946e8804d1f7a035434f8c5b18be35543f6905900fe1ea43d38fb108f214d4299814d0f463a9c24f89068f473d0402680230c161e5c2328463097a168c27787a3102135567de82d71a0a1ebc03e8871804600748be8ea690cb139c00481bf1c7e374416b8d05009a3ef4745913b10b606343f687af00fa008c24f8ea685df187c7da84e6837f019c78d400985ae34141778e3f10e2002412a81bf007e3842004c86510e2069c00440b78c6e197a004c2ef1c7e0b5c6828d550092002405b8ea7004601ec3d386b522d2219400482d71a0a355402480b71d4e008c03d87a91ed23d0443882ef1c7e17bc32086371d7a3b244b88e111ce640a46968039100600547b151158c02) (ReplayFast.packedGroup 6 0xb0c58744f59606093c133915915e504068d3820715e502d606b91a909ea47248e7804f0572006c04d86c923a2303c021804117462d741338ffd0fb21f743f0800b0f761ebc05a810100ed47462448f48a39347243648c26a393193423f8485091e47248e7cf330d922cda8e4cf490d92303a27ad1c904ce184481487e10f5e035c8d4801b037a06e47b184f5068e3b3c027804d238b2ccc8e28bb689eb190c24291cf0912160c32185950d9605f42708c230bda13d28e7c3d505720f9c16985950b0605f42708c0b239b131451651cb8c8605f28e4c0d70c86472430f918ea3930ae41ea83e705a6472432185950b0628b40be84e0a393190c262817d1739471e0de81b9238b0bc407451c3898613e27a4c4c51e91468e1f1859120c2468c37051c18a260ccc50e47fb9ed21fea06bc3e707ba035c8dfcf3305f546f61b9901e973706ec0dc8181032606145cd8b6d06e605d206bd1a907aa0f9c16991bf0d7e469c2ca858316162e9c06b91c115b200dc2708c17098a278c13482512379470606b8b0b0b2a06dc2c18267133647045b1804109c2305c26289e2a383070458540d78c222c2c00d824f1ffa1f743f087bb0f5e3dac06b803700822b645b18a17849e16542c585830b2206f40dc818f02a225ee0748b3e81af2c2c00d8595036e160c0dc84e1182e131450b89a3138a118c23380d715b200cc0428b63020e25ea06bc5950b16160c2c88489091a02e46178c4301ae44bc59f51bfa3520f541f382d30b2a06ec0db8583037a3dc401f84e10d7e305c5858b63098a0ae40e089a2a37b2f0c62186490491469e8de91a7160d46f615a82b9174946ee8dd82df05b62f0a8ddc5950b16160c2c88b2305ba2cfa8dcc1bd037203a28dbc0e9164d46d67e7807aa36746cc1288267157946ce5cb825b157146c68d8826904ba2e5a8d8cba304a22eea8d7c22d20a62cea8d6c04f0c6a182c8d5d04f00f546a60dd81bd0031469e15b8af2a34b23e40f588e4a3470d0c10e51a184660ec414a519f9e6200e48aa519d83f607f4459416f82d205bc00c47b58b8e1ca40d785a10f69466e11d8290a3331bcc37a860282e310d42ef817103c9465e2ff85f70dfd464621a816103c1058e2ef816303c5462e2ef816303c9462621a816d03c145f606181d4a2ef236c0f788f2a2df08e41c147c38e4e1de43e146778cee13028b2c4130e91419e2df9066a2ab16fc8aa42fd87e20c0c8b241218b7e048217cc2fd07b60be28b4c12320e9449620591248e9716746c9874aa2cb0a6c16047c38f861d02368c3110d0e1b428b0c5b511b90486090915588263b6a8a9c4131e62137422a50e38b66438a8a7c43108993c862168f20a297101433c432b880e1e14195513b880e1e14229489d88020ed422842e9853603641744847908e227289cc4290baa1d5a899c4310f02114243cc30f10f138462188e10a24b04840e651158c4a087a87dc42d1e3d43b631091150d2d438e3c28f42a1a716a43a050c98536454a861c6db0a1542ee1b9806b1ea11fc640687f1057d425603582448af3189410e44cb899615e42f250818c5218943a6506788263d0a818c5a90e95408e20981d09ff31bac19b4fbd896a132a368c773083a1a842e886d0908f211c28b4f4b847e3ffa739c5d11ce519e621586789e370fe4375873e9de3139c29e4ee5875a1132769c6490cc91f0e3e188a09d933c0439f4ebd8f5201e2263c4b5098d3a9e2da8edf1db600e405e811500310cde1fc83370e7d3a962da8eda9d17095470f4e738d421d5a71fc5d301b2076a708c78108a50d96201884e844f089c1b244ef896a13ba6e8c129069d368e03380189b27228442185e48da31b443ab4d2d95be06245c747d58faa13ba682c5db1df9207e3948707062e207a662c407109d32962e88c61896a2102400c6a90ead0cde400833690831d5c42084ee98bf10c43c1845298bb410c325908098b704bc76d489b902e22ba438c7c3115d207e40f8758909f10b422948118b6a4382401c7070ea9071e08581c68fc70ee404b47d78f0610c47a547b38c8619a2273c84f115d135640b88a0897b0104811449588560e9c77243cd8a4e1bf210dc03f04350e8e11982f487430eb4336439f8b6a3ce21b0c5b503a50d7e036847c865710ac1d7845085af0b5c195805b00b23292195c2d7198a015c65442d7809601340278da28567185c81442ad9176036445a41ff806a087a0efd141065e0e820e5c61b0c3a3a920a8c04900ed04360c99125013b1f6c03f4099807204e40db81cb0b2d00262738009021a02640ff85351d7a02743208e3f05020caa04ecec90fae1ecc24a84e7001207fc29a8ebd02a202640868fbd01aa0b5c6828c5b18be077c6e88e73068e0cac1408e3f20621ea43d38f690d6a3ec4103905908f20acc156836106be05341e68797097a0272195c00905ae34147de81510fae125476487b31ce60d1c696809f04020434273828d00ce20420efce7309ce00240ff85351d7a21c43d386b5073e1ea47b48f410656364c07880651d921f5c3d98201092a054404c810d1f7a0b5c6828c6118ba0d1c696809f007203a40ef83a31d4e200c0cd81610fc50e8e01c861d09aa0e8a438c7d7092a054444d432b8f661254273800903fe14d475e8151013204347de82d71a0a316c62f87d710e23a2c1408e3f0c82)) (q (ReplayFast.packedGroup 6 0x31ac3298bc28c63013c23c41418cea3f4a05acbd7015b188c4e24045816a2f7c8d48045015a2f6c0a08ac1006e05d65eb848714550506127801b04de09dc2458263009e2e645e98bab007e41845a78bef028206040d08b7312ce40b20a0c04f003606e48de8b73205a06144b340ad808a02d45ef8141015a2b020a0c045235202d45ef803509362e6412b8f55175502b61318bab0caa45ca022c0b517be46a431880ad00362bdc00283e707aa01142428141158212342458bd717b6010c02084d9059a2e645a78469136a08243f087af02ea1c862fe8696828306dc01b803317ae2d3c2438bdb03823ccc5938141010a23420a0c1b7037204645b9818303b2258a08cc1bb0372152c0bb4045945602d45ef91a90c6202b400d8ac1023201ec0a0804517a518c6305860d17ae010c5cc40458f523da47a0801b0c622fbc4c3872117ae011401f8b4f03ba2fac36a83430dfd011600d81b7173201148ca82088e43006c021804117322d3c104832506661c845f549879ed23d0400d850d08ca2f5c0218b99136a0822318c7af10e61166319865e82831ebc43987a91ed205045eb860b0cbe18c431a8be706762f6a0a0c04300822e647cd8b4e8233013c026804b17b62eac7a78b72815b46a400d80b517be2bdc00283e707aa06f40dc86050bee188c312862117ae0b345cc8beb015a05045608045091a261c286811908ca20a43d8879f22822f4c03d804d009611624c3cbdf158212345cc81b7130e1f841049141064a464c5e949878f5e01ec027804b17b63d7c5b9414197d62e645eb83d50b060f8c2c88033169e14b41a98513066624c2056cb9917ae2fac00d83d5036e160c1f185910372093c136826f04ae2f4c5608bab035200cc85b9185169e14b41a98bef16e6144c19986d301da269c50e89c7130e426c056814100162202515c4ad12952786311849f138b136423649b58a4a148c5a7833317d502d68d480b50cd7093c8984491896219b222ccb7321762eaa05ac0b517ae2bdc1f383dd08b2190c324864717ce2eac17b8bdb09222b040198b4f036e46e459381c105ca2352248c05b037a06e42449137236d116600282c38c32463a05ac17d07ce0f740de81b90c8619243238be705ee2f6c27591b6813b06ec1ee83e3037205dc0bf81a106fd00168d480b5000a2f5c021803717322b0404e824f04de09545ef8bab0c3a1294883409d87aa0f9c16991a9016a2f8c57b800517ae010c0208b4f006e006c22c8bdf17323ff43f087af1582127c04e817517b6013c245807a82eb3d7c161409d97be2b0404e848b17b60cec35d8be6813b2e6415d8ac1037606e404e89e1030206148cd817516e511660218b9917c62bdc7fe87e10f5e1f6435a8041169e00dc560801b037211640be8bdb0c9219140278bab17de416484b8fe306ae2dcc5e981a1203d116681082c393462dca10cc7db00ed027604e8ffc800b02d457b8be323520f541f382d30b2a160c22c860f098a138424882bb173200fc5a780351582116400d81b70b06164410c82c308c6208441288290d6a1eec3d8866b043a18a45f5852d0a2629544da8105000919ae01f8b4f006a2b040dd81b9049e01fc0c0818503262dcc5e9901f02ee09e41ab854b175641645ed42c3890a123424482c317bd086601a8ac104260864335848d09122f7c8968bda8cd700fc5a780351582006c231882510521eec3d8866b000b01e400290b48cd700fc5a78035031e2b02248c5830b2a116427080b515ee2f8c26283d507ce0b4c51642c39ec22f6a05ad1a907aa0f9c16980b5160e0b0c56a8035234e00cc5b081b722310b0e05a91a90586304c00d8b070b0616542708491174a00fc3358c3f0d9a45ec631466b982612445d289c50cd612142448f611855271630f824f04b63e645df466b982612445d2861f16c227143d386b5145619ac6158c53177e09f47cc4c53837a06e43208863235d19ae30f86470932223c335800904fa0a1c5df8fe317fd28ae027804b185640845c349c5934601ec5c3804f204230aa248c26705661f843d789c5187e1244615804f091201ea4e2c26705661f843d7848d1d9e01ec3618b3b009a314c8dc82f1177d124613382b30fc21ebc8538ecf225e2cea161c01b008600dc02091a7174a2b545b082670586268c5c389c5187e3e043ec86b5145601fc03b848b009a30ac2488bbe945706ec0dc81810326407c0bb8bff06ae152c1b98c2b20b22efa4e2c01b13462e1c8108c2b009e42624d1c04b030a01da161cb0704ce1ea47b48207040a45e430a8325187e315c291919702f9040627084f881af026c05c40b5816a0f541f382d32352035c08082b90b2a160c1618459098a13840dc89c5036e268c1ea83dd03de07b45158a2322b317b422942c387aa0f9c16991a901ae02d41618101057206dc564804122322ac227ac24f04d244c456842c382020ae40db803700660b0c88c8b548587160c2ca803709c20ae48e64101955200dc01a8033234e1b2458181010c8612bc77d410195d62bcc57d83d50b060f8c2c88b0f06a614b48e040b581ae02d4080833b15fd040605a80d723523ccc57486c91606190c27a8101091205f457d410180361b24581804f00f61ea43d38f411ed21ad408082c304fa2bd4320905482032bcc30881008587006c0dd81bd1ee200fc57d8aeb03ba) (ReplayFast.packedGroup 6 0x4fe02690ab207901460288045027e09245818c4315a23d3c7aa8f671776096c026903d0fce3da48d48041007e303c3d58ba29ecf06ec0de86550032010401f8c0f1746099c15987e10f5e3d9c59b849301d13d9e8528ece9eab0114028824915a23d3c1f3813f07ba124c07482fb1ece2c0c59b8c4316ba3dc47aa8bba9ee3026c024801d207a1f9c3cb8f6501da2e0a7b3c24f04b643fc5dd4f4f80a2092409f83e707ba309c8df8f4e9ec306ec0db803f0682069c0984f5784e22fea7a7c051049204fc62184eb23722cda48bc49f122d09261f383d504920b348d4820f226138be5e18bb709d62c8a637c2cd037606f477c4c6785ee46e2627c01d00462bea124c13f04912c3e1439130849301141f383dd1e660bec12489dd93ba0c2c182891493bb27744874249808a0f9c1ee82fb07aa249c8dd864904920a0422649dd8622248a09fc9dd027d285e010801d15e5277625580050f8318647cf47ab84ce0aca09fc005027e259c028804516062b44607801d0f561f045d182b30c2e1f843d789c7068e3b3c0268b37238e2eea4e3c4850912433c61347c195a21eac31289c70f8218bc326864f1c5e2eec03d87a71e6620ba3e0c6750c4a1a543e08a1713ba01248e38b3693bb189404084c30cea1a543d58967181e162c1ee807b0f521e9c7a08fb108c617bc3098c470e8a0cec61386310a5e1abc359876304663d9a417c6b510c62cda3e0c3d50b060f8c2c8821d2332180c3a48fe70dc11eae33a824f04b6099c1388bbb17462fec32786252346180a09fc00500a201141f383d505560b3431289c713ba2c3c581801d0676309c027813f0c5e46a4325864f007e312c5dd8b5d04b6425c03d8b830f4e02747d8852f0c6104fe19d8c27009e007433a8c4f18961eac127825b04e22eec5fd81bf0492461459b82d91706026c816882d105e20d43e087b101b601e409f87968f5718f402781bb037201ec3d387ab1f621ff4359902d0c620b645c1852f062a05dc0d0844317f5313e19d8c2718de319c2208449189e1d6c2f6878e98df093c12d8271177641845fd4c67809e007403d905d0f56318e16c87fd0629308e32186ae961f00141ea83e7059a190c31286750cce09f450bc3e707ba06f40dc86b301c20bd24eec051000a2b4432182c2938f06f40dd8f71090a433c25e8f9f15a112f624284bd09123e7c61344bd890a3e7c6074051800a0f9c0dd83d5037a014425e88311ee20b344b34831890a433c2f9848d091628722f9cacd090e2b2225ec051090a011400283e707aa20c416689c7091a122c4ee8af315f62bfc010862309b212f423480e915d6148c5748b0f009225dc0c081850be5277613a83e707aa0f741f1801d14aa03a417d86c3174e305c15a91790c46136425e84690fc22d8c29187af18ce0d4c50b833313b9267e4cf899c938f269c022483180a2011441889a78d862b62418c1bd03763dc4022848d05df1b0c60b40e987ce0f740de81b901d23d5c1aa4051808a06ec0de805104ea20c47b889a7003a271c1778a55009e01ec3d48f410d86308a629c4eb165d308e60b860b08c61b34261917b18dd0bbe4e38051008a09d41774c1b967a2d8c5c5886901da06145e1815706ae09325f5c04900963d7c58e4a558d8630ba4e3c1bd037620c47b889c7143a014402289a7003a001413a8a5506762fac3278bb7009a3ccc03d8b330f4e1ad44344beb8c1619d435990af186e18cc827801d1d9e01ec599804d05e22eda52ac33b0d9a30ea50ec33b1815271e002867500a2011441889a7003a06f40dd8f710c4a09d4027807b0f521eac3d787b90ffa21cc4e390050c12306c50e8a2d8d9a308a50ec1bd037217b43a286950d261e4415584c30882035c18a9053165d271e02880451062269c13a801d2359269e0de81bb1ee2011413a80050cfe2bec01189c716160cec4d38aff0c6a013c7df8630938f1b0c02249a780460cec4d38afe906301140288275000a19fc1f383d5059a1b0c4188af31616008419d8aff0c6a013c03d87a71f6218c44d389b595f6259e3118966934f013c54e8275035a01ec2e587a91e663d0457484e5229920c6022805104ea00740bf88310c6a013c6aa807b0f5e21cc4a5849f21d22e724cfcf550521245e2918468920f04645bd483184ea19642ca858b0b0616445d08d550d860134024804b185e2edc5998b7f037e428c1b982968be7046457742ef9e66124c02283e707aa0f741f182fb120e24948dd8655049a3c3c7af8549070209e41d682cd127a0c0c48b405180a205fe249894a80a3014456c8acd09d63ccc5564051808a001433a817f049e09741398abd158a193c12581bf20c246141ab8aad15c22ad4028833b159a14dc81688310d5e214c3a785f282ff00144d382ef15922aa402286750cb206f40dc833b159a18d44da8ae1138e05fc074905d155a193c02a902d08f22ad4297809c82ff05fc02d8055157a0bc4556417f83760f540db83dd037240b423c8ab50a5e05dc0bf81a1033a46845628ab1089a110c0e0899e938f00a4305882d10663d047b4887308c6261c85884c315722b7431290ac936b192c85749a7808a1b34572498784d245e2177caa9008a06ec0de8f71157209a48bc86c31ed22b6443781bd03763dc455c82690c1a40141778acc92cf1364040496392c6193c3258bca92c7)))) (q (q (q (ReplayFast.packedGroup 6 0x6f45708b07059e0322570cba503b2026c5f18251114d2aa65548004922f189c48b4aa9955230fc55a8c13235200c456a8acd891a252a562c6b7040d2ad601e84db1fd52aa65548ad51ec630ac02287b718262ab6244894a95532aa4002803101212aa61f383d5036e06f41448045059e00c40644a23837606f403780189437185c0178fc5040d27161a08b60933b01ac1b9824482931efc35a822901b6052400549878ace157423d48ed91ee07ac47148d98b5a0ffc3a048d5831204fa43acbdf09162f6a409c30f00c62cbc2438b32901301bc87f40b3816623923f4c1bb036e4122345c68b175609d45dd468b84b6098c5ef4671832a01da043c0d91381009e0228027155a019c55e8065156a021c4048671050e2b141ac8aa915821fa456a82b907aa0f9c16983e307ba0df44894671808a00345608027155a019c04383d507ce1fa416988d5008e2b5455482b91026190c0348acd157a19040328ab50b2a0f742c18ab90c223ff43ec87dd0d6a21d4116905905b20d8c570817d0d66039c56484e10ce21d6c26284530d162b943bc8a22901301140068ac1004e2ab4033808707aa0f9c3f482d311aa011c56a8aa9057201a45668abd0c82019455a81b91382447c55c8ffd0fb21ad47d89059029e202423c48d5849e447c8d9481395821afc56c47e9810e01140138aad00d2019c55e806515820f9c1ee87e915b20bdc16e88d50c8a0b0a3f4c0870fd2093c40947e98cea021c3218619008a009c5568065156a019c55e8069159a0f9c1ea85830fd2204c14382cd0d2a1994242886115c21ff6857813a8fd319d4321861900ca2ad40338abd15820f741f18ac506fa0d643598903051a23b41558065156a01a45668067157a2b1487b87e90ffa0d641f183dd06fa06dc0dc82d9062a23640f688f091db19d4301800d07aa160c1f185910d2a088c8cc8749215e1b82043c045004e2ab4554808705b213d60dc80e4810f2ab40338ac115a2021c27a829491ab2ad455e8acd0b160f741f1859115c20e1c2a9853706c628da27acaad010e019c55e825d008e01a45668641045a1b2456a87e71ed2261c55c862500ca2ad400681b709ea0aac11183b706822ac40e08183116513d65568067157a09740238069159a190411687e90ffa06dc0dc83150d9a2b9425188cf03f617b447b44a383da2392043c067157a09740238069159a190411687e90ffa1b2456a800d036e06e4043831511d607b4468405186fa09641ac89e6804f01140138acd00da2ad4560806f157a0b6c1ee80d507ce0bd446a402791da128c56084f505be2b6432782d908e62aa404d8045001a0f9c1ea83e3004e09e413e8ad100a218ac4f0849f08de412c1698525069e088a028c473159217cc02840278c9e01140358ab515522b04023800d0b2a0f9c1ea858307c60b3455c82b5004e267455889c5158a0a5c84484ab15923bec3e08add069a2b54270832f098a286a4e2c24f037606dc0d3828102662b4428685250be64444564499d804e0ad412780ed00161f644c3912b15a20a0456248ed89ea0114251806b156a2aa456083e707aa06dc1ee81b903b23ea44678301060e070447688f315620b347b0844c89eb0114251806b156a2aa456083d5036e0f740dc899d046a07647d488cf09ea070455c8ab11ec21134562844311e5021e1558086933b0114251806b156a23560dc81d911dd128e23980d5158201141f383dd157a0bd403882db155206dc0dc88d511de07040f58ab1033a22ea043c2b5222a2ae2028d05d1e922b52022c051095a0014028830f010e0f9c1ea8c6f00a206ec0de8fe7000a01441878087008a0f540db83dd0372128c4ce82b5235200cc0428b4b0382233c45981f303e2238c8ac88da933b06ec0db81bd037223b4469801903d6021445c499b805e185c79b82b28947252c251800500a20c3c04383e707ba267417d82f701d2266a4cec00500a20c3c04383e707ba3ccc86782f513370a0c24844a3800a01441878087008a0f541ee91b915d2128c16f82db16162bd47e3897b889a2772251c1bb036e06f40dc88d511de07ac00c80851175124657d8b03090e2bfa187c623006e128c4e2408780a206dc8d4803500660c3c0438af316960704468408780a246a41ea83e7006a0b3418788ff0066011404382b515d5021e18783d507ce01448d48035059a124402281b7037225ec57d8fad010e252c2438aff219e03a40cf8ae91f522bba4bdc2b512f50c3e02891a9006600d4248804504d22bcc5a581c1061d12462488b0300a201140dd81bd133a3ccc59b899b1f32407c8d88ba30c9e099488d8bfb230a2e0a187c051008a0f9c0dd83d5036e06f4187801911a600d4166499b89222c0c02881bb037a3efc4cd501f96ba00cc00c499b89222c0c028804507ce06ec1ea81b7037a006401a82cd17460ad44cd499d89222c0c0288045133a3ccc1f383dd05f6124462191b921fe2cdc2758c26933b310c1f381bb07ba06f45dd82f705ba26748d88fe7806a00624cec1bb036e06f44ce8fbf803200cc0e08b5c892312440284f379e6e118a7ccc03523513dc658182b517453d3e7a78afa9ecf16542c585830b222bfc15a8ba09eab2cdc16d8bba98cf0f9c1ee8c669e9f0ad45ce497b8382266a3d5c59507ce162c1ee85830b2206f40dc82f712f5092603d8fcf2079) (ReplayFast.packedGroup 6 0x1b0c5854967a0ba001243ac04500e60a4411e806b008e009450b80050292021c03d87a71f621ea47b48bdf17462c0c59b8b8305660d1c275902d181e18546218c4b206a311a043cfd7008a003443a8b97184e1234605896714a902067eb8149008a003401280050372020431d8b87172e3d9c599808713b52e5e245848913c2303a5c3c025029202042ca858b0b0616444808b87156a2e825c3c045008e285c03d87a91ed218ec35283051f02310a55acb2109d62e9a31dcbdb164e13ac5f340818292285c7eb8045008e0094002867512ce18ec43a8bdf17ae01ec30587a91e82118c35984c30bee020231dc02512023f5c18288fe829301cc022806f02920a441ee806907ce0bd4023800d004a001403c8b770c762eec5cb8bab15ea2ad45d94b77891e02b231dc045008e18ec5f38c43174e2c2c60b8ab5891a355231dca171fae0114023863b0fda1ebc03d8ab505ca276c4348f4f091a3dc2434cbdf091a2f5a31dc63b207a08b425ec2e5164d05261ee804500d20f9c03782f500da011c0398025000a12f414a8079134605245f38bd717562c9c5ef8af7091a44da0a4c025029221a459e86c3166d21a634587a70d6a2d84434914918852d865dd8b3b8d862f0a4d1c48f0cd505260128005090a19ac6278ab5029212345d98b7b1ec221a45aa87ed0f5e268a0a4cab5189e2c0c5c18bbb1eaa026c0a44ab5966e1234597414982921e9c7b089a316b91a2e03f8ecf156912f63458bdf15ee01140348b2700de2eac0238025000a2cec89b84bd17cd2cee242848d0cd62f5a345c04507ba01a41f3806f05ea009425e91bb120119ae26c8f6c897b0f74022806907ce01bc17a800500f319d432686b2804b0014127866b004a1a2c5b08b07008a01bc127866b004a2d843128b07008a003410f82ab167608841a183410d16019c035804700f209d45ae8b0317062cdc00f81850136309c31283d50b060f8c2c884eb188619d43278fd30dc242bc3a486930986136405c84bd0f723af203cc66b004a1a2c1278b61160e01140338625001a087c1558b3b04420d0c1a0806b008e0f542c183e30b2221d45ed8b27169e2bdc5b9809b09d6007c0c28be700f219d43278fd30f521b8485787b90e9243e405c4b6196c22f7c1378b9896c309d41338ba2804b19ac012824f004e2b045688b0704d22ae259dcb3b04ee09d45e94b3b9eae2f7a583c03b160d1fa602087e895ab157c241479d8f3a426a55ac18915dd0e460cc808c804b00941f383dd03722b54570805d00c20bd41c88b7717a62cac5d788f183b20b6c477439195c200941f183dd15aa01841be805d07aa113455a8b3b03720764479839111e12cee5918259164d2c1e31282c9043d2b86022803123512b5602f804500622aa255acb6f04b22dca012c1a900492aa626e8fea94db28dc3548a6c954300c404649c5801a00c402248859f5622ca0d1c3d50b061a6434b86210e91054632586b2804b093c7d64005804a27140d18c2b009e05446098005174a00bc0128485095630fc137807b000a2e9401284ab187e09bc0d18c2b02a2304c30b84851109068e2498024800b068c006803b0009068e01281a3095630fa0d1c025034627162568ad4834700940d184931855068e0d1863502a2304c3058025090a27148ab86351676013c0a88c13004600942428aa10f4e01ea550c04f03721ad479980e500ce0b641168bbe938b013c0a88c130046009424281b7037a06e458389c51676032c79984c300ce118c0728bbf1042285616c8f36938b05446098025090a2a840d68977809e008c03d87a90f4e13a42728f411f62457c31841a384ea2f8a0a8c49f004b2aa40068ae11826252c4bb8bbf004a2cec034805d00ca30ac56a8b87091630fc3db861d2112412c583846f16c2315c0a8801d0a1a03b40c28ba504aa044630a8333022100964bb8bbf12962b846098aa9001a0f9c1ea83dd07c603540128b8700be01b456a8c2b091630fc3db908920962d8462b8151174a0b541a9833317c60bd416d91a71429054684487b707ce0f540a882d3221105461f383d507c60a1c169834f200500965708c13155200340a8802515aa008400e8ba5160e18ac86b4025955205445708c13001a2ad40d18b07010600943f48b6082a33d2455481d9138a020c0a88ad4938b2b846098ab5160e06dc0dc88cf03822d84554800d0fd105465708c13156a2c1c04d8f49049e03544bb8bbf1552011c00683e707aa0f745f182f505a60b6c0a8890f02922ffc8d387a72006268c4e24f499e922b540d1c13d12ee2efc5708c13036e0f741f181b9156a025458381d9119e07045b081a317fe0df41ac88f09e9303544bb8bbf07ce0f740dc8be305ea096c16d89c383b2270a4bbc94b15c2304c554804700de01840358c2b15aa2e1c2458c3f0f6e1874324908920962c1c5b08c57003a061489e827d17c625dc5d24f378d6a08b2575d1b510c52b864a58ae115aa12342448023187e30ac5758aa9001a288c5df8ba504aa2aa40368b87001a288c5df8f09a01e0024637c63f1e112bae554806d170e00345118bbf00d22cec023861f17c605445ff82872259054612d82db031a0d640a88fcf04512b86554800d00ba0184031805f16762efc6158b870c82121c61f8ae1051206e48088be317fe09647d44ae1970e2efc1f383d5036e)) (q (ReplayFast.packedGroup 6 0xc9431086ff0daa312c8168b83034246f205cc005007a137c7f54079801601cc00280b900f2006c0118021003e288c1f181ac80f302e4005800503460d1c1708079068e11cc511803d14390b8600580b903460b84511803d05de2f5a170c00b0172068c1a38025000a0f8c5d98f33009a0b8403d43e38c46458a170cbd723760b821a3c2490009068e0058005034609260068aa88347068c05c8005049201e61f383dd00f23ccc17a4249834602e40058073004a0f9c1ee82f704922eac5f3814900760a4424980e9097a27a2124cf3323760924024807b05c31e9c35a836716c1092636183468347002c05c8a23007600e432a806f0c16009400282e104922d3c5a586c309ba2d8c33a91c71636012422c8a1b16ce0aac85781a28493009405c800b0c1601bc1f187a90f4e3d047b486b50f92119419d806f144600ec3058249007201cc1f381b707ba3ccc17d88091e9a0a5c1d8837309ca2e641048493021625aa272c65517d601bc3618c1b092614bc78743e3831e01fa1a3c5950b16160c2c88f33167d0b86006886f10e63d047b487af08ca01ec03f804b0302092408c8b4684932e6c0848208835b2e745aa8625160e0b241118341052902e600580b9035a006c0a441ad829200140d684dd049106b601d803d001a02ac01285950b16160c2c882ab05c23d047b48f81174206b45ce42e185c21ea403d42e1837a06e4027804d00924712124c1b7019d06b63058025035a013c31a807b0f4e3ec423c83470e561cb43ca40b9801602e41708a550156009400281ad036e06f4027863500f61ea43d38f411ed23ec423c86c315460f8c1a38c170492137c7c082ab01a10d1e2e5860b068e118a1f1caa30b9602ac0d6803d0076305c5d3860b22860d1e25a915e85c3001400d802300421b0c124408185920202124c1b7037a305c1248ba6817302e431d80671e6502e61f383dd05ee02e45ed8be709d613d4593424989be0b24068414d801a3cca05cc0b9009a002c0558025035a1b0c5518149001a006c01d807b174e0b843d541499552001205ccb3b1755021e164803b01031374068400b808a002c0338081010e2d845d54087804a01140058067010200140a480870172053400e89db15ed05360228047004a01ec3d386b506ce1a940228047004a18dc03d87a70d6a08bc7d887a900ca03540068005035a30bc5c58aa308f2172c299814d13c21e8c60b40b9808a011c5ef8b031776310c00e8248810f0114006808681030524022800d000a0204043c087172e0d1c61340818016001433a804500ca019c0a48047004a02e40408aff176e2dfc00e807b0f4e1ad41b3902f05b2054461b4081804a011402381490016019c03280050cea02e400683e315ee020432590af0d9a2c5a1f1c0d5004a06e400e807b0f521e9c35a8fb107c62dbc1b382d901c90f8e31a84790b96001433a869f004a06b4816853307c60d9c82c82d9029a054455387a313c2307a1f1c69f000a2eac4b18bcb215e1b345e740b9984e2c0c5dd8b83003a1904430807b18961e9c50a815081032c0c5778af51626122c430400b8292002c0408c2716662f6c0128aff000a0d1c76787a70d6a41145db87a90f72007404d8625008a00341f1859114aa19d43278fd30d661abc11a8221043e0aac05c84c30d9a1a4c2f78c3a868f1214246866b18150206002800b0c4a05240228047001a0094040848b068e01ac272801d00f61ea43d387af0f723ec4439868b164e13a43618b3c89d301ac58e869f09d11a2e022806b000a189400683e30b22026c27584e916e62e2c33a864f1fa61acc35782350442087c15580b909861b343498b930bdf46643ad86e089d3011c81684e9044a258c006800513c22f5c60b8c1f215e28b2274c0252181139631a848b004a00140d68a9d15d21a2c3d487a71e823ec423c84e509d22784627914d15f50d1e022800d000a0d1c4f08c4e868f0f741f382f500e6011403886350916011c01280050b2a162c2c18591037201ec3d386b51f6211e42978347164e2c8c81e9059167e0d5c33a81790bde05445a045ef80f61e9c35a8fe303422caa1a3c48b0c6a0114023802500f61e9c7d884790a5e1ebc43986b50f523d041ee83e705ea01cc038800d000a06e4275834717ce2eac33a905906ae05440bc8bef1fc606845e94347804a122c002858b07ba4114717867501ce05443b190b1178e1d144f086931766130c0a5c60b08c502060228047001a00940028bdf16062cdc00e8b9700f61e9c35a8081170601ac5dd864110c5020659b8b03008a002c0a48073027a01c4002800d172e13ac621864f0cea011c312808105563e9c10f4081800a19d404d801d004a0f542c1807b0f521e9c3dc8fb1017240b42618c4b0ffa1a4a005c149008a011c012800507ce0f740dc8fd7142e021c03d87a90f4e3da47d8887501020b6417a82fb00d608d40058bdf17462c0c59b8b83068e0ad404d87970bde27040a58478801701140238025142e01ec3d387bf1f623f5c31a847912ce2c845798b6d0136036c0a5800a92cf0114023802500f61e9c7d8863508f21efc3d48967164e2bdc5b9809b0f2e052c06d49678c1a009431a8005035a355454e8ae912ee26d243acc2717b63d9c7c08b9e810301140408073052208f40238025000a0524043887512ce2ad431d8d5513b7) (ReplayFast.packedGroup 6 0x7940328eee95b3102409580c1039902360468aa10066073256ac89715933bb41a34ac1957a2b1c1398ad2957b2b0c5ea827717c12ae632287668b7300c4047412f8b7204ba55ac6450e352ac602f817a955300c41664aa7802205ea551c7330c052a7614b828f00c23fd252ac5cd0f2d28b606082cc94471de454b47178e2e1d9a50ec12906a1286e1098350942f194c40148018ba22002089c1a103c9043e22d84c88007044c001810e942b057c7e0496380ba0242063c0c712c50c6e0dd831b1e0525de06f897693b71e440f549c7825645f24e2ceef013e21a24e0c5e11df926d60528868934f1be41a749a1823604ac00c499f897e21a24bdc5f720e525de06e801892d70794786817a8f3b1e740ee4967869a0d3c01f821e92cb0c6c00c49638b7a07523e6c7150f991bde2de840b0dee17bc76d85950d3a241e08d801891ab3b6c3fb81d2914f019c125489583a63b6c01c8ff690eb0c741f6486b8bf617dc38f486983ca3bbc03280e290af005c0bd48558d6e0822418c6db0c0520be26e84fa904f01740ba481380c20912401c5e1087a1d9a3fec6ad0c051f36388860285fb1fd417e47c988161bda097c409025e031c0ea47c18d06434a3dfc40b1db51ee614f82ce89cb128427244bd8b7612f209fc25b027d1eae30b911c8f47015c77f469d801e1a723cbc427100118562e18f0a88b3182422c40458c2a01121b4c0f706d11d6e029905481df06cc0774745830e1f321a3c423068d0db602d836c839718640e5472d8b4a3c6a395c4072265077601681dc8337066c85d46f78b72316a370c54d1ef91b6612e90448d170164816463b885e40322f9cf011f4117be0db88568b2b06e442a433d880a07420abc62502ad052619e81488b17010c8844583880e438a299c5bf22c913d60378f0e89d3010c80144e58bc2034c0f58efd0c961c7a25ec72f09b2133c7e58f42894310bc8c5449183a6467c06643e38472017414843a3881a04a437b834e86cf08cc7ff43478b9a200a19dc5d9086e1d8a177c40f1d4d0b861ed8249879e0b3a100c433074507ae2f0843d0ec506f60b0843506f906b617b82fb013e368a0d1c69108a905d621e907e82af00ec1648222829b00843068894829303cc36c4119809a0d9a086c05f01e206640bd41038206043413a82631a8104366a4825b1a85040e6418c8504ba321a074c145028e2732068c5490e39033e32686ae81031d142f6878680f307ac0f988e2808b0ccc10440278a260ccc4f6402589b21a4a005c00b004a018c570400b804a124c0058027000a2b04012814915a22aa4006833b134d00960058005010203440128027104e17cc4a54025938a03440408079004a00141878aa9008a040c067817517b5033e02f806101d22edc57f8b7f0c6e033a081c05d1026252a074c05f00c218d44a5848709222ecc0678b7a81a301e40058025000a2f7c5688c27138a2aa40228b0300c2017402f8bbb166e2e0c32080cf813607644534081895a01e40058ad10016009c5608485093e2b2400284dd004a06dc55480cf003600e401d82ab15622ae405a91110fc2144c7b58add0c421b345728745010101e625580788173190402d86b51fbe08b2040c02f0c2e450c23284c30a1a3f0a03cc0050c323b4c00286191f3e002c01283e707ba0bdc03c8081001a011c05c805d2376034407483e707aa243c4808289059903a61ea83dd055619b4145897a81a3001412480808173002c0128005036e06f40138ad9157a209c81e8ac90fce13747b480d105560b2455c80b5805e185c10340818172001203ccac115c22f6c5f3805d09d62c9a005c005021a002c03c8649020501e6002800b021a12143e0800501d2043403c814d016a002c01281bb036e02b4040811909122edc026903d027e1f9c0c08f69031e06545ac8bf710d604c45878c33064a2e7c30982088233055c63380650231055e6298c0a829b30bc24489e1182d0526323902a82332ecc60b88d516f502060108023036e06f40568c4f01022e72086c94b0956002a05ac00b09560014074807917b602d44a540ad894202b205ac485091202d2081c619231901e60058079000903a6002800b001a02e602284ab09ba13e2043c087117a041c46b40878216042445940798c8e186482b400b80e6009400283e7036e0f740058079090a209c4348087091612346058149001a006c01c803b10622d545ce8c1701d20bec3068b2f00920b7c4cf80b900ee04fc3d487a717663da43e486551e1e3d341048f5f0a5e0d5c081815716f502e60c08185120d021e03c800b000a12144138869004a303c5548489184e008c24283e707ba003401c89c716ba310c0748b3705f601240438077027e1e9c5dd87c90caa3c3c7a68f5f0a5e0d5c8348b82810f06040c28119170501e6005802500f22f7c05c8c0f0046021c5dd810d184e068c320804d00f6053441787a683470524005410d80160d1c03c800b037606f40868ba300760062086c00b010e01e45dd8bdf004a013405c8c0f004601ec3d386b5207a310c32687a91ed23d0403981b70402185c0a4829108ca082401c8b5d0212042c4b28ad51341021e03c800b02fe00140db81bd184e04340438ba2821b02e4607814900722d7430b804f0046009400281b900f604343d487a717f63d047b48fb108ca0774104850d188e))) (q (q (ReplayFast.packedGroup 6 0x2ee46a08bb4894f00d439a87330c56180c31786c92172129c819846d09b231626fecdfd0d8630c26fec6c30d9231546a0830f1831378e35a86d9178a13ac5dc4dd1985230442448ad29b47182c3048c1c9aab1904128875b0d6e02d2633c40718cd081e15b82069a93018401a827b0121350e2f585448d0f1a1c34289529a83182c24390049a37190c327829099b710e40f28f1d1ddd15a62ed842f03c9082e30b820a89ef15a427b850d21cd33567cb9058998f01740474cb7803a32da661c04d196f096c03d4c878c823f725b1c27104d637ca105c20b08cd2c8e00a8b6288a31004591845093cb1a1c4f245f387de0c4434285f298cf1e143a44ba1862e2e82630c3190756374262dc4390bc243ac0f2815b12ed315e2d088e498a70c44225476188761d8261fc64708f5211e39686eb108d306e61f848d0916395a1e5c3ad07950536137814c8d3b06dc34e44218842306a40fc3b1103d286e1db8a1a9003109c4004045805601123f2c05b0fc9313e03290e48f870fcc3e1451180b61442240c54b00da1202625c013001a0322621c6550c0530fe72c84891cc530ee66a8cd1090e334a591c3d9079e0d32560c0170022033255ec0f502651d362df874c94fb29f455e40798bc601e253ecac104e209d45fe49a193423b6a12cc259164525362ce859b129912462df8f31013e1242467c61b0c3e0d3245ac61d08dd22ce3838a7c80f301e445a81f9119d01e603c81ef11652bde1ad89f684b32bdc12c825d04e6330a12ccaf7198e096467241ff8c4a07fa61bc1ef03ea26ca617c59f0b3a254a468c90503f623425d9c803087a42840f246238c4611a2514c4370e222eca262c4c5145130ae03180350121309e01a8962838b1cc418c81c49617309c6178c2b04ae09bc5854c2f984e09dc1308b0a985732cc1318de0984f309c615825304d62c2a615ce2704aa3392613cdfd1bc6097c65b4c1fa33a236c0fc88c096472c8c70d8e1f04ee3302591cb2319aa09846674b2384c6097c72649df8bfe142a186d17703f607d44674301861a248c60f830113bd23ae2ff85f70df10c1e47788f3060e23aa546c25d06d90c061808904934f167c2ce859b1519243e48781f303fa23ca487c8b503ea23021cec39d0726240a480cb23134d0c36613890f061a240242bc01310ad309e181830711fd307e18089149837173c0a781da93ab107420d89d4982f1e5c79387c098273c9c3a04a2d82ca08fc1c1413b8b7e04ea418c6ad0e3d0de631486fa81ef03dc1f641cd841e28b208fc0c1023e073207bc37901ed20160188fec8cfb003c33e40e1801e003407043f79062165a07bc0f7044f1b74191415588461c1c0aa8805044d071e1fb81c697cf455408a8be72321071e2d381c697d716f408f8bea903f057440f4c0f903a0d1a605c5d10d42318220fc29b083d2ffe1d7809697f7053c40a40c7881e031a5fbc2631c491cf62118154855f0fd4157832f064e1cf25f7c2e51c492fae06181ce97cf467c4bb4be3a15208aa5efc3f30e81267e3288fb68b0f161c4cf479385360fd43c94bd7895a41f25e9c00f002e04da5e7c0e70cad2f2e8aa919f026d2f1e77084fa97873c1c7ba4411880a43d20d1c411034515962b284fc977f10441f64bbb8c4e1bfa33ac2cd0cea2ede312869296e7005c00a80e289ab13547de469188221a445b98f1297670c841bf4335862e0cd25d7c23308663cb25d5c43903721c3c55183ec8eb3005c00880ca866f1bac2d28109066d05662158ee482ab17343ac400782b2001c0aa4ba787f21f025d2c20f018a0b425d1c03101952e860a38814973f0c7c1c04b9d8d6a0db25cdc42d1dc91c5e21b8716973310ac1d6844e972f191c301436784020f841b3481f863e0d9a052c2ed0149107e20f86a30b9a207a1e5c233085e3baa15ec3cb064e0af240ac4230e0e3fcc1a3473d902a228c39e4b8b8c3e08825c3c61f05a12e0e2118e7296ff010c8864b7b8c361bea5b9c2d3059e00ec8944345881a0d142284b6f883a39ca3fec6ab0ff92a9e5ae8aa701992db632786ae96cf183410442c187e20b025b1c00d02652d86281859696bb004c00680cc843f087c01a834a96b310047f04b5595ce1b1c56b4b4f95be1ce456b4b4b854a02fc83242b185621cf25a3c61f0c360d425a0c6010bfa1c7a59fd0090e792cf67278deb0576346a10fc34b1646087a34ac6250d291d6638387588e1f1cd43874b3b8bfa1a520b6c16d02ce006259bcb3700d60bd243ac73310e92cde17d82f50497193c1254a23944629fa2dbc5b71edd2bfe21e89c48cfb00340714345868a14ca052c0a50cf911562dd84550d1a2bfa599c827011d271e2de840b138d19be36a866f0df12cbe2848596920f1f2420581b70b7a431c2f7869d120e1efa595c5cd164f1c1c1a384ff028e3bc2591c34b0c520d3a3a1c3fd058240243a14b21806604ca50dc12514352c762178eee9637194438d4b178ca61c6a589c42f1e3d09b61368e1e9617330c657826d198d2ae63218ab8868b0d148aa4afb95f637c47458cd495f72bec131826f1bbd21062e88840960705947a54aff83d6034c325813a95f732c412b8cc08153161c05e80a895ef09c413a825b1c4d2bd63c3809695e7333466f825d19fd2bbe18c837c904f017c4134ae99af206146d94ae199b6337c39c8cd695bb) (ReplayFast.packedGroup 6 0x129e36686c318e10436142827b05121cc45fe8bbd021a129c1ab835b189a153438e44a797c22ff41eb83df094e11342218a60894f2ef41f483df07ca0dfc253864b05ee31145f082dd1d9d129e399873108ef153438c410d851209ec5de810d18520a145fe824f170a216c1ac87eb10162f848468bfc821b0a245f0827b177a014c2428285021a11dc16e82db188a14d459c4477977a2ff45c2835907ca0f7c1be848507d2129c29a82f708ed129e5de8bfd170a0d641f283df06fa0fa4295410d851209ec5de828517fa014c24283e907be0f948508c4d06fe0d6c08684a70a570bd423bcbe117fa0f5c1ef8476894f0434144827b177a0a145fe8053090a4284626835b07ca0f7c1bf8be107d20f5c77582f708ef11342218a32821b0a245f0827b177a0b7416d8c451dd62ce2029c28908ee04340298c28821b11dc144824f146a1ad41428bfd04f62ef45f084a7170a3ec4398805b0c820db482c8c87207a1d6c16c8357021a14bc2a38c4480a711dc144824f146a1ad41428bfd04f62ef45f084a7170a1ccc398852b16720b6c029875b04523f8c31783570aa23132295c28904f60a1423b8be1049e28d435a8bfd177a129c5c2803507d20f7c77f44a78e6a1cc402b8f7f06b240f431782291d16311223bca351f621ad4142827b049e0f7c1f28b2908ee0df425386d90c6e14ac5bc8b1f11d62e441ad905904562e0416e849b0a6a2e32475c73121962e0402d836d190e40f416c852f0a8e2e32295c6370e6a1cc402b8f7f205e08b481e8c03180e0b645f144a784f60f941ef828508ee0df41278a3516523ec41f487330b121cc45b88ef51cae2ee402c868b08f22f3429787230c960bdc6f18b2503ca039223bc24f04f60a1451a8b29094e21bc7a084770c5e18dc4a08e5688ef093c13d8285146a2ca435a87330e6211dc47586d9045a08bc16c8357021a14ac32885518aa21c8a295cfb1049e1ad481e822f06ae08b416c87310e3a1cd4398852f08f23c1a086c357049e28d435a903d1f620a140868b2d18063bac5fc8c870a5e067c627410d849e28d435a903d1f620a141eb858907be16047f18b4318da3bac2268c390886321c297810d0a562da476d8981011626bc4e281c1162926067d88c870a5e093c62748eb88ee093c13d8285146a2ca4253886f1e823ec439a83e907ae0f7c39883e51da62ee423c852f13023af41bf810d11d62d345bb86b9176a067c0ee8179179218a45d549818d862f12475c27b021a2d341428bb1049e28d459484a710de220c7a08bcd095a1cbc4c08bb50c1607740168bc908ca14344754981a28e40cc2868bc90c121b4c19886f086bf152c1af494187ca0f7c13d82851d4e0dfc39a873316ee180c5da8629179207745a6854b021911de66d8f8919b6093c13d8285146a2ca435a87350e6211dc02d894113020b74783cbe31861260602d8f03049e0f5c1ef822b06ae1134221898103222d6c2a6810c92830fa439983df0e620b6417b822b0c960d5c2a6872288ef09ec1428cdb049e28d459480350e6a0fa41ef873108ee3cbc17b44779e0e2ee478183d707be113402a8b2501ca110c0b8847712813c1e78183d707be11342218f0a9477022c4a549819476022c4c04cdb849e09ec1428a3516521ad401a8ef51e06093c78382d919b6016c115835b1871336e7838f0307ca0f7c1bf805f07ae162422684431e1e06040c88b4d19b63d42783cf0307ca0f7c1bf83d7089a110c7838f0b9e163c3e4a5808b13213c2e02f818103222d340868f51011e16241ef85810aae27144498f949e0f016c61c835b14c13c0e5fc805b17613bfe77582f700be125c072808f23160d7a77ac49712953bae24b85349dcb193435c4b298d6a2eb45ea882b16ea2ca45f8835b20b22f74769c49b22412ca635a8bd510562ca45ba4ea7892e4282594c6b50e62432c2a6819f17ba0db482c82d906ae151c5f484eb189e2ca251ac27b0512093c4368a3517c22eb431b865f207e182c5f2830f17b128d6436828504f60a2412783df07ca129c5fe8bbd146a30a402d8ea70e0621841ad8fe306fe2e143f6819f1066321c297810d16be2ff41eb83df089a110c0c8898a9d4f0a2413d824f050a21b42538bbd146a30a4320805b189a3a9c11687ed1066321c2978ed31d7b192c75e4ed387d20f7c17b8ecf97fa0f5c1ef844d0886248a75ec7330e621c62753c289189a09ec5de87350e620b6416e8c4517c7192c35c4b778e6a1ccc3158602946b0a2451a90cb189928d6144827b050a2ef45fe824f0e6a1ccc1ef873107ca1c0c31f835b06fe28d430186050c4a18a46208c490da62ddc6228be31d170b6435c4be3977a0d6c31f8063049e08ac3f5885322021c325bbc2dd0ce62f8a51acbbd06b60fa41ef864d05ee311416e849b1469129e01a87350e66129c6fe862b0c06193436486c316ee31526fec7350e6637f4301862f0c9a43a472cc6c31831387e3618c549bfb189431488890c6e30063648bc091131b2485c8c58894f37f42538e571c5e0b646008e1f21721b243988889185a30d436680811879222685c86c9151a1fb44198c870a5e222460a8c1d0e621b340408c249113016c85c86c90e62182c44486cd2036002463c808118e9300639a872f0e621b343648f07181230043c38ef50d25395e31a8637177138be39880e69c3f)) (q (ReplayFast.packedGroup 6 0x2654026824f015a04fc1a187df10e61ebc65b886d207a1b6408c82d918322cc457e809f12fe40bc5be8065130243f460649818e6a1cc4772497f98321cd43988be3184102de6d1824f016d1f7e31b804d17b2182c26f8bed0cbe182c43788731e821ebc82f81dd100e14345a88181007e0d0409b80f103122dd226fc7330e5e218a1a1c13f015a093c39a85930e660fac2c485810e5e18ac3ef834312fe267c5f8845909bd25fe1a187330e5e2f7485884df90c62fb21a1c8730f5e013403d801d219a2be2106c62b0e6a1cbc1a1820d18b22c4426f869a910f01947b9486386860de23efc24f009a40f45bb8043027e02b414386c90fbe192c4f08c548fbf1b24026903d16ee218c32687de90c72ddc32b89a318a91f7e5bb811905b21cc45e7413f815a0a1c029824f17c22b4c5de813f130226a40218b770c5e19343258c29189a21845c2897f0fda218c59c87df110d25fe026897e9353260409f80ad050e014c5698bbd009a2f84127873507d20f7c3988c11004626a417a8b390d7218bc57549a9815a0a1c0298ad31822008c4c0813f177a2f8412789af110e1fb43d78cc2910f013439a87311352313431f822d045e0b6435c864d1852221c41a87b11985221e64381a1110d26be4c0813f015a0a1c0298ad3177a01345f0824f170a26bc5828cb70f4e1ad44d4905b189926a639a87330e62192c45286b906ae26a24d7c0ad050e014c5698c11004604fc5de804d049e16241ef81e51fd2039403d806905b21e9c5ce8c2893530b641144981827e02b4143805315a62ef40268be1049e311481e87ed0f5e260460889958046330a4c0cbbd009a2f84622903d0fda25fe3d78cb71203433458248878a5e019439883570e0e40ec4cc818f16bd1f7e032801d003e2c147f78b5e827f02b41438053177a2f841f483df090a04fc6e8866105ee311416e8bbd07be0f947b2900f170a0e1c626874586c628e2330c73507d20f7c398864d0a6a0bd435c413f890a02b4143805315a62f841f483d70b0218ac8a3813f034214948ad866b16be2c140ea8c4105a60ae40c787de827f2ddc31580ad050e2ef40298ad317c21cd41f4859307d616241ef858107ca2e1409f8c290a8e267c32684e9070e313417b8c4506820edc1b182dd16be06144bf413f890a451c021828700a62b4c5f0824f07d21ccc1eb8731219a278429282d316be14ac2748185212e0ea409f8c4d114a31122a8d0cd13c20b4a2a3c62b0a8e458c582454787d20f5c05589a305a5129e0ca807c89131ccc39887190e3614bc1ab888683db014c127807b00ee12146e881930aa2451a056c0ad00a60a52056c4890a8e014c1eb83df07ca1b9c322866106fe02b4253810d089e07b43a2899514ca0e4c53a47458e660f5c39783e50ab2067448044a7821a1cbc3988a6515122a2c542876b0e0e31e20f6cef314e902b630f81b503da451c02183e907ae0f948448523015a1edc1a782d309d107b61f283df06fe0f5c0f684a7021a113c3a2878d1879221e8208c86836b1cd43998b96836706cc0da879a8cb31cd42c983eb0b121604610899f181914ae00e801f15d912262448bf516ee19645fe864317aa300c08686c518111226029829500a62b1c4438bf909122ec41f483df0e62187c5ea852b0cc2190c17b8c0311ef0b743508a3e910f1cd4399865917fa187c5cb465980a6196414a4853976a2ee44d18bc090571cd439880ce900f12348b8470d8916123460645518a4a2d7a2a3c3e507be0df402983e90b12163c14a80c70e1a190c32382f70aa615446038bcd17e22e4463683590a8d15461ef83e506fa201c41583e907be0bdc5ee8bb90aa230c2415c3e907be0bdc398882b16e22f141ae853714d920ae1ad882b171a28e416e8b7490570d6c29b8a68900f0fa41ef82f707ca0df45ea8bb116f22fe460183630a6e23da3a2c35b0e891e36612848915cd1d16397873114c229c43b78a728e1b014c14a86e78c3e14ae39a8aa2894f2b8c61c8489184107b655f8bb909122ed2086c3d707be1cbc39886e6818f1ccc3988ab480a7093c13d828500a6043429580c7090a432c0f68b77228e432c0f685250c96395c1f283df06fa1cc438e852f0aaa129c5d68bd516a2405c5ba44a78e5e1cc43c384a683db0f941ef837d03da121c5be8bb517ea0d645ec8bb507d21ccc1ef8731114a0bdc2a38c1883db0f941ef837d03da2f72288c5270df107b639986cd0d8630f47f88c30818f14ac0868053090a0a1413d824f07ae0f7c397873103da031c2888bdd0d9a30f4373c5ed089a1e32288c487100d031e2c4858f0aa600d41eb83e50c56451c23690330a1a14941a78223018e14446038bcd17222da43a28c748a230f5c1f2834f1cae0f7c1be86e717622de45fc8b53180a0d8c29b80ed0a22292c08289a88dcf395c3738b7117722d345e4835d0a6e0cc452546e786b61b9c5c78b491702182419886d3110e4162373c82b0fd6214c3738537186a1d145ad46e786b61cbc80b8a6b14961c343738b6491ef0b7451b480796fa2ed45fa8bd910560d6440341ed80c614ac0298485050a00d42c483df011e07941ef806307ae11342c0848520fa3b6c0f688e38aba421a251c4a3128907b618688f7128607b447149418d822fca475c72f0e621e24253455186b6151e16e8a388a57014c24280351119) (ReplayFast.packedGroup 6 0x267c192864d0a1a09e41158c6d0a4631a436986f111021ad413ed02f1eca2e32115c62b0d761b0c115427990a61aec5e2423b84762ed403790cf046d08ee1128661046f30643618bd882af014c2398485003a1cd42c983eb07ae16241ef85810e620f94302865b0c0e08544cf885302ae368c32c8c1509be02041bf8bf5184a113c5ec835b088a27c20abd1470a460d0a03fc0531596121400e858b0c560fa41eb89a322b60b4a029c053091a055c10a8485036a2afc39987350c0619342c485810b260fac4cf8ae3003a0f7c1f28f65156e0e1c1b18adb157e0fa41ef82f71586097403f41b5803a30aa0abc053091a121431486250bee182c1aa9123008e01b40378063156e2afc56b8adf155e18dc3308adb0ce60b940da815715c506d636983630bea05fe3f7823080a70074056805315a6121461540ad8c3e06d2029c485003a0fa41ef8157189a3d945c280531e7e2ef41b18661188a2f8417b825b00ff0b744f3405382ae0f7c1f29037070d0076056817f090a40dc0bf801d015a09f40298acf1852123403f8c0c82ff00740bf80ad17ba09f461487350e621b0c5b68c30842f012c0c68806842b1cd43998c42827f19548c040258e621aba00ec025015a09f4029801d15a618d4561824f0e6204fc41988730d9242e456b8adf0d9a0204573413f827e014c0568279003a2b0c56387350e660f5c1ef87310c0608dc22684431fa62b6c0f6ca3d0d522a0a09fc0ad04fa014c00e8ad300fe2b2c30580250c6a2b0c12786250c52085c10a8ad715be22244378f4103ba2acc09f84790a5e07b455b868b016e2b8a0f6cf4103ba2acc44182c9033a03c457181370da6143437784610d02219a09fc63500b23cd455b850d033a3fea03fc0ad04f20f5c1f2849f00fd0096056827d00a60074569827907ae0f94242848700fe2b2a00ec473015a09e413e805307ae0f94012801d090a374403fd1470a4614941a787de803b02b413e8025009e11cc09f807f106a1ec40f6801d120101fe01280ad04fa04fc5bb8653047a08ec3178be104f22ff412786310a5e01fc0ca87ad0fbe202c19283a4827f02b413e802504f2013c2398c11004604fc0f6c0ad04fa09e40f68bfc827f1e9c7d8813f189a0504622810d17c22ff41eb83df0e62113c62884450ea22a0a0a0c7350e622db209fc7350e661cc432980b70e3614bc11986310c721ae46224025815a093c39a87330c6a122c09f862b1fa6050439a872f207e08ac361802518a908ae39a872f004a2f920a0c0ad027e2ddc329823d0476093c245863510da3ec4318852f10e61ebc03fc04f00f6007400f822b027a01fc0c081408457433458a868b15e105068668aed1ee62bc209fc0ad04f205045ea86cd027d050611580ad04f205041a48bed0d9a043463b4349809e093c399872f0c520de41a4857b100e1ea47a086f90a1a218a2bdc023091618d43928193153e3504437886d1e823ec4431814b0c62168c27f8517096a172c2bd43798e661cbc1bc41418456307431480ad17b21ccc3648c150d86050460c42c98e661cc4329837b0e4508ae2458635015a09e4127822b217221cc3d7807f032a2fd2115c24f0916013c01190b1041b3e1443940b78e661cc405b413f821a302205bc6530e3102b6029824f027e02dc55f820d176a12341158bb9218221bc7a080b7027e014c55f820d176a1234056824f04562ee426f8bc903ba2d3401f88630a1a069c1a0813701e22dc402788730f5e0624403422b891a05fa0abc7330e62055a106c0b7027e2eb424f866b180103463998731163502de09f8053016e02b412786371586083443686b50db22abc11580d115c640bc55b82c9159e016c1b6903d05b238bc56d469b890e0772164c0650a9643bc56183e907be1cc417b8adb05ba291c3838a42845708ac82c82d905ba2b3c4c08ada81a303441ab837720322ada068c7330e6203444528acf222e2b6a106c0b700a60834565862b027e18dc12787350e5e0b2481f802515ad0b2605b8053041a2b2c561813f090a1b243358ad6841b014c05b8ac3027e18dc127860b1a82197c56784850d86198456d41578ca2152438c40b7815a137c09f80b70d6a21b434d848b049e083447586c90fda1ebc0268cb70e6a1cbc0ab845916220b2462c4157827e02dc35a886d049e1a6c245804d015a083447586c30d921fb43d78cb71066321c297873112fe265438e864b0752387c0ab8b0c932b1cd43978009162a0b26164869492ff1cd439886af091231b2475cd4117b1083609f869b091602dc35a886d015a093c26f820d21622fb2106c13f016e1fb43d786b510da1a6c245804d196e1b2409f80ad049e4014304820d0fbd218e305848d20bd1a6e09f869b0086127c4f089950d9230b43308e1e8d3702b426f80b70d6a21b43f687af0fce3d04026813f0c6e1cd43978863090a124c5ee8c0d196e1b24011814b160230b4261862505921a6a431cda3049e218c246865e90c72f6460686611cb102de026813f015a093c05b8485091a122c4bf8213076623ac5ec8c0d207a218a475c11905b21cc44f0899501ce23aa4cacbdd17ca198435d8be892ff25fc3ef8bd892ff40f43ef8c0d10c7198460c47df89d2154602183e907ae15421a1c6070c1231644d18c34816f02b4399872f10c6093c056813f06861f7c05b88730f5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec423c863902823112040c119025231340bf8c1100021cd4399808106f22ff4001801d07be0f945de812f15a612b41838b8506fa0d0c4f9412f80b6008c12f84890c9631142758b39025e1e9c253412f8d6a3ec442d9059190e2e141ab852f033a221a040cbfd18221b8c00e87350e660f5c2c083e50b1e0d3c2968b5f04420cc4289803513da180c569865304be2ef2000c17f02520d0c000812902fe312439786290e661be400e800317c204bc5fe83d707be1da4222844f02ae15844fc400182fe00741eb83df0e62000430586071b460d245fa8c1504e602042278c25088a27f2000c17f0232000c392826110de21b44398f411f621ebc0008c05154a307411d80b714562b7a05bc6350046417c10b863108c613fc2e584b50b462132000cfb102fe0464001801d0c52460c05b800118422fd45ab8279095a2b2c027801f032601f213cc6b50e6a1ccc3988a070c06194c3258bb518321aa41b64001803a460c314863500061ccc39786f90a1a11944318001005a11e4559852f095a13dc2b18fac84c318d40bf800306ea197c05bc01d230618a431a817f0232000c399872f04c2301c5fa8b53005a1be4286846510423ec413c86e1016e2de4297805908f109e631a8473000600741ef873107ca3c0c5d8847904c614bc563871d060e0df2130c00304ee098413c8a2b157d09e631487350e6609e457183798ca6180a1bac003180a197c11dc27317d905fe08c81290006137c0bf8c4918ea08c45e48375047612221bac25d17d908ee3258c690d862fb20bfc119025205fc626805118f21b345f842318e661cc432983750e3505fe09480030e6a1ccc3988051074a0de431a823b0e321c6c297854d06ae0dd4230805b0462321c358883505b205fa230cbb5169a2dc40ee8059208d08ee001812900a20e941bc86530c9608ec5e886c1178908ee32584df000604a402883a506f21cc411883570e3a14bc643823b105908c626f805104621f9c11dcf4104761b343608be88463016c31a9059046209743528be886f31cc46088b5f03ba208435a8fb108c218bc329864b177a311402d8c870a5e0de438e44618e661cc438c871b0a5e0dd46438bbc874b04a4001801d036a0d040d385f70c4a0ef41ba8fad074a2b4c5de848904b62f821d2cb55074a2f043638bd0874b098c244437986ae1a94118415797c22ff41eb83df0e5e1cc4628844f088a055c500434394fa09e60018a2a82af27ec3b689fe823301440ab812904f204646228be1025230441a186cb18810d0e001801d0e6a1cbc58386250d261a5458284c3055600a41bc8463104a0d0c3dd8bbd01ae06fc59c437997c2000c00e83d707be184c62484df17fa113c22285f1170a0c1c53e89fc8687016c5f0801d160e2c14001882110523ec43d8868b196e2e141838ad2823309e40ab81190d9a2fa208cc7350e62039c35782d90c9e04644368343000600741f483df0d9a0d24802826315860bd42568c268693182c5ec411980063ec434586b506862a3408c8ac3003a0c1c5ba43438d9a2eb2183c035224d09e60ab812918a231c46128279059331943648bf284f3182c001801d0e6a1cbc3988b070c4a1a4c34a8b1917e6130c155802908c6208441286b50f76035c5a281bf01ce2f4416c8a8c82af055c02886c3128108ee63b8c250d362daa0dac03f22a1055e094805118a21b145f0412f80a23142094c4ab02ad02ee12f906280a712bc0ab4003800612140ab40518bda1cbc3988786800704a40288053090a00746e88ad30b162dfc7b6914705560c94261850d219a14945828b5f0a5607040c780bb00061f1c3de412980a2014c242801d07ae0f940da858b16fe3db48a3866b09b604bc11d812904f2122c61685230ac60d3c1da878b0d8e30f213cc129036a0f5c39883e5159e2aac55985230ab231841a7871d03422b8c55b8537038226ea11dc01d00a601440da858b090a3db45bf9147025e136c335872f012208ec55585230a4a17b45598ae703822d3c4de423b8e5e122c6168b010a4614942f68c3516b630f40e0818f0e7225ba0dac70d159e121c5654091890a13f203fc07911da231a028c053090a007401a807f01222e2c0288c29012a018402f8b81036a2ee2028c01d01222dfc01a8b8b07be01fc02e858900be07a40308485012a0144608823b16f901461ef83e905ea121c5f08b39177a0b6c0d480508123121400e8091012908ee1ef83e905ea2ed45988bd905b609744e1422b803a15442c5409187be01fc02e805f00c2014c39a83e90e660f940488b3517722e041158c290c3e180c17a8bdd0c8a0b6c1c38745187108ae03f805f00a62e040308bb9003a06d61ef83e5036a06a45fc41b5871209841ac837d1205024603f8181064a017c0308091090e08ac1c4827904760f5c1f281b516f909e61eb83e5176a06d60d281b484770d641308cd484570f5c1f281a9034a2fd40dad033069d024603f805d00be0184242801d0122055e00e866c81230f7c1f482f50b1207a459c8be1177a2e1416d8051076a07641834051970a2ef41ef83e500a22ff203fc035090a00740484053890a014c0da807e80a7014c0568157182202b400e85470b15055e029848502ae08ac13a8263047640dc5da423b8c5608545d6422b88e6007439a859307d616242c0823b0c562dfc5bb9147042a) (ReplayFast.packedGroup 6 0x1ac1c0423d981200045d4826515ce09ac39a87330b12163c172806f00d630f45ca847718f2154c1ae853713ea298c11e878d0916180c30e8c5088ef1ccc3988b1685cb11dc63c82e501a3034461e42e588ee31e45e88c0900022ea41328ae704d61cd4398864109d61fb41b68f7f05b22e540328b4505ca2f8c63844eb97a2190423b8c79181200045d4826515ce09ac01087330e623dac2758c7722821f6435a836d1efe2e54032854d168a1c8c172864b18e113ae39787310cde412c063850d184a218c628447797a2011c604800117520994573826b00421cd43988fe30fce3da48a08c770af601940368b45187a11dc275855118e2308c149457b981200045d4826515ce09ac0108bd1008e3f8c3f687af172a063403b4477a0961e32132cc0900022ea41f4858907be0f942c78bf304ca11dc02e806100c6017c5a282f517a230f45ca837d05b60d642bd8c790aa614dc51b44779812162c2f8859300022ea45f9826507ae0f941bc834d08ee0a0c4f744778e660f7c39883e506fe0df4322847686f3000439983d70e5e0f941bc45f180022ea4399872f064a0cbc5bd8c768b27162c0008ba918122fcc13283d70e661cbc1f2859306f3186c1bc8b7a8b27031c63c8c0900020f5c1f2834d13de0a0c5e8835b14990f360008ba90e5e0c94197832d18ee0f345b5458b98a2164c8658c3d17e6162c604459398f200045d48c0917e609941ef83e50b262f44147837f15ed164e6288bf3181240dc61e858b80022ea4132858b1ed221bc6a086c9184a0c3c632458b80022ea47cd907d16d515ee00087330e62279c55a8a9c833300cc02f8199011d15461ef83e50e060dfc7d7412f80022ea40978c0904ca2fca097cbf3049e00045d4826704a22b9c0978bd0898b3094632800117520fa42c983d70b022c6416a84e1057613122a3c0f51e1a14e61e78eda85a70b4c167809f1df114ae3ae87188a47356c64a8183194d14464bc89ef073227f227bc01120390f2621a81610756440a086c5cd0e5213fc2cd85e510ba3bb442487550ea614e41e4810c89c717643af44df886e1d92257c5e104e1129e1d38f7888e7171c3cb44659a962fbc73b43a588063c82138c78108ad09b61368df31bfe09c465c426d84da339c1338e4e84db2d8c1328cd684a73f44129826504d209447134253874a094c13644619b260202227c78708a511361ef8452888b169427f8109108d0fce21a81e487d737846f5825b19650e9670d82571c990e461d78f2286f314441a5425d9c1e09746f44375982644e21a4c0b90fb208aa1a1c5330a4e455218ac00107d20f5c167430788621e047a341d58826075217fc43d231509f61f98ec884f30fe4780872c84e709bc3d542619f16179212fc42f230d08ee7328def0576347a0eec2b503ba0aca11bc44708923922103c611040d08ae15b80b484430adc6aa42178afa3b6a105c48509f107fe2168f1483bb1fec18a41b3805e082a0bfc6b72281055e21c81e48297100422941418a26119a09fc5f70e4104be030909082530c9437d4119880a213a056cc1b187502061fe86850b3e1d0202cc097089a101c3c34053941e197454340298b66319a000c22b000100763838a12800701947f4400180020204001801d1852014c569401d803a187c0568acf095e1ecc02c8c308007020401480010006007408c8c0d1852183c30f812912e2137c5ad8c3503ba2084333862f0c8619146188c390ce61b4c3ca4129800200741ef83e517f21b9c322864918722ee41bf825f15ed04660408119015a2f844158c45000600741f483df027e2ef417b82dd092627a208cc0ad17c2096c09f8bbc81af017c1c84081810200a400086c917b90206040802910561b245f440818d7600a202cc0350d3e000c00e83e907be35244b18bb9166a0bfc172892480a7007408c4029800201646068c2d003a04a456781ff05562c1c580802900a630a45ee80030e5e1cc404084c3029620943dd80d7166a309c27986cd0f0e30f2094c01d160e2c04014805318522f7400187350e621b0c618808116da130c5dc814b0e16330a029cbdd0c4a000c39a873300a62b3c0948bb90c92180a094c7350e62096c0268cc30f4e1ad481e8c2318610166001801d0e6a1ccc0568059182231045838625160a08543018be100522ef4317864d188a0b74094811915a504a612d804d226a330a02cc7350e62033c02c40b7a06e198202cc0b7025208543129037092e0162094c01d02522eb41318119158504a600e825d04ea2afc08cc497185502de11b8003016e046470f8625042a37f208cc60b000645ac5f440b7800600744378f41016e2f945838af90052052c2618080816f21b435a87350b260fac2c485810d8631543128215133e2f1413e8c6c804b1cd4321802481031cd43978bb680fb21bc6a0405995ae09d45f2400180b200040bf811900060074397873100fa12b40408129028202dc0978c08816f182431a872f0e6242e45098a1110de21b44398f411f621dac05b8c2482831cbc3988ae7025f284c3b58a10825301f4256817f025229f2086c4e3101d02de02787af0e4a02dc01181b2810305fc086407d8006252a02cc11902523134608817f00061ccc1ef873107ca02042fb87190e3614bc2a68b8506fa01645158ad280b301645fe8003004606341a1807d0f4e)) (q (ReplayFast.packedGroup 6 0x5022f8c38f174111ce3b884728493013412440d78066035a253c42b094d16563b98b6e892f125c868459380022ea2040c77701010abe15d82ae8b172b744b54589a18e1bda20fc3f5083d15ee42b8aa68aeb102c4d042bd87860af2138c5e1176508c63c0823104e10b0e3bf82c285bf0b7c6ac82db1c8515463978bbe89e310ec1f64269862e2fea128c25104d238ea262c5d90ec9122e18b833684cf1dfc29941d58b7e0752132c48b04ce09946d4426786c6099c70d448b9ca6099c6d844898ed61e5a16fc69f08ca0b7c16e8d46890337fc72782b51a410fae1f58ccf04aa386a1e3c19119190b0644f88a30fea1e9416083c7089511de1eb8eda88b304f440a43e98362174c25a915c879b1c4c16643818d0e2464341891e85f725dc17d40cb802600340654379885e44ea1b8c43920190d6e23a84f086a710e4164423184621d8a1a4c4050b6a0d841a48eda869b2ac4008888c869315a4121863a85cb17643c184310ec50b8e2ed8594859b17743af42c98bb6403423881e4858717642d9876304621d92117c02104aa0134562822e8567191436e860284d70124338426786ba0d6471142659b620d6c6d0424984b640f2121c09f007211c211eceef079e074a11cc5b30bb6104c76d8361233e40340f2809f08e108c632585751e8508b614f82491e590836034847c840b10a43b58e7283bf1c7c0e28718827f11fc2fe84c0825f230c49e41298b4a211a063c03708d502e644b8eed100102de26d8ff680df09fc030910a80a3000455d82b715ad009e02880c700022ea40138ae704ce2fca013c0b718a201bc09480c7025e093c0138001175216042c781a917e609445e886490172409c296856c8253031c12780b718a200045d4913f0c922f441288bf2818f031c05b8c51004e30f4037813f0c8a08c45e88641025244fc808878c827f02dc6288027187a01bc63c863d027e02e45e8866d0253009c61e805b018e02dc628806f00022ea4398828b15ce1e345f980210c3a42248ad8b6b16320ad409487d90d6a08b481e82d901ce31c2094c00117521ccc3978045040a04a463b413f98f2031c05b8c51004e30f403781df172a04fc140828b17a22b9c3c6909711222daa09fc13f1419077e09f80c7141a02dc6288027187a01bc0008ba907d20f5c1f2828b0f1a2fcc30e81a1211e22448ad8c7716d60d4c58c82cd06660ad450f414d8c8a1c6209fc027187a11d4063c0b718a201bc0638bd105022812063c027187a02dc62887350e66031c638864317e6180c321800117521cd430e8619184a0d2463240c78d3e08941f483df0e622fcc17b88f6817316242c78f830462154a05bc027187a031c57380b7090e309418782c8816f01bc05c823117a202dc0138c3d0912192c0a640c7804e13ac61e40b9804e30f405c8ae7091600045d480b70c1a4014245804f00022ea4010820c817331e405b806f0352031c05c827f012902e60138c3d17a2017c03781a9016e00045d4873507d20f5c5f982390d8631c40ef8c250b722c6416684c513360acc26187d9027e02e20efc05f035200045d4860d206631dc22c87e510de03c47b481df16d508e60138c3d090e309410ac0371119031e63c8027187a00045d483e907ae16241ef83e50b1e2e542a98537018e2f441c3886106c6121c612830f17e60b3c63282b71441031e0138c3d00de09fc0308a030126121c01b8c24816f00045d4826917e5009e0008ba9004e02dc6288257018d02de013812f16d6093c0008ba907ae16041f2858f0c8e409c63b8353066644fc612852d0a26295a013c7350e66009c05b8c510c8e187430140b7804e02dc63882150e6a1cbc35d90f118c9085626c86bb18c9077e0008ba900561ccc3978209008a0c941b88c76804f252c612802718a2123457390d1029b31c43618bf2804f00045d48c25005e191c8108b95004e2b9c89782c3168a31945f9822b01a31f843d782e2804f191c612806f00022ea41eb858107ca163c031828b2126409c5b5835318ee14b401340c7a06e2f42037cc0904ca2b9c03780c718a205340688001047a2ea20a6cc79018e3144037826515ce30240008ba9029a30f40ef82971e7d077e604800117522b9c1358bd105262bda0a6c60d04d60084245814d200a29941c79104818f01bc0ef80c718f1077e60485f100de099400087350e660f5c1f28379069a294c526835b06ba2f445ca86490902180c61e861d0f1901be1328ae700de314411c8243187a08540008ba918120084135835705ca077c63b8627159a3092172c239048630f432a826515ce30240c68481172901be11c8243187a195403783df07ca223c2408380848708e41328c0900022ea439a83e90e660f5c1f2824318a21924301861b0c3a18644678c770f1a31945f982cf065e0adc50c424380022ea41328ae7181208f60ca814c84730d5c604800117520994573826b00420f7c39883e517a20dfc1be90a1187a41643f38f69228231dc1e6854d041243743068c5080df30240008ba904ca2b9c135802107be1cc41f2823d06ae0b940378bd106fa05cc0368c3d20b21f9c7b4914118ee43741e68b6718a101be11e826515ce1cd4399823900de090c61e860308ee3144275c48b129511de604800117520994573826b07ae0f9430d861d119e31dc3c6832f13d50b961ef83e506fe) (ReplayFast.packedGroup 6 0x192c3014131801a04c2162c429108105260a482c48af30c1486444af895e43aa274c4e90af21382438c4bf003100ee20985bf210200ea39ec72909fe21c439e441d883a303a440c31707162fea43dc6a3061639da43bc449088e393a43ac0ab2249045e08b8125003121ce2df88dd2046419c876853290db1a646e946898ed6265a17ec68905fa40c22eac5d510d90bf617e889e90df1a8c1ba48418d4612d4420486d8d52036432c484181b22102433c3d3054a2352070c0e1198d218e18888b890c31a94350898290b325a44c7810b130919c633889908f2706dc20784f088bf16a422f4627836e13c418f8792828f0d1c0a3862690a71dc44df485188ea296a426c147028a272a423c3a915dd0a862f0843d136a43aa0e2c8690542071442b41d584b22ae40ea4793839a25dc100464f8c9e461215ec2bd0f25142628481368c4f1c1c778445d892a24e2077c0ef08b902860508626906b22cc53048338e0e0432416cf3d01010e4e1c98938854f19ac15384c09057101c3c0884e8fcb08cc14942a7854e0bda3bec77d0fc91c06288839b0e01194e35283050ca5205e0f988f88b3b108c60544cb8b3a210c40b84ca904b45543978405036e10ac349850917950e3e48f891312220e3c48d42618b8e09843a947779ed62142378c76b182d109e21386f08ca71ddc32946318ee618c240ec02d2105117e3bc845e8ce31104338469388561a4a330c4350cc114ae325852a8c271a2c51143f180ba2a82100c29f040105063098140855f1c9c15742c187e20b022f9c7790be50bee21c82fa8277104c09d4589836e162240ac76d1231117e3418bde88bb117c22e86b2820f041c527466784c220020eacb470ccd00ee111803f00760752405c28f052a00d404747959256036447e462d8ee2257a113c2270f290566201815884eb09d412d8e3a88cb136c31640f381e636ea16fc2df08c9201e30c8b868e2f177438b47fb852a2ae43de4385a06e0e141c147bd852a1ef414647f59c4a39c412b8dfa8fdf019c02e82948a1306ec7ae45018a0214223f6c77d12891a2e3be87ec8d0f1a2c34347ed8eee2a023f2c77115051f7e52f8a5d08b6296a3ddc7bb03d51f1e2cd89b88f7b187c33247bb8a9a4142346c1bb165d021e04388e1118a041449844f18e620a7c278467b881e3b6a30bc63f0c2e1a32313d16d0c4d19ae33d80a7098105ce0b9866b14c105460a8876482e719ac3dd416b82e605ac00c47bb931a0e6452647b394a22a043758a788f631aa449346db92661cb44aa465f92aa25743758932839b0a7c20781cc8aff02f436d4509881e15fc284865f1db6030409b47ad811e223402e81e28f5323e40f788e48edb1db40f7878b11c91db63b688f88f4f1ddc4ae479b91f21e660f988c8817302e439647959fca0fb23c6c1f511f1122e0fe88c8871f0e3c245476d8eda1e2e2f18bc68edb1db43bdc9450eeb07ec472476d89421d8e472848f83f223221e5c70307950c868a990ec829b0c840a640eb87da052407586270bf6123a0d6c1ad1e5203aa3aecd311a6a061464242a9802a003409b40f3830a360200bc01701e60aa23aac43904711d367ce8bba870f0c7c1c346db8182006207cc6db01f11d2e2e28638815310e414f840f023e085c3718977142a02a4777421782b6045410b47418bf6436a39ac3cf13891cce2b384f8823f103c08f4725a01221da391c6f91e751c8630083228e373c9c39646b38f362142300c5ff0c021acc40147198e663dea389ca690286274a34dc5b50d35177e2ef846e8d4f102c385463d8d4e1d4c31e84ec8e1b25dc5a5465387fa194a272cf3b0bde047405f816d0dc5077e43a81de889f10b422744af887a1cbc0dc8407095e1e0427280a520d607aa385c5b506c23b6c01c86fb886a198404f900c8de31aa4652465188560eb43cc45df8022142a1a2c7850689120e32884831f1205d60348174874f0e9c5ac42e98d4a1094174425f885e177c378825e83d3177c0b781e88df302fc06180188def3cec12190e08de3090c0f246ef8b8a1d2a373c9c51e75046e28481690236437a371c43912ee078236ec12720e91b668288f3122aa090c87546b98c52148235bc623122e1d1a358cab90cc909c6875853504e11abe3bf915288db11ec23e85f7001a11b234dc40f1dbe02f476d80c106a518be317846a8d2f16d42078edf04863b6a34ac6a1108110de34188d8858710dc161469388023f62346c363045d1a2e3bd877515351a1e540876d15051a065748cde8ce321642884529899e14a47bb466f8d1a180a335c66b071e0e4c528466b93120e2c4c846618bb605b40f2462389b2188a2ddc3f118a5151e0db85470b2d12462098490846310c420385bb0461197e20781d28cb716941c683bd862e3fe2088c1a106ee0ef202bc05720b500ae01581108cb3109c77b4655881a1bfa329c6850b3e21ea320c68510f518e62cf8d930e59071620481c4898b10ec262463784221ee2318c41d1ce60c4c40e45a7852a00d41474217842e0792247c6010d2d0d360cf834c86ab123c1aa411181da044228bc5a70216145a317c00d08f918a605184d31f1d099e8aa852704cd189e209874c8c4b186c30c87468c230ebc38e460788da11bc13fc4d7099e14642cb409384fe024a2fec011001a05ea2faca1314221dbc4fe4141805a))) (q (q (ReplayFast.packedGroup 6 0x1cbc8aa85bf17ce104c46a82a501d502c601a893280b301648bf40858716107202cc3f512aa239402c81fb05fe255c4a284af09fe170c04280351b26037a042c10b0252257202cc05912a90206350826080b3130c4728059006a07ec04284a112ae00d42e185e510be226406f84ff108a145c37686e90c72247c3e881c70162042c28a885d107a3bb41e187b5068e02048c880d5021a1a841ad84bb08c61c143bb40df926a0fec488408190ba3bb442f808104490216200892d128e171c31c405991ca0164203867911ca016425082e712ad01660fd8944806b00d42cd805922fe021406f87c9118a07cc47a40df80b245fc03c8085806a02143e48c56810b016401a8c57064a1a2c08d841080b300d42cc88dd18ad00d614d803522fe307c3e483250d16243c2c4825d0236271c2e085e1002a037c8c489570dc604f402c8085129224dc593893e810b264c4c58833131d01660fe88c50bba233201ac059064a194c14d80590bc603f421d8035081604843c888f92316077c87540358876178c186918b21d6316c4e0808511a21a4c08b879113b6034c4358fb5030e00d41284117861a43ac4e085e3010a234462d81250876178408986930bc210ec10f81d4810b270462d843b2316286c042879113b6034c36a8830810b316c04283b70426286c09290510bc210ec37986f50ffa200c76e82b30dc20a4a07ec5e301fa431c27d40fd85360c3421c918b063a3bf418c919107920eac58181610b0a037480d81bd022e090417580fd0356421417d803506a1100647481fb12910c7614d830d0872462c18e8956878724842308960853710341e1829b0802097c2ea440d85361d8a1e1c29b0f350e8e4ab85c308c10cd61fe864085372c4c14d431d9272257c81c842685cf24e4419895e8537016447c422592262e0c49040ef829e13fc39385c903621a0c2f284cb22ba217442f88a1097212dc3e98849106e1f0439d84210c2a14ec08784c907861b943ce870900aa03ba02cc1f5128a075c3cd902500b207d44a2405980b2075c2d3879a80b307d40f980590536089402c8c3705370c943958781076a3314345407f829e0cd202cc05903ea07cc03f82258242264203fcc3700b31e642f183b500b204840f789b921f6249c03f8121063a0e8c23988ab115a1e843fc829b084a07bc2e483050d4619640ec82e70c2a08943818707094e26aa1d1c1210af901fe19290fb00fd0c760f9897d03de04844d2405987460f6402c4081913202041fd893a810302044d6421f881a037441384390d26087c4b2831d006a1bd41a8434f833e4142159c40d0bc210e455c82b3069d08d611a829284ab013412a8855045115d6010820884bb16f434e857484a31fd4128825c85db1a0c7de425184a21fd20f0c439166e078213acecd1d6e14dc6e6418795e609d45fb8e7081e703cc0c340918bc602420efc4390372034c0f582ed0d5a077a1f0c5fd20a10c761f0831d0ffa0bda1a7c43903721c3c8cc834e8d270bc450b88a683d301b417e411b8872046c4e38977169607a2345c1c50f35177619a88be8bab1f24208c5e30ad501fe4ab841100fd15f60f789be8823130c8bf407f8822249c329807f03de15f43b4889d0862177486388528afb07bc81285d5136e04842be45d5a18e07bc3b688e911a60c1414d85d48afb254c46f881510ea15f22eec7711521169e1da85e315e908c6342837480ff194c2088927038a1db403f81f311722334182829b0ee2175203fc76d22fe178c2ee823103e601fc45c85a71195194e0e288f88b4f3cec055857d85360c1439280808af3171c33344838d0a0ff443744118fda07142f189570eda2774487830d0242431c34c8791070239d20e2c927038a24ca191c40305432704828815b087a178456e90eb0e6206e4150867d07da089c39042958dbe0c8a0c9c5f70499063614a85a7111903ce0798193031a357a0c3ccad19d2061c65142fd890643bc40141c58822071417e843d1e3d0bf617e8944838b15e420885e1087a06e42be876d038915f62be83070d0e07e4473865311a51a1e4658653117115f620085e1087a1cc40dc90eb04be414456e82a116e61a4c0bd45798822178421e8c1f15ba241c8bf441188220bf4589894489cf210c41d8ee70bc9109e38382608823123c17e84e7084e1da42088852884f0bf42738579081a109a2bcc2fd0d0e139e273894484bf097c8bf44e78802178c8bf895f09ce1f2412f856a89d31c1c49c44e78b8e2004457884318ae179212fc5bd21c2097c0e94427884e45fa20ac5c50bc9029620a80a488ab1a9476c42fd924e24cc17e848b02421dd2213c76908aa1df21fac5a10f8d0bf6220868b0eea0bf424590c7224a237408f80bd0afa285457f81e301aa2544213895e85fb1104345848b218e449405582fc86070c0c48d42fd92ba247417e8950838b071482843358e0e0d1c273861486531c64285432783fa22f2131c3f5084a098a052c1b90e6210f406981eb21d6029482842bf884a38fa158c31707ea206c15887ff06690ac639388191036203444c82b0855f402c274415d82ba2e7a131c29b0d0a1c9c1318327055e15e2131c7270fe20ca459f82be84af095c65e8e0d04c6379a443c3d101f903de673818f1afd029605280f684af221c12b826f1995221e71b825519f5220e0788fd49083) (ReplayFast.packedGroup 6 0x1de428683250e6e1bf4375878913ba39ea0b2c52f00b2037c08e81071a0a0d2405c8737064a1c740e38165028e048c37e87b314f6297c5128c73083d059602c811d1a0a0d2429780df020e071c38e80b90e6e0c9428686eb0dfa277473c415ba16607941e78894828f16d42ed90070e6a3b6a05cc52f00b2037c08e81070b6a0d2468285db0e6e0c9420782ef025a047c76d801302be04240338069025202e44aa413b8ede2a52042ca67010a2a5205cc73712be1dbc05c41298a5e1c7437e87b3038e39146ec8ec30ace069c42883591d21043620782a0820f41440ad843d21d61cc42da85db036e27144349169014e165c86186010a15037e493807901be1da48a9895c81bf037c08e80591a0a14bc083871d0482039c086893906160212086c96102761152083c6d912b9037e02c811d0692251202cc8f9023a158c06f811d0b6a016420d81b112aa249c3bc830b09fe09e4094826301fe19ec48e40df823a016406f88f311de0cf43eb88f511fa1734244876b0e35037e493811d00b225143eb833d0b9e037c770895f12aa24742d2821281bf0fe44af86f112a101664ae8059124d02863bf80de80b3016408e88f920460284083853320ce1d3c1929197200207ca083c7290b9e06c42098361015610641f7876906161e5c45488b10f4a3ecc086891d1dc20b144a840a1a2aa104c1b0872f08820c940db80a1027614cc83380df020d04ee3bf895e8143104c161895e80b301644a2811d12ba1e1419587e30141048600b8a92823b005c4ac410d8fe60af2077c5a307d1016603c80ef00b22a6c01a80fd8f0a454a02cc4051c220162077ca8100f2252400b86af14fd037e79890230a66419c31085bf036e17648cb916d0dfe04ec7ce862909c502c600b894280b31f5c02c40798e6613ea02cc017152d00d654c8017806a122c00b4035802e07ec01a88e4802f005c2478017043e016405880df128a0e941b2839121f601e206fc1ef0ca502c600b821f00b20c9406f8945074a0d941c88079843e016414f80790bc61e1c34881bd03c20354058821f127216744a840df802e02c410f80590eda255c2e185a101f90286493890b01be24e200bc8e5002e02840778737080a01e42f1844e81df45fc77081f9002d028600b80b1124e167c10f857881030e341344035843e178c5e38058802f02c4472895d128a02840d58957002e00d410f89390e0e051c2b98080806b03bc4644017835603bc2f1801722fe05942b54017843e03bc3c5803508263cc400b811d22fe1be48c480d5124e1aa440088af0b8e087c27340a181de1e6a00bc42b08264554798872f17962094050801681df087c02c8f3122aa0454077833d0242467c0db807922960434216829f035a1542086c21f00b21db44ab894d0b8e04320b2c40509c902c64af807983fa087c01a873102ca10f405881c5063601e4875897715b21dea0b2c07902c907f60588079043e07f43c58059064e02c403c892c83fb235c0fd892c83f3167c10f8915105a1052077c21f1dc20162058c0b101de01e436c81658f1a25120aec0f5026d045e1d8815d0afe05948b740ef80f203bc0fe894481df0944077878b00f2085a077c251043e02c420781d1022e2552058c77b00f303bc218873101621db403c85e103f20e9c87d831b163a0f844bb4079816203bc0fc85e321f62f1c03c41f983f224ca058c1f9043e02c20fcc0ef086209740dc85e120a22b740fc84030eda3c8c27881a106d107e612e825122fe07e412a88e484bb03bc415881704ba171410f8c2f12a2179442f8899174e257212ec2511dc21ea212ad0eb0b7a1bdc8284251843e016446440ef860e09442f080ef22fe10c40fc86e711c9094640b80ef919203bc0e2832506460942077c8c904a21ea44ae88f9043e1db419e8ee1134e255c2e1895112aa18e4499914b224a24e405580ee84a3087c02c88bb043e0164343421f843e18b2120c4e912bd089606c8928843f1fb418387a68437402c10d81ce829319ac2cb4107887e0522082c859020a041a0e3c1c71505042650a81e2820b041408489b0842f25b40fd899081bf1a8c18b80de84271dac24141f5804209520f9c77310f5077e2078626828f17340a341d58b4a0ef20e3c52f106906ae202825e81f703ec14a416189ae14a200bc1bb002d055624f86b68237174431e4091893e181a02cc15503de058402c833d11c901fe32e887880b324744aa8059006a01fc2e486391265016602c895c80ff01fc2cd80910abe0e8a03fc11b00b305840d585e300b23cc43c0882f20cd01660b081ab0122016447c807f0abe255a03fc95f00fe452c49c40918122252a0dec1ef11f106ae02c87a882c325140fa815580b223e2092c3b10fc9046e02c89d682170c5c1c5845880b301642f1856481bf0e340aa408587de021202cc05901be178c27d905102b610f42f08add05fe1b6439881b90b7a03ac2c386f90b2e3ce486189da81bf25544af80df021607142e3859b0c72199c522410b80b2042c248816312ae464406f895f0b8e166c086c5e510ba3bb41a386671471037e08580df021a045e3a5895c821b00d4488892f0dde24d206fc059021600d406f40b9924e02e44ae410b80b2257c07585c70b3603f6333892681d72fac075815b0e1a2852075c4390dc6079408a82170b0a221a06fc4390372)) (q (ReplayFast.packedGroup 6 0x36c207bc0f7032a064464e405389523ee200bc01700a504be00b8a8e824b005c46340f38ed2184c2628084811328443bc89fc800300045d780890c86201c8c7408980022ebc092840f08060804119820b01e6232409784fb02760a440448115234904ee1008baf00020494207820b01e613ec1078115025b4694464411581ba1982079ca3b234102c625188fc800705b4788400181620004219840f053e06dc38c8baf04021ff40ef8fe9042218dc30c83e2800302c40e68201013e00040b68002800302c43288001039a03ac1008baf046610cc079897720360e1a079c8c901972514054c1f111f10006219823301620734100809f02d6211c20780eb175e14045cd81710f120214065800117861ee2000c0b1039a080404f816b081e0a7c0db80d500023fa403487ef06d6154c2eb80a8819705c4058840f173610cc11981cd0402027c0b5884701d6232414f81b701aa2ebc08a8315059e0fb41448287063e03cc09b8555015102c61558201175e032c201840905960b1c119880505220a3468d80b10762048e464810583ee2392058c9b301623fb401c803d076220141eb83d50cd608cc094866502461e242b081050f661bf40428d9882470d5c2ec86ab0ffa1f3409185af16c1048e08287b30dfa048c6b58d91194235946cb860f0c7e08ba094c66309f1032e5d7820104660a7c04f80cb0eb23fb45d182d3041e3dd430c8290824b0a7c33a8f18824704d43d986fd1b09046634b9050822b18647ba410f873a0e5449b410d88762192084c481056e0ae468b41078b6a1efa05cc417071602e207dc0a3019903be26d8ed681d700ec4ab855d178d02a600b894312b6253c4ea87731815026601d89570103157408e407f802e29ba01dc03b22c2047202cc567023900ee499805900761da408c803b023a01fc0408769010a0264050c77312bd0266833867f1e6202ac811805901d629840e389cf150629e40a785cf0e5213fc04c8a750a7a212c41b810f22a629da04cd02314f2419c33f8f31015613cc0778a768103047401d876900fe01640408085810a1de43b58a82810b2a6c3b98a8080ff00ec3b4811d0b6a016429781b70e6202842ec843b10ca13142b185670d5a1aac04284f910d63b845f5822307ee199426984bf200e04540d281a7003208d404c877914ea289c03f89fc81332844544807f1461021602c811d01021bf42da852f036e1cc42ec833b098a159c38884f90ffa3b845f580850cda086c04c900706c204540d383d121862c0c438859681331374232408597d6176439885b5036e207c1d881070b2e134c25f836102120062040c4330b6a06dc20990230a66419c31086ff0e320a7c8a988668077047402c803b0692101419e8f2110221f5c07f809901f602040868085015227244e681d513a102a601d833d00b2101408e8f2101f60d243eb80990102204407f810d010a1bf42da84290246086c0548955040614bc38e86eb0482385a042c3f913ee0214505412380b23c8c1c48269127104365398a950cb6284a040c9d7142229c40408a9a81f7452c01d40a9945e1cb444b8eed1ce5026619e87850b0600a41b283208077047402c803b013202a407d80eb81d61cca054c099015200ec08e8a6115060d1c45488990e5a158c53c40a9813200ec08e80a912ba01643aa80fb91f224e4440895e8153026401d811d00b2071c5408a6115061d5481185cd068e273c53c88ab029e13fc3d0853c813304742b1811d0bb2028401d85b500b225744a280fb12aa1bac49c88f9082e02a404c40fb92aa106c2e781b10e4e1cc40db84ff0dd616943968897101e12cc2cb80fb0f26026649c891d071617ca01dc11d1a0a02642b1803b128a04344ec89d10e5a047e44b81179dda1652086c95512be106c2e7872d112e3bb481c875682130f44581403b928a026408e810900763cc44ae403b928a02644af895d0132047401d810d022d042602c852f1dbe04244af811787de242c1cb8630821b0164297881f0762043437c8083160628b40a68124821b016440f84130e5e10cc2da852f036e219c46a88730e32028c28585e90b2d04262198baf2036045a083c81f04660ec4514850a8133047468288f90212047404c89450bb2016421981070eca158c34f891d12aa0c442d28334820f047404c89450b9e042402c852f123a0c4408683d107a6158c20d86db12aa225c13c87d3072e041c485410d8d0a0c442e781b10bb21cc402c84330b6a14bc0db836103a23b6c0558955022a13fc37585a50f861d0c25982990652165a084c11d01422572083c43304660ec4514837d06fe04f48268f1703b5026608e85d90e62016421985b50a5e06dc207829f05de3b7c770812d1db61c6400a823f0a1602648ba8f2c810b1bac2d2808481bf005c50740b987f2112c13e85770561016608e916100b224ca042cad50e7d019e00b8a5880b3019c042811d00b2051c0918a4080cf019c06f86eb0a1a021408e80590692341439b83250a5e1bf408381470172069c4ee8a3d088e3942033c50d010a04742da8059069234142ed80df0e6e0c9420782ef023e043476d801302be04240338069025202e43b78a4681731cb444b8a47159228e2042c1ab02ca02e4297805901be04740838d050276051c0918303010904ee2b1813a8357059405c852f00b2037c08e81070692) (ReplayFast.packedGroup 6 0x2ab403f891e84773304669836d05b21af44bd8cd880e7005c11d8aad00e50c0e00b80b504762ab466b8ffd18f50bf633184fc855b198c140828b0bf2033c2f686190c3643cc61f900f12f60ab4166808519bd0ab630c861b21e6408485985f7187e403c4c3897b059a02146a58db303120ab2067c5ed05f2033c807810c85f701bc31b42ef928a0c2c49342ed898604a2148c3b905522042147c77f21e50a36271810d12f50a1e7048aad197909de162889b040909a667a8acd1d2d092e6838ebf155a3aa2117ceb51d3e2ab467e401d803a28320f4c22f031e060c655417583d205d417e42159cc239ac5568cde833717b43dd412f82f2215c21785db10d104967358e630d8e3992090c29f08663c1428441139332039c07282ad10c21a246ac40df866607d2063c4cf0a3d026e2a0886a80ff399c73287391cd501ce63d82bb19ad01be1e7907080d7218c460403b8076255a01ac0a30069019e1808963184e2aa2029c43d0bb6159c1a781130ff5007600e89f6806b134c260401f81e2093c57d806b06e626740cd824b00320a9417d401780a637c400b84ad1962127c6f684931bde013c00f8635050d007e00b84ad1962014c6f882771bd62bec127811d0ace17b44648dfb03121b046ce864f1be9005e00b8ded003e014c6f884d91be60c0c08e4017802e014c6f88acd042e32c46f7819f0352432c6ce8deb1bf20d74471838500fd007e00b8035003e32c40d480531be2019c6f682171bde432c6f58d9d1bf20d7403780730bda15746fd809709ea111c1c187de80e7014c6f8801f1962019c6f682171bde432c00b8035035237ac6ce8df906ba01bc0908269025d01be2b1855900fe13d41c14067802e007c65881a51ac206a46f59033018e37dc50e856300cd007e01a8d9d00a637c403984eb159a012c6f78ded221e245c6b08df7003e03b4304806f0c5e03bc311846b08d2152468a8df3001a17dc6fc90cf06aa18cc3698df51a7a19cc04d406f802e014c2b1855909ea2bec14880de806b005c0298df1033e32c4275835f1bdd005e0298df1002e32c42758def05de005c029803505222bec6588189116d00d60298df1002e32c4275828e802f014c6f8828d1bd6005c6ef806f05da37b200bc0531be20c1400b8d9d0a9637bc10b82151bd9005e0298df1002e37b41878df3006a0c0c2b84035802e37b418285550a4a35840c18124802f0c140298df1051a37ac10b8def2196125c6fc83630612155401a807f0e2e005c1d6878e806b37d46fc8dfb059a00d2184cdf500a637c42b885ed0d8237ea182c0531be207846f782171bda0c3c6f980531be215bc181c5ed0d8e37ea17fc05706c641e2177c35f1b390a361c4805305190bb610b828fa06e37ba146cdf1012a0a3c0309037011e37bc01b82171bd9014e17f82ed196217b46fd8053202237ac04b844705de2642029c2ed19620bfc2b180531bda06946b0819f1b3a03b40d48deb030212c41468def0cda093c1418ddf10b621fc3f38df90f8a191440e8efb1bed0bfe1768cb1096213f2177c2ed196240446f581911ac20bbc0c58d9c85df0bb465884b1033100d63a8803480cf0cc403342ed823a0a346f784ab155a37b48448d610bda37ec0c782b509b237cc35e91cb1be90a3624c828d201e37e2146c4990cda127465890211b3a191c24c824f051a0a040be8ddf1bda008c637428da06e0a32175c56302910ba601d855d12ad0b9e36a88408293414406981eb21d603e40a442d3858e242a167c9050612248a03dc48500f50b2e2428478858f19744a54217890e252a109c217042507be24981ee81b3174c06c410f849e043a15ac4a505690b162d482ec858706043804115822a0dc20efc30505d106760ce81de857f0d1408e40f98a9e03e2029c61d00a50a9e2e6873c814f029c1534131802a04c2112c22511f50af67a186550e8d0ae6279811c856b23242b18f868567242448688ff0da22412158c4d30b6d0a8e1cc893285431ec4352892a8537017c558901302ed0a6666c818f1aed0a56282852c850f008c305848d235502b6056894a84fb252c2438daa84f311d44a542418482255a064ceef03ca162c064824308ed032642b85fd019108ee11d82791a320adc6924279856a0ae470341fd83fa232203ac075129509a622d894a84c715042b641658a46062c0b24261873624b212fc4a311f10976035824b1ea61d8484a41db8b5a076a085c10b12ad09562da90071db616e402e81e684a3414403290ea847f029c29042359eb211fa117cd5d03123272111c521026904260848b3c843f087c4f28a08843f1a1434189e283e71cbc0f94217831e06246af42139946060c65640a181422512108c2111a021b0468342118d761b1c685420b8b72444a101cd89031e33d2100c5eb0a8507f61c9894483f71a3c33741f99ea606fc3b341f38e62021401341ef8bda403c27141e18936421a0efc5251105076e34184d5086d07563508a4683a317fc2ef41cd8ef2275a0e3d00f21b2138a06cc0d90faa0afa0a8c5d907b60a7c151815110c907163c18f90837b454c27c41b188160d8408390eb0486414204dc09b0d6506b62668c5d05c906ae268867682db1dac222416b8bee2cea0b2c5231ab60f1a0afce331b4e14dc723414f95a21b1c572414d9aea063c66b41478692047209dccdd0312)))) (q (q (q (ReplayFast.packedGroup 6 0x822024c2a9006b155408e401b849e198c30d861905160114038802d187e451429780490046006c7848dce803701c412786050cc6186c30c828b008a00b48a282ed187e14bc00180470092008c00d846710421ad43ad863f00e5006e3318619008a01c40168c3f228a17dc23f80050bf21434289801b171235740d382a9164615c419f8d43006a0d8200dc0710a26143412786630c36186430f828b008a00b48a28c3f0a5e011c2fb847f0092008c2fc80d10096358c807801b034e0aa400483a90e89012e011852f0c0a082437480730c7e0bfa024ccab1a06403c004863f0da60bfa016c003008e016c022912f0502198c1279021005a0124025802105fa06242fc85ed019e1afc4bd8dd680970114001805b225e0a0430f86630bf204742f680cf0d7e25ec70a402d808a198c8108003008e016c8978281051617e408e85ed005a033c85988f11959011e03880470046011489782810c32198c127804b1a8a40847848d3680e7403c004404b80e2011c0118045225e000c140861f049e01cc69d822b20421f8469987af0096459a039c0030d7e01143319145008e01c489780030c3e17e4807801b12f634fc69c8d57056e185a023c071008a44bc00182810516187c30c861b0cc617e42fb824f190632046448c8b04561f643f086b51ed611fc1768047028240f463f801b00e501c603880778bda0472010c0210432081a038c071008a000c30e86630bf201dc35f8eab003625ea03bc05b00e3011489780030502187430c86631d52353c08e84490d8a3a8c7b1897b228a0b8c0378dbf109e07644e740518cc6143a022c6630a1e006608e801900060a2c30e861900a2011474a86cb1d31014667786cb19d50116331861b0c32187430f8003003201448798605049e01dc7018ea9039600842f386c51d4601143ec86b500e1011660a8005008a08248148d83064a348c35c865e80ef0064001861f0c3a01dc3658e0480ef198c30c861d00060064028824f0042081c3ec86b506da092416c86cb12f63aaa028c2811c56143c3658e2c80330a043318019155a014403b850f1c6501de3318019155a0a0430c80511c62016e365800280a3198c00c8aad0006016c02882fd0bda1b2c35f8ec080a3016c00c8663155a000c30f8619049e40544bd82d90a1e13f408686cb009a008c2fb85fb00a21f643f086b50f5e08a403b835703121c7c2a68dc680b70bf430f86190cc600645568e07185a186c75d800500060a2c30e85f90c0a093c2f385eb0bda43cc12584490d8a3ae480a897b05b204340ee8d25006a165c2a0886b06ae0eb41d481f50f660ccc28e8d8680a3382c1158ebe80330a2c00c80030c3233c417e85ed0d9633da00cc6630032016c27e802d80060a2c1408619199217b43658ccc803320843ec802d00060a2c30f86190cc617e4302824f05da026c01780b504560824814846700a20c9463e850d034e0aa409a8bd3007200d42b685710b6a00642f3868c81370a2c65c84fd0bda1b2c65f405b849e187c145800300b600b435a836d207a0b644bd8cbb00e700bc001828b0c32198c302824f12f634040d3822b0fc23dac17684670a1a15c42f686cb1a1500b600182810516187c30c861b0cc6093c04d802d00e60a1c6798ccb1a06081c7ed87d90d6a0db481e82d912f6342204dcc991922323c64e805b005e081c3ec86b506da40f416c897b193d01ce039851300060a2c30f86190cc632d46788333056e470c0d940738a2600b400182810516187c302824f05da119c41088290d6a1e7c0228caf00b60db481e82d912f632ea038c36d05b225ea015c513030a00aa001c6630a1e17e4331861b0c32000c2fb847f003625ec0068015201e30fc810912f05160b34012811d130e0ab42aa90b307660a4409c81130eba1a0409d82990ea21e52012d0f309f9006e8978281019e13f2001c61f002e0a04145861d0c32186c33185f70bf6181412782fd0bd617b42f38625042a01cc080802505b2006c18a82fb0c6e0a7c7718365045a027c17983d5081e021427c88650b2e130c5d285410e3e0d5c1d88115000608ec111856d05ae14340cd4025849e198c145828105fa17b42f5862500e6187410a85e70c3225ec01283dd07be165c038808509c6137c04d40718bce17b401283dd07be0ee41d984cd02a6179c2f5859709f201c4111852101ea0aa43914071899a0a8414c40258eca02141dc83b308a6054c1ea83d7080a088c14c86bd0299006e331861d05160bf42f682150bd61894140801b01e607fc427401b85b20404127866305160a0417e85ed0bd6189403985e70c3e005c30e861b202a0094086843b0252130c00d80710762157443540718bce17ac2fb85fb0c0a01c48378fe905ae312c0db85970a821c7c2b683570a1a14740cd8cd11cba387406f8d6e833700bc18140718bce17ac0cd8f9306ee032200dc43b05b2187c00b82810516187430d86630bee17ec302824f21d601bc17a906f18be0f9c152807105ae165c2a0871f06ae0ec42b6850d0a3a141476d8019003608ec181c467104220a435a879f0452082471083331acd08ee6688dab03122212080c24f0cc60a2c14082fd0bda17ac31280730c3a186408040738c3e187430c861b0bf200d44038215002e01cc72d8e5d1a3a1ce415d891e80e70c0c3ec86b500e60c1411d8cd6860b) (ReplayFast.packedGroup 6 0x3fec1548bd711921cbc37e808c8147165c290815c813f0b0c338409b9d4a047203fc173010a0142000c11d081e16d476d8001023a01fc0608ede80ff3b84075807f0782047420785b503a602f40db829f08661c6407582f705ea11c4335838306fa0f9409085550a561482046c65f1a5901fe08e842d22762574499811d1dc225441b28769073e02ac5d3889f10720b12018c00f001a00c436e40019dc20002039c11921d501c633680031e5501567a181fb09f101364a883ff0ed61f0444f887d1072225c41e8eed0d061c9c2d581af096a081435085d103b63c9408d880109de131c40786cf09da02bc10b853100aa036c83b82ca80571dfc2d987310bb606e417540198ac633dc00c80711d3100660c08acd0046006475b8e850cda093c0018f2b0cca3b1c3248e33009a42ac05d4019834e362c0d08dc70ac62b3475b8b0f0cda382c1278019076e00ac33291971d8901c60778623228e382c6938ebf05760b4448e404980da19b4001843b1e5601243af406d8d62000c336405b81ba1b72017c05f005d014e6718ce5042e01ca028ce891d06085c742404b9cd6085c73040498c8625ca023c11d0fae257c22e811d22c223240248143008e254425a804b01b2249a025c11d073e02ac21682bf04ee2572024c14711f1011e08e87d7207101160f88944803f047404c80451dc201443e48907028e16f40238edb0bde0d8405f835306020b2421e83d90092012c2ed81b71f1a13cc26d85970bda454c02990b302de42fc7e6806d0bf617fc10a8967036a19a400f85f480a701142de8ee10096011c2f78361017e3b6c1648051120e13cc26d85ed22a6051c1a98301087a01a4042821480a3011477085bd008e3b6c2f78361017e01242ed81b71f1a151c2908136808f011477085db079e2b740f2805b0bb60f3c0f28045218a03c4023800f00a5011e2058147078206dc02285bd0bb63b841eb8413079e07942058add0dba01c40a3821b008e0142038c4d10e823f342cb4051828e011402583cf07a6079c20585db03ca13cc56e80e3046a01440fc866d00e20964288404780d6026c0848915062623fa022c099023a011c083812b0d4e102c1b085b5036e011403f8895019a15ec80680a307be150a024c5b507be0f5c1648eda808f011408e85b50436176c4648147009601fc02386d921d610f434c83c1058622540fc808d0392042404f83010091027e2da90eb112a0f4436c8251087a1cc403f85db119206dc06e80a70b2e049c0a480f90ed20dfc1c7408d8d320e0407b4047823a051c02280470602012c3aa808c8137110c1308904811b16d410d83c10d320e0413682b2808f011408e808d00a216d444a81c9009623240a383c1008d0236022811d00fe16d42ed81e7047a1c2c76d88d516ba2b040bd855517a501fe2da85db02b5016e2da85db01861be426986fb01e205a429c80c880a3014402d407399c239fc2758e8080b7051c798805a80e3392c66784eb1c99016e04283c111920b0c72a405386c20f5c1e785db0b6a08f480381b9059208fc44540519e62051c3c4404b8096017c06b8aa1200d012e2ed90b303ca01741e7808c80930fac10f8e4e808f011c0ca81911925011e667818f1ad9011608e840f0e16242c0a380991192043c0238edf017a03042da8edb059210f42ed8045077e333c03a855b0e3a090472940479216051c34d8313059d01161f880d703c500be04785550bf900b632180218cda000c332401b9d563b045568d0a802f32546be8aad1af5000e30f861d0c32198c2fb802105064274017811d09f201440388003174a0b842f3888d03ca006c80a8f2d01ca005c1508e76802f1afc7608e431c2a3aac1108d5880070084141811d00a201c401786630006187c30e86190c361814127801b202a047487984f90986025c0228e7b002e00b2022c6bf1d1e385422182b71229006e0108283023a0144038802f0bee198c84e80030c3e187430c861b0bb20114146801b21d6012c2ae8f9103fa39547418e851c5238041108d4c805f186430d811d005e17b40388ed4805f1864001811d005e17b40388e8c805f18640108283023a17b4038802f1c8239d416c82dd12f63b42017c6630c32187430f8021050617dc84e811d049e01c47208ea91d7e384c029836c804304743318049206e000c30f861d0c32186c12785ed004a025c04d802100b61b2c0238aad005e333a023c0971c9601fc023405ba06e085402d86bf013e01cc5568ec105e225ea04fcce9197e342c22182b7045625ec63187dc8043025c04f82151d06381467781950042013c74c409f8d9608dc8458e5c813717b404b8619206e187412588771289012600186630091016e02d8d0c80e7008c5568d511d0a382c8a087db04d501c60388779008a2512038c6190c3643cc4ae402f95c2011a00bc085002e01747308e55065e00bc10487e117ae3dac0a08d7880b73ab45568ec480a700bc0bf402d85f20b7c0ea8e76803713f427c85b121e6017400d8bd700a62ccc1a8802c8097000c331886b09be25ec1b3819f09ee2232024c5f70f79011e2238a80808b000c04b402d84160954052401b9fd23d6c2704003808e000c01682db003500b60228663228a17dc23f8c3f0c3200b4023807105020a2c30f861b0c0a093c6648da51c7a3794011802b1ad2069c024832501a2)) (q (ReplayFast.packedGroup 6 0x2412008c0cd01ae01d406c809501ee033c03b81c9000e032c09d87c90782027c04a82d300223392066c0f100ee0332078c00702b603c207bc007006a035c07b80bf02fd03de06b800705a609c406780d9012a032c09d87c90782027c672807700223a22066c097000e10c406681e5027202fc0a5811081e3036409640cf81ae19b2003c0d901ae001c48588c9019e257c3e4801f006a255c47c893303e205141cd8945025603fc293819700521f3c4ae8eed003e081447c40cf91ca07dc4a291a50336035c06c8007012a257c4ae866d05a61dac03b8cfe800f001c46440a7819e06dc83a867b0b2e00f407d407581b200d4464852501ae025406d803900ea09fc33681b903763e8c0bb82d31f4901d606b84f88023022403a88c8800f01d44854005800e04f400880f109f2001407a80a701ee136c86288c90102255c13c90d51a4903d601c80bd01b6443c020852509b6133c04881e70bf604cc07a80810a1503de05e80db000a06040c780a7221e149426d84cf0266079a053cd8d09d6361a008c011010201dc016866d00e2050400487e300750046008800700ee092c05e80a7005a15b401081ff079a043c4ae876b12bd029e01a802d004219b403886490012050412080a107420752008c61d000a036c05e80110302020406c81b3099e00840e881e6802300e43db908901d601dc09e8185002236540e08fc88023422406d861d000a0244008800d02a606cc7c381e901ee082401a817b1f0613dc1b78107014e19f20a9d089017a01dc06d861d000a133c13f8049004215b42ff81ad057a07a40a941858c3a1edc0028b0901b601dc05e9089012234bc6888011031e06cc267827f009200840f385ff057a142c0408152827b04f467c80771a0e1b3466b413d80ee341c66b86c5005a3402099c04101ea222c55e4007800a001c0fd8077027a2b5c683835f201e00240c5818903d204cc0c28d010ea2257a099c0bd219e436400a800d006a151409986291115062e0fd8007027a33e403b81130c9a08420c4c1fb000e04f467c807715ae0d7c05e80db00d232ac108853512ea322209ec35f159a37240119037201e38d4004813d18dd001e27c8189000d04f612d8e6c800f001c0fd8e9a800f001c09e846d0313001402b413d827a00142a58057221e07a209ec00500ae017646480d9010218ba02bc0bd01b6133c10481e70a7e11f423d801513bd001e03b8ea900ba0d7c6df9037201e38ac00482c70d820d8c02b8ea30fd614d486c87cb1a9e14bc0ec800680bb0d7c02e40f181e23a6c67584eb1d2903c61038acd042e33c202ecdbf031233aa017c05d005e01dc07882171d8e1b3473440f19d5e1b3472f405d80ba00dc01780bd00ee223409e852501e236240c18dc4827b060401b808f002a0c3c00480ef11162c843638d9b03063772078c03500c10176017805d010f09a410b84eb19d9017602e80350a4a080c030c27912ad017603b8623001201743638ec680bb188c004807709d61b1c687402f83023ad40178cfd155a3a7c05e8189031e372c6c7819d0a4a010407880ef111500be0c0809500ee3b3402e8dcb00be06642dc8d8f01d634ac0c881c11d0e39bc22488db07660eb4017808680bb01dc7668181027a060c0c58d8f1d0e2f5c019806100ba39bc71c8d5301e60b6c22481d911de23cc037884e827f134409f41fd9d5e3b1c5568d0e812700b4010820b0bfe07f410a406180c2024a105c6bf0d96006a104c0cf01b614640f342079d622ab467c4201889202b20ffc5f70bfe0f340fec2bd010907ee32380208393072475b8e99159a33da0fcc049010907be2c8858f03dd07360e689ce83eb00640e4c1c9042e13ac677407f877601fa0f7c51b217d079e2cb803987ae00e20e4ccff155a3a8201dc03b039209020edc0eb047e1b72034c1b901e60794034820d0872208c2a240cb819622120eacb9908563ba2058c6a10161074e7fe87d90d6a1a941b6408d819a02320e5c09904bd0726080825e823b1de44ae407380e60472015c02b0239006600c811c838f0a3c08e41c59e8a04720dad0f3023900be017811c825f04bc08e40fd81fa04720d9c2b5023906c614d811c835b080408e41a784aa04720cdc379023906160f7811c82ff071c08e416f838a04720a8c151023905a60d6811c82bb06c408e4115822a04720adc7d70239053634d811c82871c2c08e414189c6047209dc267023904e6172811c826f08e408e412b90220472094c569023900a6014811c824f350c08e4121a276047208dc63b0239046619d811c8227261c08e410f8b060472086c361023904261cf811c820f403408e41019a0a0472079d0b3023903ae803811c81c7410c08e40df83ce047206ec5d70239036e2f3811c81b3158c08e40d78ac20472068c55b0239033e2d7811c819b176408e40c98efe0472061c5db023903063c2811c817f1e0c08e40bd8bd6047205dc5b5023902be2d9811c814b16c408e408d887601b2026c8e512ba01344af4039823a00e4052808d023a1cbc2b384ad0ac21bf44648135015e063c32f8b64815f1cbc37e865f15bd00e601c80a5864a029408e85ed0b26009c25684930956127c5738c3d18a209cc61240a58e5e1cc4042811d0bda113201cc11d00721584046c02707be17b4397873108a6021201cc11d0b02074c76d803905d2) (ReplayFast.packedGroup 6 0x7c05d802103f6000c0b580930009004e0db84db021a03ac20580c702c1003606d85250a3206dc13f80a68003003400580110ada02f406d8077007200a400b802f007608cc06581b70f920d0c000806b008a0724018808f198e004c037801511a9011602281cc807700a4177800c805f005c014895700220034177804b01b610d40f28add00ee0b6408a823309f206341bb81190076093c03b800b0142072414285b9123a09e4188802e80770b64127814d018a083c0d1808511ca09e40fb802f9a4e3a640ee8e0a802f002c46480290016005c065802f20a21c7402c402f805201dc05e800b0ada0d340e480a104a207ac06981c302f62d0443582e70529005e014803900ee036c005856d036e1f241a183bb00fe00bc019905121d6005c2fe8064805f00a400581730776003403b80510892255c426817900a500a601c80db001615b401481b70256042429084d309f100a6014801100ee003404b83ad001600e406d80bd005e04a4217834d08a6162c0e4840300761b2c002402f802201dc04b83b3075a002c4648957017a15b40bc802f01c6015407d852d026241ec074827901c100be0088077012e0eb400588c9005e04e41204029802201dc04b83ad00162324014830700aa0166120802e80ab1b54071403b89a21a6200ac10d0136134c290400d815a002c008856d00ee00ec04b80f7001a16e483d880b20ea032c050905103d60dec1a6400d80ee03dc01d809712ae002c2b680ad001a017c00a805501960d0c4648145039900ee01d804b8016232201dc0ad0076012c02f80559b5a36ac10b8dae809700ec03b80ad009639c402a8dae809700ec03b80ad0096015413e8dac80ab002c047807700220d3427b83ad06ee07ac050403b801602b40c1803b20f635c46b982171add00ee0c1803900ee036c005856d002601845ed8d710a4206ac092402585720252008c00b002100663068574801701dc00c806700b2036404080250076002c05b403b81b602bc31184bd099e07bc0da400b8102036402c806700320094080803b06be002a01dc1b9015e03e438e886b168201e40e382e701a5002e005801d0102015402c81eb0076021a012c0db0016019c00c80af00b200740f9805501b202040aa80b7020203c41af82410e3a021a005c01900b200842ff80af0cda000c06c8077057a19fc0338fcd09f2002c03c401980ee016427c80670342015402c80d900e201d48a38297011201d40338f530032009408c825c8033016404089570106015400c408981b2016403a914700e2007404089570106019c0d0805505262c2c044801984f2006203ac0710106019c0d0805500b200740fa80b7010a040487580d3053a063412c808880e3007404080db0106019c02a805901b219b401080710006037c0fc85ff0c9201d401d81fc80eb036c05e88b500ea003404e408380ce01641af406780b2019c038802d0102007404180990076022c0dc80b118d5022e00e8083010200ec02c8067004217fc0fd866d000601c402a80d9017a01dc06d84f900ea02840fe40758bbe01d2041c06700b201dc06f402580b2036431180db00ee02f400e808509f212f401281c5099e16443a64067803a020406d805500b202dc080905101e6055c0f2803b0e3a08341e783db010e01dc05e805901b200748a3862301de0b547a189dd010a39f202ac19f00ee015405b80c302ad015605b801d00aa06a404080c3020241440f280f310260f3c1ed84ad0cda019c613871d04ca094c4fb4055817a02040f081a9034a03640408083011600744ab80b70372075c061810120a2079438e803b07b20f3c07280850e9203b407380550cae465c144834a80ab3d0c3a484f900aa1b5c03c40ed84f609341a5919681cb366c7498ddd1d8e03b40728275042e1e8c757815f03263eea072ce931b360a241418e7d069638647238443065a0d6452440df80e200b40a040b78396007600e8077012d007600e83af010202dc0b48610816f02f402c83b501b204e405b8029021e04848b691970c420f7430186d700f213e205bc07701b2016400e83b507720ebc0d481a10252037c33680e51216061c05b810281bf19b44048247048a17dc8cb800d005211bc07a401d885a048400e407981b613440f3401d80ee2ffc03b87e3085a22741b2807901be00740d48096803b036437e807700b202040888113201e05fc85e85f7043a197c1698257003a3b2a088c6fd014a04442c682af01ea136c31180050cbe0b4c7068d290576247207ac6fd0cbe03d2088c0db00ee00e40528111000a1344005859682231bf432f8039014a03d42678597029e311c2758c3281eb0b4c7598e9d155a33ea06fc42d00b20084336802d0c923c5479040b78f2a1dac112403d817606dc07a803d013619ec0e780b701bd03fe1af806880cb02ec032824303b6224a019c1a70066066466380f2802b030c663808f03c600540d840fb8a0e140c2b640f7809639c2074c0e90e2503c60dc8148810f021c11740e19b8632a45668dbc819f1fa407a40cd8506038417c409f81860fca029cdb71b6a085c6dc4017802e063c0c88052808300dc3d6403d807a01040754075899e079a00bc16506be005c0ca8c9b192e085c64c40118ada001e03a80d901ae025400380cf01ee01dc0e480cd002243ac82880d303d606fc83682590402))) (q (q (ReplayFast.packedGroup 5 0x5bc05f873108560ae4008847b00da2e6400083d5001d001e4af85d10d42006447c81710336051c4ab801f12ba23940038159123a0fec44b8eed14aa1d4c1e58926800f006447c819b12ba257c00f817112ae0074464800712aa111424a89328033257c3508019227222b43fc801b01fa1014770895d123a1a141fe81df06ea249c2d28b9b000e255200dc1d7003500660eb801912bd00260048945003a257c3988139004206e40948f890a9a04bc15c800f011a00a2010c15b003700740964009801225140cd801b003f1dac4ae401b9272036c211811b01aa10bc094801d0372029401c801b0b1612cc34a401b8072108c06a80a50d2a12cc2a140098032002400d801d1dc2097a00dcee1025900663a7876b001602844ae80fd0259002605b812d11f2002407e894480130ae448e81b70e9e009c4a28109000600644ae903912aa0ff4004401981b60ac2001c2410005005e06d81b7086a2b7404f810702ce1be40ed401581522322004c5a504610016005856c8007000c0748004800700740bc871d1b62005415c84ab1b961b3436486c3000600246ea80c1178500566d880770006005401686c51ba9005603b80030d9a372a009c0d10029003e26780bd01b6002c13f826303cd001600e88c88007006415c800f1b9a000c0fd8dc68007003c6e6801905722e4c5ca8013195a19b4556824f0006370406d87b702fa136401680911a2619240028dd70086369c0e98d9e8027002c0078dcd003200941458dbb057236cc06d8049005a025c6eb844303da055c066400f80320ae45c98b950016036c0078dc7042e13ac6e08cad206600dc26c8013012209fc02080251bb606d4065862b0cbe0ecc228400f8016006415c8b93172a005c24b8063213e421c6eb800f024e04fc35d8dd2803313e400d8dcd17262e5400580d701b602f425688c9195a084c0ca8dbb0032367c1a0803f17a6028c33b8f8f1ba61aec6eb40198032002c46484f9095a084c656849f1b82035c00d8dcd04de007c5e98021016a0aac3fb8d131e623ff4436402189f212b4656801b1b9a09bc2498dc7093e37047b4807c803f13e42568cad0036373413784931b8e127c6e083250f55006600588c909f212b465681951b76124c6e3804f093e3704011821301ae006c6e68135064a0d046cf826f00321f6c03d401b895613e200bccad1726124c5668dc1002e015c109805c802f002c24980cf159a370200ac0dd0176002c019814703e6005c03b81bd0f76005401e80851332072401686a10035005e2a58068802b051c0f98181006600d406e80bb037a1eec01e8085002a03fc0e4401589f23b840a381810066) (ReplayFast.packedGroup 4 0x2062005c0db001a001449c8441001202844af918b02160792002c00d000a040421a88c9026e0412004c00d000a002c36c8122800f001c0048441000e097a006c0a90095002604c8014800f036c28680050e5e02bc00081b9000e03240a44007800e23240048957020a0014220841312be02840a18b2b1271002600388c900260412003c00112a2168c0028441013200ac08088e51272257c81c80a1035e167425a80d5054e058c4ab4005809602a4003895503ee00143e488e4800b24cc000895112ba117c3bc8683073200240fb895f11ca228c3d28073000a43ac128891d08320c4416089270156016a004c00100122542003c1f711ca001c4af800112a22574004c11f08bd001e4ae8779000e0f1420d88f902ba24cc1518336800f00044a8877908be228c3d280a9000b01cc0ae891d054616ea000c00700120004007801300090006003804b03ee2394003844101ae07cc025803500020284004800b0f92005c151871d04820eec03b8e928003036c0048731087a004400c803501ae00340ba806d000100660038009002201cc48e83110db204740ae800b0cbe006400d88bf119602e445e401b801611041dd86fd0cbe247418882a31ca100660b8800585720012008c007001f0414025400980160054003c009128a001c06d81390e2a)) (q (ReplayFast.packedGroup 3 0x240688957000a001c3a7800303360002005c95700030004002801d1192001c3a7804d12ba2554023816d1265002600084f8800f257c002802101b6001c41f8837000a0944094811b037202fc22b81390c96056c18384310e6200044a8895d058a02ac059840306ca05448a7905d0cfa2dcc1f6837705aa0ce4113400781b6001405f84570002046c06a81290d3e04e44a884ef0b9615344ab4005928a001c4aa800501b22322002c00712aa001449987c902090016004895f0882028400389550002001449c800b119217c44ab855709f1002e002893907160fbc0068441001202844af800b0872249c1778fb3022e) (ReplayFast.packedGroup 0 0x480d7000a000421581210012035c068800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29252 : (runProg 6 (evenMask 217) (s29252,get4 s29252 0) p29252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z4898 u8 8) u60 60) u72 72) u120 120) u124 124)
  have good : Claims4 f s29252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5372,Z883,Z883⟩,⟨(R u93 Z1527 93),Z6516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7521,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3842,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1024,(R (R Z5750 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1815 u97 97),Z6734,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2742,Z7691,Z2742,Z2742⟩⟩,⟨⟨Z460,(R (R Z4785 u8 8) u72 72),Z460,Z460⟩,⟨Z1202,Z6068,Z1202,Z1202⟩,⟨(R u109 Z2110 109),Z6874,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨Z1409,Z6260,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z7247,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u81 81),Z5448,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1565 29),Z6564,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z7575 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5935,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1856 104),Z6761,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7758,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z497,(R (R Z4812 u8 8) u72 72),Z497,Z497⟩,⟨(R u93 Z1293 93),Z6114,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2175 108),Z6987,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u108 Z601 108),Z5078,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1437 u60 60),Z6368,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2333 45),(R Z7320 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5569 u60 60) u124 124),Z980,Z980⟩,⟨Z1606,Z6656,Z1606,Z1606⟩,⟨(R u49 Z2591 49),Z7626,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,(R (R Z4740 u8 8) u72 72),Z290,Z290⟩,⟨Z1119,(R Z5982 u88 88),Z1119,Z1119⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6806 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2845 56),Z7793,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z517,(R (R Z4853 u8 8) u72 72),Z517,Z517⟩,⟨Z1347,Z6162,Z1347,Z1347⟩,⟨(R u108 Z2218 108),(R Z7095 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3182⟩,⟨⟨(R u16 Z682 16),Z5193,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1465 u124 124),Z6432,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2382,Z7361,Z2382,Z2382⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,(R (R Z5660 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1733 u33 33),Z6684,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2664,(R Z7651 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1160,Z6022,Z1160,Z1160⟩,⟨Z1975,Z6829,Z1975,Z1975⟩,Z2942⟩,⟨⟨Z544,(R (R Z4903 u8 8) u72 72),Z544,Z544⟩,⟨Z1377,Z6214,Z1377,Z1377⟩,⟨(R u108 Z2279 108),(R Z7203 u88 88),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3259⟩,⟨⟨(R Z771 u80 80),Z5317,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6472 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z7490,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z907 u17 17),Z5388,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1531 93),Z6532,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,⟨Z1031,(R (R Z5786 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1822,Z6743,Z1822,Z1822⟩,⟨Z2754,Z7722,Z2754,Z2754⟩⟩,⟨⟨Z475,(R (R Z4790 u8 8) u72 72),Z475,Z475⟩,⟨(R u56 Z1208 56),Z6084,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2122 109),Z6878,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3019⟩,⟨⟨(R u16 Z570 16),(R (R Z4988 u60 60) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,Z6276,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7263,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z957 u17 17),Z5464,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1569 29),Z6580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z7587,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R Z1091 u81 81),Z5954,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1860,Z6770,Z1860,Z1860⟩,⟨(R u39 Z2807 39),Z7762,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z501,(R (R Z4824 u8 8) u72 72),Z501,Z501⟩,⟨Z1311,(R Z6124 u88 88),Z1311,Z1311⟩,⟨Z2180,Z7024,Z2180,Z2180⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u108 Z611 108),Z5132,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1441,Z6400,Z1441,Z1441⟩,⟨(R u45 Z2337 45),(R Z7332 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z985 u81 81),Z5587,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u16 Z1626 16),Z6664,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2605 113),(R Z7633 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1140,Z5990,Z1140,Z1140⟩,⟨(R Z1947 u40 40),Z6813,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2853 56),Z7835,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z524,(R (R Z4858 u8 8) u72 72),Z524,Z524⟩,⟨Z1353,Z6172,Z1353,Z1353⟩,⟨(R u108 Z2223 108),(R Z7112 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3207⟩,⟨⟨Z714,(R (R Z5244 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1475 29),Z6440,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z7383,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,(R (R Z5695 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z1759 u97 97),Z6692,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2677 u120 120),(R Z7658 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4767 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1172,Z6030,Z1172,Z1172⟩,⟨(R u39 Z1995 39),Z6838,(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z2956⟩,⟨⟨Z551,Z4910,Z551,Z551⟩,⟨Z1389,Z6228,Z1389,Z1389⟩,⟨(R (R u108 Z2289 108) u124 124),Z7222,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3264⟩,⟨⟨Z776,Z5330,Z776,Z776⟩,⟨(R u93 Z1497 93),(R Z6480 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2469 104),Z7500,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5415 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1535 93),Z6548,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),Z7559,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3861,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1038 u88 88),(R (R Z5815 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u108 Z1846 108),Z6751,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2780,Z7730,Z2780,Z2780⟩⟩,⟨⟨Z483,(R (R Z4800 u8 8) u72 72),Z483,Z483⟩,⟨(R u56 Z1216 56),Z6092,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2154,Z6912,Z2154,Z2154⟩,Z3038⟩,⟨⟨(R u16 Z577 16),(R (R Z5009 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1418,Z6288,Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z7284,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z962 u17 17),(R (R Z5506 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1583 93),Z6588,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),Z7600,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1102,Z5962,Z1102,Z1102⟩,⟨(R u108 Z1864 108),(R Z6794 u88 88),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2835 u120 120),Z7782,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z506,(R (R Z4831 u8 8) u72 72),Z506,Z506⟩,⟨Z1323,Z6132,Z1323,Z1323⟩,⟨Z2203,(R Z7041 u88 88),Z2203,Z2203⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5141,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1447,Z6408,Z1447,Z1447⟩,⟨(R u109 Z2357 109),(R Z7341 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z990,(R (R Z5605 u60 60) u124 124),Z990,Z990⟩,⟨(R Z1655 u80 80),Z6672,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R Z7640 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,(R (R Z4752 u8 8) u72 72),Z298,Z298⟩,⟨(R Z1144 u88 88),Z6006,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1953 104),(R Z6819 u88 88),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u56 (R Z2864 u40 40) 56),Z7845,(R u56 (R Z2864 u40 40) 56),(R u56 (R Z2864 u40 40) 56)⟩⟩,⟨⟨Z533,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z533,Z533⟩,⟨Z1357,(R Z6188 u88 88),Z1357,Z1357⟩,⟨Z2235,Z7144,Z2235,Z2235⟩,Z3216⟩,⟨⟨(R Z720 u80 80),(R (R Z5295 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z6448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7390,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3797,Z139,Z139⟩,⟨Z1006,(R (R Z5705 u60 60) u124 124),Z1006,Z1006⟩,⟨(R Z1763 u97 97),Z6700,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2681,(R Z7677 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4772 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z6040,Z1193,Z1193⟩,⟨(R (R u39 Z2002 39) u40 40),Z6851,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R Z2970 u60 60)⟩,⟨⟨Z557,Z4921,Z557,Z557⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7229 u88 88),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u16 Z783 16),Z5352,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1502 29),(R Z6488 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R Z7506 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3614,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z929,Z5433,Z929,Z929⟩,⟨(R u29 Z1555 29),Z6556,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),Z7566,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1042,(R (R Z5867 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u108 Z1852 108),Z6755,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2784 u120 120),Z7740,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4804 u8 8) u72 72),Z489,Z489⟩,⟨(R u93 Z1281 93),Z6100,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2164 108),Z6950,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3046 u124 124)⟩,⟨⟨Z593,(R (R Z5055 u60 60) u124 124),Z593,Z593⟩,⟨Z1425,(R Z6354 u88 88),Z1425,Z1425⟩,⟨Z2329,Z7291,Z2329,Z2329⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z5529 u60 60) u124 124),Z970,Z970⟩,⟨(R u93 Z1593 93),Z6596,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z7621,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4736 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1111,Z5974,Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z6801,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2839 u103 103),Z7787,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z510,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z510,Z510⟩,⟨Z1335,Z6148,Z1335,Z1335⟩,⟨(R Z2210 u44 44),Z7064,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3169⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5175 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,Z6416,Z1456,Z1456⟩,⟨(R u109 Z2362 109),Z7347,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z994,(R (R Z5644 u60 60) u124 124),Z994,Z994⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,⟨Z2628,(R Z7646 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4756 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1148,Z6014,Z1148,Z1148⟩,⟨(R u104 Z1962 104),(R Z6825 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2928 113),Z7851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z537,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z537,Z537⟩,⟨Z1368,Z6198,Z1368,Z1368⟩,⟨(R u108 Z2272 108),Z7169,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3237⟩,⟨⟨(R u16 Z729 16),(R (R Z5311 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1489 93),(R Z6456 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z7395,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3826,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1017,(R (R Z5735 u60 60) u124 124),Z1017,Z1017⟩,⟨(R Z1789 u33 33),Z6712,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2714 113),(R Z7685 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),(R Z6056 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),Z6869,(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,(R Z2993 u124 124)⟩,⟨⟨Z561,(R (R Z4949 u60 60) u124 124),Z561,Z561⟩,⟨Z1402,Z6252,Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R Z7237 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u16 Z790 16),Z5363,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1507 29),Z6500,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z7510 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z5376,Z894,Z894⟩,⟨(R u93 Z1528 93),Z6520,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7526,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z175,Z3843,Z175,Z175⟩,⟨Z1025,(R (R Z5751 u60 60) u124 124),Z1025,Z1025⟩,⟨(R (R Z1817 u97 97) u103 103),Z6735,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u56 Z2748 56),Z7696,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z465,(R (R Z4787 u8 8) u72 72),Z465,Z465⟩,⟨Z1203,Z6078,Z1203,Z1203⟩,⟨(R u109 Z2115 109),Z6875,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨(R u16 Z566 16),Z4978,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1410,Z6270,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z7252,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u81 81),Z5455,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1566 29),Z6566,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R Z7576 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5939,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1857 104),Z6763,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u56 Z2796 56),Z7759,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z498,(R (R Z4815 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1304 u81 81),Z6118,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2176 108),Z6996,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3051⟩,⟨⟨Z605,Z5093,Z605,Z605⟩,⟨(R Z1438 u60 60),Z6378,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2334 45),Z7323,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5574 u60 60) u124 124),Z982,Z982⟩,⟨(R u16 Z1623 16),Z6658,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2602 113),Z7629,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,(R (R Z4741 u8 8) u72 72),Z291,Z291⟩,⟨Z1127,(R Z5984 u88 88),Z1127,Z1127⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,⟨(R u56 Z2847 56),Z7794,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z518,(R (R Z4854 u8 8) u72 72),Z518,Z518⟩,⟨Z1348,Z6164,Z1348,Z1348⟩,⟨(R u108 Z2219 108),Z7101,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3183⟩,⟨⟨(R u16 Z685 16),Z5194,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1469 29),Z6434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z7364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5666,Z999,Z999⟩,⟨(R Z1735 u33 33),Z6686,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2670,(R Z7654 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4763 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1165,Z6024,Z1165,Z1165⟩,⟨(R u39 Z1989 39),Z6830,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2946⟩,⟨⟨Z545,Z4904,Z545,Z545⟩,⟨Z1380,Z6218,Z1380,Z1380⟩,⟨(R u108 Z2281 108),Z7210,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3260⟩,⟨⟨(R Z772 u80 80),Z5318,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R Z6474 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z7495,Z2435,Z2435⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3585,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z5400 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1532 93),Z6534,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z7538,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3855,Z187,Z187⟩,⟨Z1035,(R (R Z5787 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1828,Z6745,Z1828,Z1828⟩,⟨Z2759,Z7725,Z2759,Z2759⟩⟩,⟨⟨Z478,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z478,Z478⟩,⟨(R u56 Z1210 56),Z6086,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2133 u97 97),Z6880,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u16 Z571 16),Z4991,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1414,Z6278,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7264,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z958 u17 17),Z5476,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1580 93),Z6582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z7592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1095,Z5956,Z1095,Z1095⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6774,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2828,Z7765,Z2828,Z2828⟩⟩,⟨⟨Z502,(R (R Z4825 u8 8) u72 72),Z502,Z502⟩,⟨Z1315,Z6126,Z1315,Z1315⟩,⟨Z2182,Z7025,Z2182,Z2182⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z612 u80 80),(R (R Z5135 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,(R Z6402 u88 88),Z1442,Z1442⟩,⟨(R u45 Z2338 45),(R Z7333 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u81 81),Z5592,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1628,Z6666,Z1628,Z1628⟩,⟨(R u113 Z2612 113),(R Z7634 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4749 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1141,Z5992,Z1141,Z1141⟩,⟨(R Z1948 u40 40),Z6815,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2855 56),Z7840,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z525,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z525,Z525⟩,⟨Z1354,Z6178,Z1354,Z1354⟩,⟨(R u108 Z2224 108),(R Z7117 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3208⟩,⟨⟨Z715,Z5247,Z715,Z715⟩,⟨(R u29 Z1477 29),Z6442,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7386,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z5696,Z1003,Z1003⟩,⟨(R Z1760 u97 97),Z6694,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2678 u124 124),(R Z7659 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4768 u8 8) u72 72),Z406,Z406⟩,⟨Z1186,Z6034,Z1186,Z1186⟩,⟨(R u39 Z1996 39),Z6843,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2965⟩,⟨⟨Z554,Z4911,Z554,Z554⟩,⟨Z1390,Z6232,Z1390,Z1390⟩,⟨(R (R u108 Z2291 108) u124 124),Z7224,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u16 Z778 16),Z5342,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1498 93),(R Z6482 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z7501 u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,(R (R Z5416 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1536 93),Z6550,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),Z7560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨Z1039,(R (R Z5844 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6752 u88 88),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2781 u120 120),Z7732,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z485,(R (R Z4801 u8 8) u72 72),Z485,Z485⟩,⟨(R u56 Z1219 56),Z6094,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2156,Z6931,Z2156,Z2156⟩,Z3042⟩,⟨⟨Z579,Z5011,Z579,Z579⟩,⟨Z1419,Z6290,Z1419,Z1419⟩,⟨(R u109 Z2325 109),Z7285,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,Z5521,Z967,Z967⟩,⟨(R u93 Z1590 93),Z6590,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z7604,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,(R (R Z4733 u8 8) u72 72),Z267,Z267⟩,⟨Z1106,Z5964,Z1106,Z1106⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R (R Z2836 u103 103) u120 120),Z7784,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z507,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z507,Z507⟩,⟨Z1327,Z6134,Z1327,Z1327⟩,⟨Z2204,Z7055,Z2204,Z2204⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5145 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1450,Z6410,Z1450,Z1450⟩,⟨(R u109 Z2358 109),(R Z7342 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3363⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R (R Z5614 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1656 u80 80) u88 88),Z6674,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7641 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4753 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1145 u88 88),Z6008,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1954 104),(R Z6820 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2895 49),Z7846,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z534,(R (R Z4874 u8 8) u72 72),Z534,Z534⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,⟨Z2241,Z7161,Z2241,Z2241⟩,Z3232⟩,⟨⟨(R Z721 u80 80),(R (R Z5300 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6450 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7391,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1007,(R (R Z5706 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1765,Z6701,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7680 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4773 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1194,Z6046,Z1194,Z1194⟩,⟨(R u104 Z2067 104),Z6853,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2979⟩,⟨⟨Z558,Z4923,Z558,Z558⟩,⟨Z1394,(R Z6246 u88 88),Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R Z7232 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 Z784 16),Z5353,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1504 29),(R Z6492 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R Z7507 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R Z930 u81 81),Z5434,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1556 29),Z6558,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z7567 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1853 108),Z6758,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2785,Z7754,Z2785,Z2785⟩⟩,⟨⟨Z491,(R (R Z4806 u8 8) u72 72),Z491,Z491⟩,⟨(R u93 Z1286 93),Z6102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2165 108),(R Z6971 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3047 u124 124)⟩,⟨⟨Z594,Z5073,Z594,Z594⟩,⟨Z1427,Z6358,Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z7292,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z5532,Z971,Z971⟩,⟨(R u93 Z1594 93),Z6598,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),Z7622,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4737 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1114,Z5976,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6802,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2841 56),Z7788,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z511,(R (R Z4847 u8 8) u72 72),Z511,Z511⟩,⟨Z1342,Z6150,Z1342,Z1342⟩,⟨(R Z2211 u44 44),Z7082,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3179⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5180 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),Z6426,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z7352,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z995,Z5653,Z995,Z995⟩,⟨Z1723,Z6681,Z1723,Z1723⟩,⟨Z2644,(R Z7647 u88 88),Z2644,Z2644⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4757 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1154,Z6016,Z1154,Z1154⟩,⟨(R u104 Z1963 104),(R Z6826 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z539,(R (R Z4897 u8 8) u72 72),Z539,Z539⟩,⟨Z1369,Z6200,Z1369,Z1369⟩,⟨(R u108 Z2273 108),Z7177,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3242⟩,⟨⟨Z750,Z5313,Z750,Z750⟩,⟨(R u93 Z1490 93),(R Z6458 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z7396,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3827,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1018,Z5737,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6719 u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),(R Z7686 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4782 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1198 u88 88),Z6062,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),Z6871,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,(R Z2994 u124 124)⟩,⟨⟨Z562,Z4957,Z562,Z562⟩,⟨Z1406,Z6254,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z7238,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3280⟩,⟨⟨(R u16 Z793 16),Z5368,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z6510,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z7511 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z904 u17 17),(R (R Z5379 u60 60) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1529 93),Z6524,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z7530,Z2522,Z2522⟩⟩,⟨⟨Z181,Z3848,Z181,Z181⟩,⟨Z1029,(R (R Z5776 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1818,(R Z6736 u88 88),Z1818,Z1818⟩,⟨(R u56 Z2749 56),Z7704,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z471,(R (R Z4788 u8 8) u72 72),Z471,Z471⟩,⟨(R u56 Z1205 56),Z6080,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2116 109),Z6876,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3016⟩,⟨⟨Z567,Z4980,Z567,Z567⟩,⟨Z1411,Z6272,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7254,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z5457,Z936,Z936⟩,⟨(R u29 Z1567 29),Z6568,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R Z7577 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5942,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z6766,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7760,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z499,(R (R Z4816 u8 8) u72 72),Z499,Z499⟩,⟨Z1307,Z6120,Z1307,Z1307⟩,⟨(R u108 Z2177 108),Z7004,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3105⟩,⟨⟨(R u108 Z606 108),(R (R Z5099 u60 60) u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1439 u60 60),Z6382,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2335 45),Z7327,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R Z983 u81 81),(R (R Z5584 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1624,Z6660,Z1624,Z1624⟩,⟨(R u113 Z2603 113),Z7630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,(R (R Z4744 u8 8) u72 72),Z292,Z292⟩,⟨Z1131,Z5986,Z1131,Z1131⟩,⟨Z1943,Z6809,Z1943,Z1943⟩,⟨(R u56 Z2849 56),Z7795,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z519,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z519,Z519⟩,⟨Z1349,Z6168,Z1349,Z1349⟩,⟨(R u108 Z2220 108),Z7102,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3195⟩,⟨⟨(R u16 Z686 16),Z5213,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1473 29),Z6436,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7368,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1000,(R (R Z5669 u60 60) u124 124),Z1000,Z1000⟩,⟨(R Z1736 u33 33),Z6688,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7655 u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,Z6026,Z1167,Z1167⟩,⟨(R u39 Z1990 39),Z6833,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2952⟩,⟨⟨Z546,Z4905,Z546,Z546⟩,⟨Z1382,Z6224,Z1382,Z1382⟩,⟨(R u108 Z2283 108),Z7212,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3261⟩,⟨⟨(R Z773 u80 80),Z5325,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),(R Z6476 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u40 40) u44 44),Z7496,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R (R Z5405 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1533 93),Z6536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z7554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3856,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1036 u88 88),Z5800,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z6748,Z1834,Z1834⟩,⟨Z2768,Z7726,Z2768,Z2768⟩⟩,⟨⟨Z480,(R (R Z4798 u8 8) u72 72),Z480,Z480⟩,⟨Z1212,Z6088,Z1212,Z1212⟩,⟨Z2136,Z6882,Z2136,Z2136⟩,(R Z3023 u60 60)⟩,⟨⟨Z573,(R (R Z4999 u60 60) u124 124),Z573,Z573⟩,⟨Z1415,Z6280,Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z7278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u17 17),(R (R Z5478 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1581 93),Z6584,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,Z7596,Z2574,Z2574⟩⟩,⟨⟨Z255,Z3884,Z255,Z255⟩,⟨Z1096,Z5958,Z1096,Z1096⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6778,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2831,Z7767,Z2831,Z2831⟩⟩,⟨⟨Z503,(R (R Z4827 u8 8) u72 72),Z503,Z503⟩,⟨Z1321,Z6128,Z1321,Z1321⟩,⟨Z2187,Z7029,Z2187,Z2187⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z618,Z5136,Z618,Z618⟩,⟨Z1444,(R Z6404 u88 88),Z1444,Z1444⟩,⟨(R u45 Z2339 45),(R Z7334 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),(R (R Z5595 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6668,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z7637 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4750 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1142 u88 88),Z5994,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1950 u40 40),Z6817,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2858 56),Z7842,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z528,(R (R Z4869 u8 8) u72 72),Z528,Z528⟩,⟨Z1355,Z6184,Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z7127,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3209⟩,⟨⟨(R Z718 u80 80),(R (R Z5255 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),Z6444,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z7387,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5697,Z1004,Z1004⟩,⟨(R Z1761 u97 97),Z6696,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7673 u88 88),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4769 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1190,Z6036,Z1190,Z1190⟩,⟨(R (R u39 Z1998 39) u40 40),Z6846,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2966⟩,⟨⟨Z555,(R (R Z4918 u60 60) u124 124),Z555,Z555⟩,⟨Z1391,Z6238,Z1391,Z1391⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z7227 u88 88),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3267⟩,⟨⟨(R u16 Z780 16),Z5345,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1499 93),(R Z6484 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z7502 u88 88),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z5418,Z924,Z924⟩,⟨Z1552,Z6552,Z1552,Z1552⟩,⟨(R u49 Z2531 49),Z7563,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3868,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1040 u88 88),(R (R Z5851 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1850 104),Z6753,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2782 u120 120),Z7736,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z486,(R (R Z4802 u8 8) u72 72),Z486,Z486⟩,⟨(R Z1222 u8 8),Z6096,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2158 u44 44),(R Z6947 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3043⟩,⟨⟨(R u16 Z582 16),(R (R Z5018 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,Z6292,Z1421,Z1421⟩,⟨(R u109 Z2326 109),Z7286,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z968,Z5522,Z968,Z968⟩,⟨(R u93 Z1591 93),Z6592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z7618,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4734 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1107,Z5966,Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6797,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7785,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z508,(R (R Z4836 u8 8) u72 72),Z508,Z508⟩,⟨Z1329,Z6136,Z1329,Z1329⟩,⟨Z2207,(R Z7056 u88 88),Z2207,Z2207⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5158,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1451,Z6412,Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z7343,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3366⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z5618,Z992,Z992⟩,⟨(R (R Z1657 u80 80) u88 88),Z6676,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z7642 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R (R Z4754 u8 8) u72 72),Z300,Z300⟩,⟨Z1146,Z6010,Z1146,Z1146⟩,⟨Z1957,(R Z6823 u88 88),Z1957,Z1957⟩,⟨(R u113 Z2921 113),Z7847,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z535,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z535,Z535⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,⟨(R u108 Z2269 108),Z7165,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3234⟩,⟨⟨Z722,Z5306,Z722,Z722⟩,⟨(R u93 Z1487 93),(R Z6452 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z7393,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3464⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1008,(R (R Z5714 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u39 Z1770 39),Z6704,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2708 113),(R Z7681 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4777 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),Z6050,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z6854,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,Z2990⟩,⟨⟨Z559,(R (R Z4934 u60 60) u124 124),Z559,Z559⟩,⟨Z1395,(R Z6248 u88 88),Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z7233 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3274⟩,⟨⟨(R u16 Z787 16),Z5357,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1505 29),Z6496,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7508 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u81 81),Z5436,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1557 29),Z6560,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),(R Z7568 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z218,Z3876,Z218,Z218⟩,⟨(R u29 Z1056 29),Z5879,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,Z6759,Z1854,Z1854⟩,⟨(R Z2786 u120 120),Z7756,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z492,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z492,Z492⟩,⟨(R u93 Z1287 93),Z6106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2166 108),(R Z6972 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u108 Z595 108),Z5074,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1430,Z6362,Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z7308 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z5539 u60 60) u124 124),Z972,Z972⟩,⟨(R u93 Z1595 93),Z6600,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),Z7624,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,(R (R Z4738 u8 8) u72 72),Z281,Z281⟩,⟨Z1116,Z5978,Z1116,Z1116⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6803,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2842 56),Z7789,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z512,(R (R Z4849 u8 8) u72 72),Z512,Z512⟩,⟨Z1343,Z6154,Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R Z7083 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3180⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5190 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),Z6428,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2364 109),Z7353,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z996,Z5654,Z996,Z996⟩,⟨Z1729,Z6682,Z1729,Z1729⟩,⟨(R u56 Z2647 56),(R Z7649 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z340,(R (R Z4758 u8 8) u72 72),Z340,Z340⟩,⟨Z1155,Z6018,Z1155,Z1155⟩,⟨(R u104 Z1966 104),(R Z6827 u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z541,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z541,Z541⟩,⟨Z1370,Z6210,Z1370,Z1370⟩,⟨(R u108 Z2275 108),Z7183,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3254⟩,⟨⟨Z767,Z5314,Z767,Z767⟩,⟨(R u93 Z1491 93),(R Z6460 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z7397,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3491⟩⟩,⟨⟨⟨Z165,Z3829,Z165,Z165⟩,⟨Z1019,(R (R Z5740 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1813 u97 97) u103 103),Z6726,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),(R Z7687 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,(R (R Z4783 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1199 u88 88),Z6064,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),Z6872,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,(R Z2995 u124 124)⟩,⟨⟨Z563,(R (R Z4963 u60 60) u124 124),Z563,Z563⟩,⟨Z1407,Z6256,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z7239,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z5370 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1509 29),Z6512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z7516,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z906 u17 17),Z5381,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1530 93),Z6528,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3849,Z182,Z182⟩,⟨Z1030,(R (R Z5780 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1821,Z6742,Z1821,Z1821⟩,⟨(R u56 Z2750 56),Z7721,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z472,(R (R Z4789 u8 8) u72 72),Z472,Z472⟩,⟨Z1206,Z6082,Z1206,Z1206⟩,⟨(R u109 Z2121 109),Z6877,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018⟩,⟨⟨Z568,Z4984,Z568,Z568⟩,⟨Z1412,Z6274,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7260,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5461 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1568 29),Z6578,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z7582,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5947,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1859 108),Z6768,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u39 Z2804 39),Z7761,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z500,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z500,Z500⟩,⟨Z1309,(R Z6122 u88 88),Z1309,Z1309⟩,⟨(R u108 Z2178 108),Z7008,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u108 Z607 108),Z5120,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1440,Z6386,Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z7331,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R Z984 u81 81),(R (R Z5585 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u16 Z1625 16),Z6662,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2604 113),Z7632,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,(R (R Z4746 u8 8) u72 72),Z293,Z293⟩,⟨Z1138,Z5988,Z1138,Z1138⟩,⟨(R Z1945 u40 40),Z6812,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2851 56),Z7796,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z522,(R (R Z4857 u8 8) u72 72),Z522,Z522⟩,⟨Z1351,Z6170,Z1351,Z1351⟩,⟨(R u108 Z2222 108),Z7106,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3205⟩,⟨⟨Z696,Z5240,Z696,Z696⟩,⟨(R u29 Z1474 29),Z6438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z7369,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z5690 u60 60) u124 124),Z1001,Z1001⟩,⟨(R Z1737 u33 33),Z6690,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7657 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4766 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1170,Z6028,Z1170,Z1170⟩,⟨(R u39 Z1994 39),Z6834,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2953⟩,⟨⟨Z550,Z4906,Z550,Z550⟩,⟨Z1383,Z6226,Z1383,Z1383⟩,⟨(R u108 Z2286 108),(R Z7215 u88 88),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3263⟩,⟨⟨(R Z774 u80 80),Z5328,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),(R Z6478 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7498,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R Z5409 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1534 93),Z6546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z7556,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3857,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1037 u88 88),(R (R Z5808 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1845 104),Z6750,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2777,Z7729,Z2777,Z2777⟩⟩,⟨⟨Z482,(R (R Z4799 u8 8) u72 72),Z482,Z482⟩,⟨(R u56 Z1214 56),Z6090,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2145,Z6883,Z2145,Z2145⟩,(R Z3024 u60 60)⟩,⟨⟨(R u16 Z576 16),Z5005,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,Z6284,Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z7281,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u17 17),(R (R Z5491 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1582 93),Z6586,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z7599,Z2575,Z2575⟩⟩,⟨⟨Z256,Z3885,Z256,Z256⟩,⟨Z1101,Z5960,Z1101,Z1101⟩,⟨(R u104 Z1863 104),Z6793,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7768,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R (R Z4829 u8 8) u72 72),Z504,Z504⟩,⟨Z1322,Z6130,Z1322,Z1322⟩,⟨Z2189,Z7030,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5138,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z6406,Z1445,Z1445⟩,⟨(R u109 Z2356 109),(R Z7337 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z5601,Z989,Z989⟩,⟨(R Z1654 u88 88),Z6670,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),(R Z7638 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4751 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1143 u88 88),Z5996,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1951 104),(R Z6818 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 (R Z2861 u40 40) 56),Z7844,(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩,⟨⟨Z531,(R (R Z4871 u8 8) u72 72),Z531,Z531⟩,⟨Z1356,(R Z6186 u88 88),Z1356,Z1356⟩,⟨Z2231,Z7132,Z2231,Z2231⟩,Z3211⟩,⟨⟨(R Z719 u80 80),(R (R Z5265 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z6446,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7389,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z5699 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1762 u97 97),Z6698,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7676 u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z429,(R (R Z4770 u8 8) u72 72),Z429,Z429⟩,⟨Z1192,Z6038,Z1192,Z1192⟩,⟨(R (R u39 Z2001 39) u40 40),Z6847,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z2967 u60 60)⟩,⟨⟨Z556,Z4919,Z556,Z556⟩,⟨Z1392,Z6242,Z1392,Z1392⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z7228 u88 88),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3268⟩,⟨⟨(R u16 Z781 16),(R (R Z5349 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1501 29),(R Z6486 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z7503 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z925,Z5422,Z925,Z925⟩,⟨(R u29 Z1554 29),Z6554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z7564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3873,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1041 u88 88),(R (R Z5866 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1851 104),Z6754,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2783 u120 120),Z7739,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4803 u8 8) u72 72),Z488,Z488⟩,⟨(R u29 Z1255 29),Z6098,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),Z6948,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3044⟩,⟨⟨(R Z589 u44 44),(R (R Z5054 u60 60) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1424,Z6350,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z7290,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5526,Z969,Z969⟩,⟨(R u93 Z1592 93),Z6594,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z7620,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4735 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1108,Z5968,Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6800,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7786,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4838 u8 8) u72 72),Z509,Z509⟩,⟨Z1330,Z6146,Z1330,Z1330⟩,⟨Z2209,Z7063,Z2209,Z2209⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5162 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1453,Z6414,Z1453,Z1453⟩,⟨(R u109 Z2360 109),Z7344,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z5635 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1658 u80 80) u88 88),Z6678,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2626,(R Z7643 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z314,(R (R Z4755 u8 8) u72 72),Z314,Z314⟩,⟨(R Z1147 u88 88),Z6012,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1961 104),(R Z6824 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2927 113),Z7848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z536,Z536⟩,⟨Z1360,Z6196,Z1360,Z1360⟩,⟨(R u108 Z2270 108),Z7168,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3235⟩,⟨⟨Z724,(R (R Z5310 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1488 93),(R Z6454 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z7394,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3471⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3823,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1009,(R (R Z5722 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u39 Z1783 39),Z6708,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2713 113),(R Z7684 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4779 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),(R Z6054 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6855,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,Z2991⟩,⟨⟨Z560,Z4938,Z560,Z560⟩,⟨Z1396,Z6250,Z1396,Z1396⟩,⟨(R u45 Z2301 45),(R Z7234 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u16 Z789 16),(R (R Z5360 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1506 29),Z6498,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z7509 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u81 81),Z5437,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1564 29),Z6562,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z7572 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5886,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6760,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2787,Z7757,Z2787,Z2787⟩⟩,⟨⟨Z496,(R (R Z4811 u8 8) u72 72),Z496,Z496⟩,⟨(R u93 Z1292 93),Z6108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z6973 u88 88),Z2171,Z2171⟩,(R Z3049 u124 124)⟩,⟨⟨(R u108 Z600 108),Z5077,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1434,Z6366,Z1434,Z1434⟩,⟨(R u45 Z2332 45),Z7319,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z5550,Z979,Z979⟩,⟨Z1604,Z6654,Z1604,Z1604⟩,⟨(R u49 Z2590 49),Z7625,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,(R (R Z4739 u8 8) u72 72),Z282,Z282⟩,⟨Z1117,Z5980,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z6805,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2844 56),Z7790,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z513,(R (R Z4852 u8 8) u72 72),Z513,Z513⟩,⟨Z1345,Z6156,Z1345,Z1345⟩,⟨(R u108 Z2217 108),Z7091,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3181⟩,⟨⟨Z671,(R (R Z5191 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1464 u124 124),Z6430,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2365 109),Z7357,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,Z5656,Z997,Z997⟩,⟨Z1730,Z6683,Z1730,Z1730⟩,⟨(R Z2652 u60 60),(R Z7650 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z343,(R (R Z4759 u8 8) u72 72),Z343,Z343⟩,⟨Z1158,Z6020,Z1158,Z1158⟩,⟨Z1969,(R Z6828 u88 88),Z1969,Z1969⟩,(R u113 Z2939 113)⟩,⟨⟨Z543,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z543,Z543⟩,⟨Z1374,Z6212,Z1374,Z1374⟩,⟨(R u108 Z2277 108),Z7187,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3258⟩,⟨⟨Z768,Z5316,Z768,Z768⟩,⟨(R u93 Z1492 93),(R Z6470 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z7489 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3493⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3830,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1023,(R (R Z5744 u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1814 u97 97) u103 103),Z6731,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2734,Z7688,Z2734,Z2734⟩⟩,⟨⟨Z459,(R (R Z4784 u8 8) u72 72),Z459,Z459⟩,⟨Z1200,Z6066,Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6873,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2996 u124 124)⟩,⟨⟨Z564,Z4967,Z564,Z564⟩,⟨Z1408,Z6258,Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7243,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3293⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5371,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1510 29),Z6514,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z7517,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29252 ok29252)
