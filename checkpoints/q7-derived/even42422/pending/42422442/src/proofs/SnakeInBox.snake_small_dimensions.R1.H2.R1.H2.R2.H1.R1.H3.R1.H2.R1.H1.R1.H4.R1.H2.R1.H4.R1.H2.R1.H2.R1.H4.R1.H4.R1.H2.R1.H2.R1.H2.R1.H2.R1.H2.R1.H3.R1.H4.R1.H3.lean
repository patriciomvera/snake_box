import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s22892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856087936163868) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 112155286831134) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 1153051256509267982) (lf 5839151123) (lf 5839151123)) (lf 16980549813)) (node (node (lf 10268778631) (lf 1135006070465912884) (lf 10268778631) (lf 10268778631)) (node (lf 3825655833) (lf 98963563216948) (lf 3825655833) (lf 3825655833)) (node (lf 123709622395033) (lf 9076861061328427384936) (lf 123709622395033) (lf 123709622395033)) (lf 141304359002337)) (node (node (lf 47830433718291) (lf 963853888912605208) (lf 47830433718291) (lf 47830433718291)) (node (lf 1728707) (lf 1130504671069667342) (lf 1728707) (lf 1728707)) (lf 141302345490649) (lf 3424565)) (node (node (lf 2080563215) (lf 85766202179612) (lf 2080563215) (lf 2080563215)) (node (lf 8560262142083443769480) (lf 1044943975603830854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911047) (lf 3441009))) (node (node (node (lf 872488965) (lf 13086752798) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 1008923970718318622) (lf 16308936883) (lf 16308936883)) (node (lf 16443285653) (lf 7969930278730879074340) (lf 16443285653) (lf 16443285653)) (lf 1112522164304265398)) (node (node (lf 13758472331) (lf 138546787147840) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558540946620442) (lf 963880277192015936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1810635) (lf 3547567)) (node (node (lf 819738705199775878) (lf 83567179055128) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14430052551) (lf 1130504671606538262) (lf 14430052551) (lf 14430052551)) (lf 1925349) (lf 3547567)) (node (node (lf 417827) (lf 819740901605031964) (lf 417827) (lf 417827)) (node (lf 130305886871749) (lf 1130538760896692312) (lf 130305886871749) (lf 130305886871749)) (lf 16040943787) (lf 3441021))) (node (node (node (lf 13221798021) (lf 139646432993310) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025301) (lf 117653516058668) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 9003074058645175894072) (lf 119311441748167) (lf 119311441748167)) (lf 1693417238545760312)) (node (node (lf 1171593) (lf 1008923970718318659) (lf 1171593) (lf 1171593)) (node (lf 4362575901) (lf 1144037459110920256) (lf 4362575901) (lf 4362575901)) (lf 8389369933) (lf 3391773)) (node (node (lf 31337759285257) (lf 7379517368183718068248) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933703852101) (lf 1130512369261789222) (lf 48933703852101) (lf 48933703852101)) (lf 7852597349) (lf 3457357)) (node (node (lf 10847144912192639614982) (lf 1134992876326748188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027382927) (lf 1130537662861443182) (lf 14027382927) (lf 14027382927)) (lf 1957999) (lf 83567380250648))) (node (node (node (lf 10134610055) (lf 138546787147820) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 117653516058670) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 7969930297422576746566) (lf 6510288983) (lf 6510288983)) (lf 9445872513899808129212)) (node (node (lf 86321931657363) (lf 6715317487938654404632) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (lf 6510338079) (lf 3227943)) (node (node (lf 972878684850651272) (lf 9371846792941266337816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 128107132035271) (lf 1130537659237564472) (lf 128107132035271) (lf 128107132035271)) (lf 16443547813) (lf 3539297)) (node (node (lf 15637880997) (lf 123151745138718) (lf 15637880997) (lf 15637880997)) (node (lf 62128917192781) (lf 7969885227341442498568) (lf 62128917192781) (lf 62128917192781)) (lf 1990771) (lf 83570400452632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529384468508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 138546787123230) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 7674584207470803320854) (lf 16309215443) (lf 16309215443)) (lf 8523800663)) (node (node (lf 13490135177) (lf 109955995164736) (lf 13490135177) (lf 13490135177)) (node (lf 4362543129) (lf 8265060178308352278580) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 9076897092324469669996) (lf 761931) (lf 761931)) (lf 141304291885280)) (node (node (lf 47830836371475) (lf 1143997876691779608) (lf 47830836371475) (lf 47830836371475)) (node (lf 13758963909) (lf 1130504671472320532) (lf 13758963909) (lf 13758963909)) (lf 9445746397716005191888) (lf 3506487)) (node (node (lf 6509813789) (lf 1008892084880654364) (lf 6509813789) (lf 6509813789)) (node (lf 1679563) (lf 1130534361642156102) (lf 1679563) (lf 1679563)) (lf 9076870068535266164902) (lf 3539313))) (node (node (node (lf 2483134469) (lf 112163272884254) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 123152819290142) (lf 1482805) (lf 1482805)) (node (lf 1098997070428668052) (lf 9002947946860493013028) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986913337)) (node (node (lf 918820095354028164) (lf 918844286085726280) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548443) (lf 1144024264971190336) (lf 1548443) (lf 1548443)) (lf 2056415) (lf 3260681)) (node (node (lf 963870386017198214) (lf 1008889885857529880) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8486466154191170060422) (lf 1130531059885998102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925351) (lf 3293509)) (node (node (lf 1466531) (lf 1008892084880932892) (lf 1466531) (lf 1466531)) (node (lf 114912724033677) (lf 1130538761970434152) (lf 114912724033677) (lf 114912724033677)) (lf 62129722662957) (lf 3359103))) (node (node (node (lf 2617319431) (lf 10939269164) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759956) (lf 139646432968748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1153055657374416952) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 1712265) (lf 1135030262339436640) (lf 1712265) (lf 1712265)) (node (lf 8389107765) (lf 1008916275210747976) (lf 8389107765) (lf 8389107765)) (lf 15101305037) (lf 3408159)) (node (node (lf 48932092846089) (lf 900803493190172696) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166948361) (lf 1130537658029604902) (lf 48933166948361) (lf 48933166948361)) (lf 7315693637) (lf 3359063)) (node (node (lf 1368229) (lf 109955994976286) (lf 1368229) (lf 1368229)) (node (lf 16040845511) (lf 1130538762775740532) (lf 16040845511) (lf 16040845511)) (lf 13503521126143666995246) (lf 810737553325326360))) (node (node (node (lf 13355901063) (lf 10939269166) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 1008916274136809518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 8560262136579375169606) (lf 5973401625) (lf 5973401625)) (lf 14093884496544902529086)) (node (node (lf 10537312403) (lf 7895909108658213191704) (lf 10537312403) (lf 10537312403)) (node (lf 8523341855) (lf 1130522262853320712) (lf 8523341855) (lf 8523341855)) (lf 15101321431) (lf 3375405)) (node (node (lf 221203) (lf 9371864807339775852568) (lf 221203) (lf 221203)) (node (lf 128106595147913) (lf 1130512371275055172) (lf 128106595147913) (lf 128106595147913)) (lf 7047274567) (lf 3342691)) (node (node (lf 1908873) (lf 98960341893150) (lf 1908873) (lf 1908873)) (node (lf 1513271053890756680) (lf 1153035862943596552) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16577880243) (lf 1143997876692082712)))) (node (node (node (node (lf 1204359) (lf 4496654366) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852390) (lf 109958679560222) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14161584277) (lf 9076843001849941131286) (lf 14161584277) (lf 14161584277)) (lf 140204310421719)) (node (node (lf 9597722763) (lf 112163272884288) (lf 9597722763) (lf 9597722763)) (node (lf 12416622745) (lf 918834384642506806) (lf 12416622745) (lf 12416622745)) (lf 1007711) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 900803493190008856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13490495621) (lf 1130531059751780372) (lf 13490495621) (lf 13490495621)) (lf 1153045214564909264) (lf 3522875)) (node (node (lf 4362313753) (lf 85766202294300) (lf 4362313753) (lf 4362313753)) (node (lf 1679437) (lf 1044949473161969744) (lf 1679437) (lf 1679437)) (lf 7584161865) (lf 3424633))) (node (node (node (lf 4630814725) (lf 123151745310750) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 139646433361950) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1153051257985663012) (lf 65426915254343) (lf 65426915254343)) (lf 7852597337)) (node (node (lf 1215988393071165446) (lf 1008918479804039244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056383) (lf 1135019264605519936) (lf 2056383) (lf 2056383)) (lf 1728667) (lf 3244303)) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 140754333909014) (lf 57729259987013) (lf 57729259987013)) (lf 1990891) (lf 3227975)) (node (node (lf 10773348923200854310916) (lf 8265042150715703230492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886822541) (lf 1108015258624950299) (lf 130305886822541) (lf 130305886822541)) (lf 68726792233005) (lf 3473791))) (node (node (node (lf 4764852231) (lf 112155286855724) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 123152819290156) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 7969930296323065118788) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 10134659219) (lf 1144037459110920259) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 9298167931624653324364) (lf 12685058205) (lf 12685058205)) (lf 2072797) (lf 3244321)) (node (node (lf 119307280507017) (lf 83570400428056) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729796874249) (lf 1130512370469748792) (lf 57729796874249) (lf 57729796874249)) (lf 15906709733) (lf 3490139)) (node (node (lf 1908903) (lf 7516553246) (lf 1908903) (lf 1908903)) (node (lf 999913480043151502) (lf 7305586267904576503816) (lf 999913480043151502) (lf 999913480043151502)) (lf 139654017663206) (lf 83567380529176))) (node (node (node (lf 1188963496369373188) (lf 819754099167117364) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9076653869361651826838) (lf 123152819290158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 9076843033735778336848) (lf 14564384969) (lf 14564384969)) (lf 141304358953199)) (node (node (lf 99516071190661) (lf 9371648634557661675544) (lf 99516071190661) (lf 99516071190661)) (node (lf 1441187619047702584) (lf 1130534357481406472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 17114587351) (lf 3506477)) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 128107668906181) (lf 1130531062973005892) (lf 128107668906181) (lf 128107668906181)) (lf 7986798663) (lf 3309929)) (node (node (lf 3020251147) (lf 1008905279020367902) (lf 3020251147) (lf 3020251147)) (node (lf 15101206729) (lf 9076861008551869251592) (lf 15101206729) (lf 15101206729)) (lf 7852679221) (lf 89620667007004)))) (node (node (node (node (lf 1597579) (lf 98960543219742) (lf 1597579) (lf 1597579)) (node (lf 3557187603) (lf 1008918473160097822) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 7674593222366639472676) (lf 14564237461) (lf 14564237461)) (lf 140204310192311)) (node (node (lf 42334217674763) (lf 123158389325888) (lf 42334217674763) (lf 42334217674763)) (node (lf 499755) (lf 7896107283534492270646) (lf 499755) (lf 499755)) (lf 1007691) (lf 3350935)) (node (node (lf 100615582834823) (lf 1134990677302935576) (lf 100615582834823) (lf 100615582834823)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (lf 827427) (lf 3440961)) (node (node (lf 1297089471254331416) (lf 810733699129049116) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 100344827939109294114947084) (lf 140754334384208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976939) (lf 3219847))) (node (node (node (lf 11074117765) (lf 138549404860446) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 1008905279020367916) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 1153051258119880742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338862825560)) (node (node (lf 1171595) (lf 1135019267223158860) (lf 1171595) (lf 1171595)) (node (lf 9224227824150015983770) (lf 1135024762163740736) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1810525) (lf 3162391)) (node (node (lf 3825410071) (lf 8264952076524132401176) (lf 3825410071) (lf 3825410071)) (node (lf 44535120453641) (lf 1107975678689460260) (lf 44535120453641) (lf 44535120453641)) (lf 1990819) (lf 3424585)) (node (node (lf 1026919682161262724) (lf 963856089681149980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 140753326931995) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 138554371817700) (lf 702645109250031640))) (node (node (node (lf 9597689991) (lf 123158389325868) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508503) (lf 1008905279020367918) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 9076843027138708570180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276)) (node (node (lf 29138736029715) (lf 702645106767003672) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362592303) (lf 114359612170320) (lf 4362592303) (lf 4362592303)) (lf 16980353181) (lf 3309861)) (node (node (lf 828746454143238280) (lf 7896107267041817853976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 119310502125765) (lf 1062950677531951160) (lf 119310502125765) (lf 119310502125765)) (lf 16443613413) (lf 3440993)) (node (node (lf 1515685) (lf 4295344158) (lf 1515685) (lf 1515685)) (node (lf 1071978770662473870) (lf 7674728314962298044424) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1657386792662171752) (lf 918817891968114712))) (node (node (node (lf 1188989885655097350) (lf 918833285130903604) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339772813337) (lf 8264961099116549947444) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 1153055658985029712) (lf 119311441666201) (lf 119311441666201)) (lf 9445881521099734106334)) (node (node (lf 10537312389) (lf 819738698689265688) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 1130484879725854732) (lf 680003) (lf 680003)) (lf 6510321753) (lf 3457327)) (node (node (lf 990878240020267148) (lf 85764860002332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8560262142083443769540) (lf 1130538759554515012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577798375) (lf 3285391)) (node (node (lf 24741897609229) (lf 100059853537310) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 1153051256375050252) (lf 14027432137) (lf 14027432137)) (lf 16980549875) (lf 85766403784732))))) (node (node (node (node (node (lf 155653) (lf 1008892084880695324) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 117653516058654) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761491) (lf 7674584206371291693076) (lf 1761491) (lf 1761491)) (lf 1135041812513980596)) (node (node (lf 10268778629) (lf 100066497396790) (lf 10268778629) (lf 10268778629)) (node (lf 35737953542169) (lf 1135006070465888308) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905540248) (lf 1153051262549065832) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304291885280)) (node (node (lf 30238650343447) (lf 1008889885857398808) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 1062934733740933134) (lf 1613893) (lf 1613893)) (lf 123709890961617) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 900805692213149724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443753096) (lf 1130531063107223622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577781959) (lf 3457393))) (node (node (node (lf 1409359877) (lf 109955995164702) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 117655261069342) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854691524) (lf 8560226089090658467876) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1144050110474928310)) (node (node (lf 10537246853) (lf 138551552344128) (lf 10537246853) (lf 10537246853)) (node (lf 1564861) (lf 1008916274136809536) (lf 1564861) (lf 1564861)) (lf 2056413) (lf 3178761)) (node (node (lf 963853893275631750) (lf 900803493190025240) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512007) (lf 1130511268676403222) (lf 13490512007) (lf 13490512007)) (lf 1990885) (lf 3178821)) (node (node (lf 1351843) (lf 900805692213428252) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 140754334449752) (lf 112713566560397) (lf 112713566560397)) (lf 1941613) (lf 3473789))) (node (node (node (lf 1105927) (lf 10939121708) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 123151745286188) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 9076861034940148318264) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 1712271) (lf 1008923977362178134) (lf 1712271) (lf 1712271)) (node (lf 8389140541) (lf 138546787516480) (lf 8389140541) (lf 8389140541)) (lf 6241755165) (lf 3473693)) (node (node (lf 48929945329673) (lf 8264961083723387158552) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874309) (lf 1130522264866586662) (lf 57729796874309) (lf 57729796874309)) (lf 7047258181) (lf 3490125)) (node (node (lf 12282290311) (lf 98959536521246) (lf 12282290311) (lf 12282290311)) (node (lf 16040730767) (lf 1130538762373087342) (lf 16040730767) (lf 16040730767)) (lf 62129856929839) (lf 107212584501272))) (node (node (node (lf 11208351879) (lf 138551552344108) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 123151745286190) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 8560226107782356140102) (lf 53332287348761) (lf 53332287348761)) (lf 9335178535360133824700)) (node (node (lf 99516071190675) (lf 702645109048705048) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341879) (lf 1130504670667014152) (lf 8523341879) (lf 8523341879)) (lf 8523604055) (lf 3260711)) (node (node (lf 1269787) (lf 8265060162915189489688) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 1130538758749208632) (lf 114912455614601) (lf 114912455614601)) (lf 15369543845) (lf 3162467)) (node (node (lf 15637717129) (lf 7516569630) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192777) (lf 8560181037701221892104) (lf 62128917192777) (lf 62128917192777)) (lf 7986896947) (lf 1134996726496591896)))) (node (node (node (node (lf 1106053) (lf 1134992876326379548) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 139646432968734) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 7305658333195195957270) (lf 14430134419) (lf 14430134419)) (lf 8523800631)) (node (node (lf 1646729) (lf 109964249595968) (lf 1646729) (lf 1646729)) (node (lf 12416639157) (lf 1008905280094470196) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 1153056760375722092) (lf 1007709) (lf 1007709)) (lf 17249059040)) (node (node (lf 47832446984211) (lf 83565971079192) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (lf 1013431976714764496) (lf 3359035)) (node (node (lf 4362330137) (lf 85769423405084) (lf 4362330137) (lf 4362330137)) (node (lf 13758980235) (lf 1130537660177088582) (lf 13758980235) (lf 13758980235)) (lf 1908841) (lf 3252619))) (node (node (node (lf 4630618117) (lf 117658683621406) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 1135030259721961502) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269451923604) (lf 9076734923155465437220) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986815065)) (node (node (lf 1171471) (lf 963882476215304259) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 963882476215304256) (lf 2056381) (lf 2056381)) (lf 1826971) (lf 3293449)) (node (node (lf 963870385950048390) (lf 83570400280600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 1062934734277804054) (lf 1646665) (lf 1646665)) (lf 1990887) (lf 3342661)) (node (node (lf 1351717) (lf 85769423683612) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 140754334580840) (lf 130306155323533) (lf 130306155323533)) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 4764803079) (lf 4496818220) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 1008916274136809516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 7674737355146901635140) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 114358739894408) (lf 1135030259721961539) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094009373) (lf 9298167929425630068808) (lf 4094009373) (lf 4094009373)) (lf 16980386013) (lf 3440927)) (node (node (lf 84628054252196339615170568) (lf 918817891968090136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57729259970569) (lf 1130538757541249062) (lf 57729259970569) (lf 57729259970569)) (lf 7852564549) (lf 3424599)) (node (node (lf 15637733541) (lf 112155286667294) (lf 15637733541) (lf 15637733541)) (node (lf 16040648847) (lf 140754334679156) (lf 16040648847) (lf 16040648847)) (lf 13503584176538450182190) (lf 810731500307120152))) (node (node (node (lf 13356032135) (lf 112161125400622) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 109958679560238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 9076861042636729712710) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902398014)) (node (node (lf 86321931657349) (lf 8264843990133075312664) (lf 86321931657349) (lf 86321931657349)) (node (lf 17114325175) (lf 1130531058946473992) (lf 17114325175) (lf 17114325175)) (lf 1843423) (lf 3391789)) (node (node (lf 1286299) (lf 963853890657894424) (lf 1286299) (lf 1286299)) (node (lf 119311039013061) (lf 936856485035114564) (lf 119311039013061) (lf 119311039013061)) (lf 7047274535) (lf 3178857)) (node (node (lf 15637880969) (lf 900818886352863262) (lf 15637880969) (lf 15637880969)) (node (lf 14027432137) (lf 8560262102494514708488) (lf 14027432137) (lf 14027432137)) (lf 9224480056519836713138) (lf 89620666892316)))) (node (node (node (node (lf 1335431) (lf 13086588958) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 1135017065582231582) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832836805) (lf 9076861016248450646038) (lf 14832836805) (lf 14832836805)) (lf 140204310421687)) (node (node (lf 11476770955) (lf 117653516083264) (lf 11476770955) (lf 11476770955)) (node (lf 101717040857240) (lf 1008906378532094006) (lf 101717040857240) (lf 101717040857240)) (lf 778267) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 918817891967926296) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369609413) (lf 1062934734143586324) (lf 15369609413) (lf 15369609413)) (lf 1153045214430691536) (lf 3350935)) (node (node (lf 6509797401) (lf 1008892084880769052) (lf 6509797401) (lf 6509797401)) (node (lf 44535388872717) (lf 1062963868517138459) (lf 44535388872717) (lf 44535388872717)) (lf 13282160193960349040712) (lf 3449251))) (node (node (node (lf 11074084997) (lf 123158389325854) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 1144052852273938462) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1153035864956862502) (lf 48934106488855) (lf 48934106488855)) (lf 7852597305)) (node (node (lf 1215997189164187654) (lf 112161125695564) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466523) (lf 1144026463994478656) (lf 1466523) (lf 1466523)) (lf 2056395) (lf 3391763)) (node (node (lf 31337759301653) (lf 810731500105793560) (lf 31337759301653) (lf 31337759301653)) (node (lf 40136939708425) (lf 936838892849070116) (lf 40136939708425) (lf 40136939708425)) (lf 1925315) (lf 3293511)) (node (node (lf 10773348927598900822020) (lf 8265060165114212745244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707854109071898132676) (lf 1108015261108060268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 2617434119) (lf 112163272884268) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796967) (lf 1135030259721961516) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8560226106682844512324) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516)) (node (node (lf 12013707411) (lf 1144037463741677664) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 1135030259722092640) (lf 16980091061) (lf 16980091061)) (lf 1810589) (lf 3178789)) (node (node (lf 119309428007063) (lf 1134990677303099416) (lf 119309428007063) (lf 119309428007063)) (node (lf 57730333745161) (lf 1130517868027969592) (lf 57730333745161) (lf 57730333745161)) (lf 16443580645) (lf 3318163)) (node (node (lf 12416508041) (lf 138546786959390) (lf 12416508041) (lf 12416508041)) (node (lf 1071971074081079438) (lf 7674584199774221926408) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 62129856946281) (lf 107212584779800))) (node (node (node (lf 9740205143286557491204) (lf 98960341893155) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653868811560468630) (lf 1135030259721961518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 9003074071839315427408) (lf 14564384921) (lf 14564384921)) (lf 141304358953151)) (node (node (lf 10268876933) (lf 83565836746776) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (lf 2089183) (lf 3522861)) (node (node (lf 1946329101) (lf 1134990677303492632) (lf 1946329101) (lf 1946329101)) (node (lf 128107668971721) (lf 1062957274601717828) (lf 128107668971721) (lf 128107668971721)) (lf 7986798631) (lf 3342697)) (node (node (lf 7181017131) (lf 98963563118622) (lf 7181017131) (lf 7181017131)) (node (lf 1712329) (lf 1153051256106614792) (lf 1712329) (lf 1712329)) (lf 8389566565) (lf 89620667023388)))) (node (node (node (node (lf 1335443) (lf 4295254046) (lf 1335443) (lf 1335443)) (node (lf 7717953587) (lf 112157702848542) (lf 7717953587) (lf 7717953587)) (node (lf 16443449493) (lf 7674674287159932289060) (lf 16443449493) (lf 16443449493)) (lf 1144050111280365782)) (node (node (lf 42334217674757) (lf 10939662400) (lf 42334217674757) (lf 42334217674757)) (node (lf 516147) (lf 1008906379606097974) (lf 516147) (lf 516147)) (lf 104576584825608356753915930) (lf 3449251)) (node (node (lf 118207768879239) (lf 1143997876691894296) (lf 118207768879239) (lf 118207768879239)) (node (lf 12027664485213765386246) (lf 140754333892628) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 843843) (lf 3473729)) (node (node (lf 303139) (lf 8264952078723155656732) (lf 303139) (lf 303139)) (node (lf 100344827939107644646129676) (lf 1130531064315183192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 109412288176133265261412394) (lf 3375485))) (node (node (node (lf 13221601413) (lf 138546787147806) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 1135006070465789996) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 8707746009480191049784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338862825528)) (node (node (lf 1171591) (lf 1135019264605519939) (lf 1171591) (lf 1171591)) (node (lf 1548349) (lf 1144031961552699456) (lf 1548349) (lf 1548349)) (lf 6510321741) (lf 3277079)) (node (node (lf 31337759301641) (lf 810731503327019032) (lf 31337759301641) (lf 31337759301641)) (node (lf 57730333745223) (lf 140754334023716) (lf 57730333745223) (lf 57730333745223)) (lf 8929278100447367282850) (lf 3457353)) (node (node (lf 1368103) (lf 1008892085954936860) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 140753327317100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130307833233612) (lf 878287699444989976))) (node (node (node (lf 10134560903) (lf 10939662380) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 1008906378532012078) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 9003074065242245660740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 29139004497941) (lf 702645107706527768) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592287) (lf 129752774959212) (lf 4362592287) (lf 4362592287)) (lf 1826911) (lf 3326245)) (node (node (lf 972861642219094152) (lf 8265042148516679974936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595147973) (lf 1062950675384467512) (lf 128106595147973) (lf 128106595147973)) (lf 15906676933) (lf 3473761)) (node (node (lf 1351817) (lf 109955994992670) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (lf 1657386792662171728) (lf 963853888912908312))) (node (node (node (lf 1188989885655097348) (lf 1008905283517022260) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3825655861) (lf 900818886352961588) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 8707908156658962727000) (lf 15101272265) (lf 15101272265)) (lf 9445881521099733975230)) (node (node (lf 12147990677) (lf 83567178924056) (lf 12147990677) (lf 12147990677)) (node (lf 1614019) (lf 738675560435449868) (lf 1614019) (lf 1614019)) (lf 6510321745) (lf 3506479)) (node (node (lf 990895282651873428) (lf 85764994220060) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7969930299079227113608) (lf 140754334285892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257863) (lf 3342703)) (node (node (lf 59926403915789) (lf 1008906378532012062) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 7674584203072756809742) (lf 15101206733) (lf 15101206733)) (lf 139104664576181) (lf 107212853215260))))) (node (node (node (node (node (lf 90119) (lf 1008895937198424092) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 123151745286174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1990867) (lf 9076861015148939018260) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 1122437) (lf 1008913531129298998) (lf 1122437) (lf 1122437)) (node (lf 4362543157) (lf 1144013269854847028) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 9076870070726705397868) (lf 778333) (lf 778333)) (lf 17249059068)) (node (node (lf 47830836387863) (lf 83570400149528) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926681079912863791333380) (lf 140754333843470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141302345474265) (lf 3408183)) (node (node (lf 2080612377) (lf 918820090991067164) (lf 2080612377) (lf 2080612377)) (node (lf 1663051) (lf 1062958374113345606) (lf 1663051) (lf 1663051)) (lf 16577781927) (lf 3482023))) (node (node (node (lf 2483101701) (lf 112161125400606) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 1135024762163740702) (lf 16308953267) (lf 16308953267)) (node (lf 990910679371776148) (lf 8707800041680603316260) (lf 990910679371776148) (lf 990910679371776148)) (lf 9372058511608756486326)) (node (node (lf 13758472325) (lf 139648916504640) (lf 13758472325) (lf 13758472325)) (node (lf 1548467) (lf 109958679560256) (lf 1548467) (lf 1548467)) (lf 1810587) (lf 3211529)) (node (node (lf 963870386017198226) (lf 918817891967942680) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 118210990497927) (lf 1130512368188047382) (lf 118210990497927) (lf 118210990497927)) (lf 1876163) (lf 3195205)) (node (node (lf 1368227) (lf 918820090991345692) (lf 1368227) (lf 1368227)) (node (lf 121510062301381) (lf 1062977065811017832) (lf 121510062301381) (lf 121510062301381)) (lf 62129722712141) (lf 3506557))) (node (node (node (lf 1006706695) (lf 4496670764) (lf 1006706695) (lf 1006706695)) (node (lf 6936804533563976614036) (lf 7516717100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1153051259327840312) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 1155209) (lf 123156241973344) (lf 1155209) (lf 1155209)) (node (lf 4094074925) (lf 139646433361984) (lf 4094074925) (lf 4094074925)) (lf 8389369885) (lf 3490077)) (node (node (lf 3825410057) (lf 819738702581776408) (lf 3825410057) (lf 3825410057)) (node (lf 44535120437257) (lf 1130531060959739942) (lf 44535120437257) (lf 44535120437257)) (lf 7047258149) (lf 3539277)) (node (node (lf 15503515783) (lf 100059182366750) (lf 15503515783) (lf 15503515783)) (node (lf 13624729743) (lf 140754334629998) (lf 13624729743) (lf 13624729743)) (lf 62129856897071) (lf 89620398571544))) (node (node (node (lf 13355835527) (lf 139648916504620) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669463) (lf 7516717102) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 8707800060372300988486) (lf 5973401673) (lf 5973401673)) (lf 2089087)) (node (node (lf 10268876947) (lf 7379400274593406222360) (lf 10268876947) (lf 10268876947)) (node (lf 4228243487) (lf 1130511267736879112) (lf 4228243487) (lf 4228243487)) (lf 6376054815) (lf 3309863)) (node (node (lf 237595) (lf 918817894384107544) (lf 237595) (lf 237595)) (node (lf 128107668906183) (lf 140754334187576) (lf 128107668906183) (lf 128107668906183)) (lf 1892455) (lf 3195235)) (node (node (lf 1515657) (lf 138546786975774) (lf 1515657) (lf 1515657)) (node (lf 1513262256791060552) (lf 7969930263337716285448) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16577896691) (lf 1134990677303123992)))) (node (node (node (node (lf 1335429) (lf 1144000075715338268) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 918844280247222302) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564352197) (lf 9002839852772854530070) (lf 14564352197) (lf 14564352197)) (lf 7986667575)) (node (node (lf 13490135177) (lf 112161125400640) (lf 13490135177) (lf 13490135177)) (node (lf 101717107974297) (lf 9298167918430513791028) (lf 101717107974297) (lf 101717107974297)) (lf 761883) (lf 17249042656)) (node (node (lf 47832447049751) (lf 810731499300421656) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 1130517865612050452) (lf 112713432342661) (lf 112713432342661)) (lf 1153045214564942040) (lf 3391803)) (node (node (lf 6509813785) (lf 1134992876326076444) (lf 6509813785) (lf 6509813785)) (node (lf 1925323) (lf 1130538759688732742) (lf 1925323) (lf 1925323)) (lf 7584161895) (lf 3375481))) (node (node (node (lf 2483200005) (lf 117653516083230) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 1144037459110920222) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854576788) (lf 1153035864822644772) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986815033)) (node (node (lf 25840603750411) (lf 1008918477656555596) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 1008918473160097856) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 3326217)) (node (node (lf 1253401) (lf 1134990677302951960) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 1130537656955863062) (lf 44535120453701) (lf 44535120453701)) (lf 1892547) (lf 3162439)) (node (node (lf 29140078338053) (lf 1134992876326354972) (lf 29140078338053) (lf 29140078338053)) (node (lf 130306960629957) (lf 1071986464089030764) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 1543626759) (lf 13086752812) (lf 1543626759) (lf 1543626759)) (node (lf 9002857884217955877012) (lf 1008918473160097836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 7969885260326791331908) (lf 135804250415255) (lf 135804250415255)) (lf 2056435)) (node (node (lf 1543675923) (lf 1135030264486920288) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 963882477960216652) (lf 8389107757) (lf 8389107757)) (lf 15101304989) (lf 3490079)) (node (node (lf 101715094462613) (lf 963853888912883736) (lf 101715094462613) (lf 101715094462613)) (node (lf 57730333810761) (lf 140754334040102) (lf 57730333810761) (lf 57730333810761)) (lf 7852564517) (lf 3490135)) (node (node (lf 1515687) (lf 117653515894814) (lf 1515687) (lf 1515687)) (node (lf 16040845455) (lf 140754334695542) (lf 16040845455) (lf 16040845455)) (lf 17114718443) (lf 819744752580083736))) (node (node (node (lf 7305658333200028598407) (lf 123156241842222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 1008918473160097838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 8560262142076933308496) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 99516339658901) (lf 702645112269930520) (lf 99516339658901) (lf 99516339658901)) (node (lf 17047216310) (lf 1062934733338279944) (lf 17047216310) (lf 17047216310)) (lf 17114603743) (lf 3440941)) (node (node (lf 1269907) (lf 1008889886931681304) (lf 1269907) (lf 1269907)) (node (lf 128107132035269) (lf 1130522266879852612) (lf 128107132035269) (lf 128107132035269)) (lf 7449927751) (lf 3211625)) (node (node (lf 1044936279761125512) (lf 918833285130780702) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15101206733) (lf 9076842994153359736840) (lf 15101206733) (lf 15101206733)) (lf 2007157) (lf 85766403506204)))) (node (node (node (node (lf 1597575) (lf 10939121694) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1144024264971190302) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 1153052356557783062) (lf 14832836757) (lf 14832836757)) (lf 140204310323415)) (node (node (lf 7453250302387237781643) (lf 123156241842240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516157) (lf 100063074844726) (lf 516157) (lf 516157)) (lf 680011) (lf 3293443)) (node (node (lf 100615582834835) (lf 1008889885857513496) (lf 100615582834835) (lf 100615582834835)) (node (lf 13758931077) (lf 1130533258775068692) (lf 13758931077) (lf 13758931077)) (lf 843877) (lf 3375425)) (node (node (lf 6510092317) (lf 85766202310684) (lf 6510092317) (lf 6510092317)) (node (lf 100344827939109294114947140) (lf 1062963871671484496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108541542600) (lf 3539321))) (node (node (node (lf 13221568645) (lf 10939662366) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 123151745138732) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 9003074048749571244070) (lf 65426780905495) (lf 65426780905495)) (lf 7852466233)) (node (node (lf 1215997190170861578) (lf 112157702848579) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 2056371) (lf 1008923970718318656) (lf 2056371) (lf 2056371)) (lf 1663131) (lf 3195157)) (node (node (lf 48929945346069) (lf 7379508360984463310872) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852103) (lf 1130517866685792292) (lf 48933703852103) (lf 48933703852103)) (lf 1925283) (lf 3342663)) (node (node (lf 12148056197) (lf 918820093407363100) (lf 12148056197) (lf 12148056197)) (node (lf 8117504253868195217548) (lf 1108015258960576620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 4764917767) (lf 123156241842220) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 1144037459110920236) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 8707800059272789360708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675216444)) (node (node (lf 7748434236364146507923) (lf 138549404860528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091037) (lf 1144037459111051360) (lf 16980091037) (lf 16980091037)) (lf 16980353229) (lf 3195173)) (node (node (lf 101715094446217) (lf 1143997876692058136) (lf 101715094446217) (lf 101715094446217)) (node (lf 99135754527527676485877828) (lf 1130522266074546232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241477) (lf 3375457)) (node (node (lf 15637880999) (lf 139646432804894) (lf 15637880999) (lf 15637880999)) (node (lf 1071978771065159822) (lf 7305658325498614562824) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 62129856913489) (lf 900803493189935128))) (node (node (node (lf 1188989884648439812) (lf 98966985769012) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515577) (lf 1144037459110920238) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 9076861048134287851600) (lf 123709622509769) (lf 123709622509769)) (lf 141304358887647)) (node (node (lf 12147957909) (lf 83565970964504) (lf 12147957909) (lf 12147957909)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (lf 1843297) (lf 3359023)) (node (node (lf 85837127663780156267462668) (lf 1143997876692451352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311039013001) (lf 1130533261996294212) (lf 119311039013001) (lf 119311039013001)) (lf 6912794663) (lf 3359083)) (node (node (lf 7181033515) (lf 1135006070465789982) (lf 7181033515) (lf 7181033515)) (node (lf 1843409) (lf 7674584201973245181964) (lf 1843409) (lf 1843409)) (lf 8389566517) (lf 85766202220572)))) (node (node (node (node (lf 7158066364012550996100) (lf 10939269150) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 1135019264605519902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 7674728330355460833316) (lf 16443482309) (lf 16443482309)) (lf 1144050111280365750)) (node (node (lf 42334217805837) (lf 7516741696) (lf 42334217805837) (lf 42334217805837)) (node (lf 516139) (lf 9298167919530025418806) (lf 516139) (lf 516139)) (lf 1827037) (lf 3482023)) (node (node (lf 118209782161559) (lf 810731499300438040) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027736542807803314182) (lf 1130494776001740822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 106994141370981130044981282) (lf 3506497)) (node (node (lf 319523) (lf 819740898383806492) (lf 319523) (lf 319523)) (node (lf 100344827939109294114897932) (lf 1062968269717995608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040960235) (lf 3391869))) (node (node (node (lf 11074183301) (lf 138551552344094) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 109955995140140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8707800052675719594040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1693418338862694456)) (node (node (lf 9597722761) (lf 1135019269370642508) (lf 9597722761) (lf 9597722761)) (node (lf 4362575925) (lf 123152819290176) (lf 4362575925) (lf 4362575925)) (lf 8389402717) (lf 3424537)) (node (node (lf 48929945346057) (lf 9297969744653746339864) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166964745) (lf 1130504672680280102) (lf 48933166964745) (lf 48933166964745)) (lf 1876069) (lf 3375437)) (node (node (lf 10846928735012479320070) (lf 9298167905236374257692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027415751) (lf 140753327054956) (lf 14027415751) (lf 14027415751)) (lf 138554371817676) (lf 83565232767000))) (node (node (node (lf 11208302727) (lf 13087146028) (lf 11208302727) (lf 11208302727)) (node (lf 65424633159703) (lf 109955995140142) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 9076861041537218084932) (lf 1777753) (lf 1777753)) (lf 141304224653501)) (node (node (lf 10182836929063844724740) (lf 702645107840745496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (lf 6510338135) (lf 3162407)) (node (node (lf 972878684850667668) (lf 900803495874592792) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 110514274869385) (lf 1130533261190987832) (lf 110514274869385) (lf 110514274869385)) (lf 15906676901) (lf 3490145)) (node (node (lf 1908901) (lf 112155286683678) (lf 1908901) (lf 1908901)) (node (lf 53331750395977) (lf 8560172030501967134728) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662138960) (lf 1008889885857701912))) (node (node (node (lf 10268778631) (lf 1008905279020490804) (lf 10268778631) (lf 10268778631)) (node (lf 35737953558553) (lf 918833285130879028) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 9076861052532334362712) (lf 15101272217) (lf 15101272217)) (lf 9445881521099197104318)) (node (node (lf 6641530511650192507012) (lf 900803493189894168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630403) (lf 882790748511567884) (lf 1630403) (lf 1630403)) (lf 6510288977) (lf 3195187)) (node (node (lf 990895282651873420) (lf 810733698323562524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8560226109437932765320) (lf 936857584546742342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638257831) (lf 3375473)) (node (node (lf 11068316684945203691532) (lf 100063074762782) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206729) (lf 9076842997451894620174) (lf 15101206729) (lf 15101206729)) (lf 16980549861) (lf 918823944650850332))))) (node (node (node (node (node (lf 155659) (lf 1008892084880957468) (lf 155659) (lf 155659)) (node (lf 11068532865973856010252) (lf 7516717086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728659) (lf 1153051256911921172) (lf 1728659) (lf 1728659)) (lf 7986896951)) (node (node (lf 1253513) (lf 109962102112320) (lf 1253513) (lf 1253513)) (node (lf 3825639449) (lf 8265042163909842763828) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1153052362329145452) (lf 761939) (lf 761939)) (lf 141304291885280)) (node (node (lf 47832447000599) (lf 1134990677302820888) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940559313576148996) (lf 1130494775867523092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141302345441489) (lf 3424567)) (node (node (lf 4362330141) (lf 963856087935860764) (lf 4362330141) (lf 4362330141)) (node (lf 7181279307) (lf 1130533262130511942) (lf 7181279307) (lf 7181279307)) (lf 15503777959) (lf 3506545))) (node (node (node (lf 4630585349) (lf 112155286855710) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 1144031961552699422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854691476) (lf 8781587017975575740452) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986913385)) (node (node (lf 13758603405) (lf 139646432993344) (lf 13758603405) (lf 13758603405)) (node (lf 1548459) (lf 1135017065582231616) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 3227913)) (node (node (lf 7896026202252887867526) (lf 963853888912736280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14430036103) (lf 1044920335768289302) (lf 14430036103) (lf 14430036103)) (lf 1876131) (lf 3227973)) (node (node (lf 1400995) (lf 963856087936139292) (lf 1400995) (lf 1400995)) (node (lf 130306155323589) (lf 1130537662458789992) (lf 130306155323589) (lf 130306155323589)) (lf 62129722712109) (lf 3539325))) (node (node (node (lf 1543577607) (lf 98960543219756) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 138546787123244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1153052358839484472) (lf 122610110881943) (lf 122610110881943)) (lf 1007723)) (node (node (lf 1712269) (lf 123158389456992) (lf 1712269) (lf 1712269)) (node (lf 4094074909) (lf 8265060189303468556360) (lf 4094074909) (lf 4094074909)) (lf 1843421) (lf 3359007)) (node (node (lf 5972893705) (lf 9297978751853001097240) (lf 5972893705) (lf 5972893705)) (node (lf 57730333745221) (lf 1062940781927301158) (lf 57730333745221) (lf 57730333745221)) (lf 7852630117) (lf 3244369)) (node (node (lf 1035927981061849222) (lf 4295327774) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040681615) (lf 1108019657007087732) (lf 16040681615) (lf 16040681615)) (lf 69826572574767) (lf 83567380365336))) (node (node (node (lf 11208417415) (lf 139646432993324) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 139646432968750) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 1153035867104346182) (lf 48934106505241) (lf 48934106505241)) (lf 14093884496544902529118)) (node (node (lf 99516339626131) (lf 7526974227183351070744) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (lf 8523603999) (lf 3326247)) (node (node (lf 253979) (lf 9298077831044803428376) (lf 253979) (lf 253979)) (node (lf 119310502125705) (lf 891820488761327684) (lf 119310502125705) (lf 119310502125705)) (lf 7449944167) (lf 3309923)) (node (node (lf 1908921) (lf 139646432821278) (lf 1908921) (lf 1908921)) (node (lf 1513271052884082760) (lf 8560226073697495678984) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16577880275) (lf 1144003925751349272)))) (node (node (node (node (lf 1597573) (lf 10939105310) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 1008916274136809502) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14564352149) (lf 9076626829067826954262) (lf 14564352149) (lf 14564352149)) (lf 69826975031351)) (node (node (lf 1006739467) (lf 112155286855744) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 9371954894725486215220) (lf 12416639129) (lf 12416639129)) (lf 778315) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 83567179038744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15369576645) (lf 1130522263658627092) (lf 15369576645) (lf 15369576645)) (lf 1153045214564942032) (lf 3473723)) (node (node (lf 6510092319) (lf 1144000075715035164) (lf 6510092319) (lf 6510092319)) (node (lf 1663115) (lf 140754334302278) (lf 1663115) (lf 1663115)) (lf 7047274569) (lf 3408249))) (node (node (node (lf 4630683653) (lf 123156241842206) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 138546787516446) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 9076861023945032040484) (lf 1761367) (lf 1761367)) (lf 7986683961)) (node (node (lf 25840603750407) (lf 1008918473160097859) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564827) (lf 112157702848576) (lf 1564827) (lf 1564827)) (lf 2056403) (lf 3162383)) (node (node (lf 1677910037) (lf 1143997876691910680) (lf 1677910037) (lf 1677910037)) (node (lf 48933166964805) (lf 1130538756467507222) (lf 48933166964805) (lf 48933166964805)) (lf 1892515) (lf 3211591)) (node (node (lf 55528894341157) (lf 1144000075715313692) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 1099008061853302892) (lf 121509793800333) (lf 121509793800333)) (lf 62129722466349) (lf 3441023))) (node (node (node (lf 2617368583) (lf 112161125400620) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424645268) (lf 1135019264605519916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 8560181070686570725444) (lf 118211661586583) (lf 118211661586583)) (lf 2056427)) (node (node (lf 82814444134824463330082835) (lf 1144037461594194016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389107741) (lf 1008918474234003532) (lf 8389107741) (lf 8389107741)) (lf 1810637) (lf 3178785)) (node (node (lf 101715094462601) (lf 1008889885857677336) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933703852041) (lf 1130511270958104632) (lf 48933703852041) (lf 48933703852041)) (lf 6778560549) (lf 3359067)) (node (node (lf 1368201) (lf 123151745122334) (lf 1368201) (lf 1368201)) (node (lf 1071978771065159878) (lf 6124994647185017716744) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17114718439) (lf 89620398735384))) (node (node (node (lf 1122313) (lf 138549404860462) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 1144026463994478638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 8707908152260916215888) (lf 15101272279) (lf 15101272279)) (lf 115457101795695841518534718)) (node (node (lf 10537345173) (lf 9297861658262689251352) (lf 10537345173) (lf 10537345173)) (node (lf 4362575929) (lf 1130533257969762312) (lf 4362575929) (lf 4362575929)) (lf 1827031) (lf 3457325)) (node (node (lf 1269899) (lf 9298167903037351002136) (lf 1269899) (lf 1269899)) (node (lf 114912455598217) (lf 1044942876092203076) (lf 114912455598217) (lf 114912455598217)) (lf 7449927719) (lf 3228009)) (node (node (lf 3154485291) (lf 963869282075574302) (lf 3154485291) (lf 3154485291)) (node (lf 1712333) (lf 9003074032256896827400) (lf 1712333) (lf 1712333)) (lf 8389566579) (lf 107212852936732)))) (node (node (node (node (lf 1204363) (lf 98966985670686) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 963882476215304222) (lf 3691421747) (lf 3691421747)) (node (lf 16443449541) (lf 1153056754604359702) (lf 16443449541) (lf 16443449541)) (lf 140204310323383)) (node (node (lf 1155085) (lf 123151745310784) (lf 1155085) (lf 1155085)) (node (lf 499763) (lf 1135007169977516086) (lf 499763) (lf 499763)) (lf 1007699) (lf 3326211)) (node (node (lf 118207768879251) (lf 83570400264216) (lf 118207768879251) (lf 118207768879251)) (node (lf 8412634141899923931268) (lf 1130534358286712852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 827459) (lf 3408193)) (node (node (lf 6510092313) (lf 1008892084880785436) (lf 6510092313) (lf 6510092313)) (node (lf 100344827885064449117683724) (lf 1130537660848177232) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1925227) (lf 3187075))) (node (node (node (lf 10000375941) (lf 7516741662) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 98960341893164) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 9076861025044543668262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7047159865)) (node (node (lf 1215997190170861574) (lf 112163273179212) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056347) (lf 117655261069376) (lf 2056347) (lf 2056347)) (lf 9224371956932425629850) (lf 3277077)) (node (node (lf 1677910025) (lf 7527082313574408159256) (lf 1677910025) (lf 1677910025)) (node (lf 57729796874311) (lf 1062939682415673380) (lf 57729796874311) (lf 57729796874311)) (lf 1990851) (lf 3408201)) (node (node (lf 15369412773) (lf 8265105201110486532124) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898132620) (lf 1130538762238869612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135037413930598604) (lf 734172511369134104))) (node (node (node (lf 4765048839) (lf 123151745310764) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 98960341893166) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 138551552344176) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 9372081019704308629600) (lf 4362592311) (lf 4362592311)) (lf 14832738461) (lf 3260709)) (node (node (lf 119309428007061) (lf 7527172385566955733016) (lf 119309428007061) (lf 119309428007061)) (node (lf 114912455614661) (lf 1130531062167699512) (lf 114912455614661) (lf 114912455614661)) (lf 15638241445) (lf 3408225)) (node (node (lf 15637733513) (lf 98959536537630) (lf 15637733513) (lf 15637733513)) (node (lf 1071978771065127054) (lf 7305793433487435923464) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 62129722695761) (lf 918823944382414872))) (node (node (node (lf 9740205143286557491204) (lf 98960543318068) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953558581) (lf 819754092523339828) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 1153051260938453072) (lf 123709622509721) (lf 123709622509721)) (lf 141304358887615)) (node (node (lf 99516339626117) (lf 810731499300306968) (lf 99516339626117) (lf 99516339626117)) (node (lf 614467) (lf 140754333794312) (lf 614467) (lf 614467)) (lf 6510338137) (lf 3408175)) (node (node (lf 846763051944411276) (lf 9372080980121890029592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107132035209) (lf 1130537660042870852) (lf 128107132035209) (lf 128107132035209)) (lf 16040927463) (lf 3391851)) (node (node (lf 128654337392778) (lf 1144013269854748702) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 9076861010750892507148) (lf 123709085556937) (lf 123709085556937)) (lf 7852564533) (lf 89620667170844)))) (node (node (node (node (lf 1089541) (lf 4496818206) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 1144026463994478622) (lf 12282405043) (lf 12282405043)) (node (lf 14832672917) (lf 7674737337554715590692) (lf 14832672917) (lf 14832672917)) (lf 1144050111280234678)) (node (node (lf 10537246859) (lf 138549404860480) (lf 10537246859) (lf 10537246859)) (node (lf 417835) (lf 918844280247222336) (lf 417835) (lf 417835)) (lf 1810643) (lf 3514795)) (node (node (lf 118209782145159) (lf 819738698689396760) (lf 118209782145159) (lf 118209782145159)) (node (lf 98531217821732469624815622) (lf 828744803063103510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1892581) (lf 3522881)) (node (node (lf 352291) (lf 8264961085922410414108) (lf 352291) (lf 352291)) (node (lf 114912724082885) (lf 1130537661385048152) (lf 114912724082885) (lf 114912724082885)) (lf 15906726091) (lf 3416479))) (node (node (node (lf 13221666949) (lf 139648916504606) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 112155286831148) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 8707908139066776682552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1693418338057388088)) (node (node (lf 1171597) (lf 1144026463994478659) (lf 1171597) (lf 1171597)) (node (lf 4362575917) (lf 1135030259721961536) (lf 4362575917) (lf 4362575917)) (lf 6510321693) (lf 3375389)) (node (node (lf 1677893641) (lf 819738699360550936) (lf 1677893641) (lf 1677893641)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (lf 7315726437) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 9371954881531346681884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730823) (lf 140754334613612) (lf 16040730823) (lf 16040730823)) (lf 138554371768524) (lf 89620398456856))) (node (node (node (lf 13355786375) (lf 138549404860460) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 112155286831150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1153051260133146692) (lf 53332287348809) (lf 53332287348809)) (lf 9445872513900345000124)) (node (node (lf 10182836931263069331460) (lf 6641530511643681980440) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228309039) (lf 1130485978969063432) (lf 4228309039) (lf 4228309039)) (lf 8523620447) (lf 3211559)) (node (node (lf 972878684850667656) (lf 9298059816646293913624) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 119311039013063) (lf 1130534360702631992) (lf 119311039013063) (lf 119311039013063)) (lf 16443547845) (lf 3514795)) (node (node (lf 12416491657) (lf 117653515911198) (lf 12416491657) (lf 12416491657)) (node (lf 62127843418185) (lf 7674737322161552801800) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792527921232) (lf 1008913529116033048))) (node (node (node (lf 1122439) (lf 1008913530995081268) (lf 1122439) (lf 1122439)) (node (lf 4362543159) (lf 1008905279020466228) (lf 4362543159) (lf 4362543159)) (node (lf 14564270233) (lf 1153051261475323992) (lf 14564270233) (lf 14564270233)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 918817891967811608) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1062934733606715404) (lf 1663171) (lf 1663171)) (lf 12986944728738600517712) (lf 3391797)) (node (node (lf 8117414155484147122316) (lf 819740897712521244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8560262138234951729288) (lf 1130522267014070342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577847527) (lf 3408241)) (node (node (lf 11068532865973856059428) (lf 109955995140126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7718232147) (lf 9076861011850404134926) (lf 7718232147) (lf 7718232147)) (lf 139104664461493) (lf 918820090991370268))))))
set_option maxRecDepth 524288 in
private def p22892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36f460c857d0d5a1c4c39a82f5038e30246bf8c2b0ae215b46138c2d0ce20bd42e88531063610bc30d45719b2634f20e3c04b1b2601d435587530dca335c1288dbd1832071c61585711a7936f60ce85750381335e0258d9300ea1ab4389873519ae34cc60c4dbb83a230626dccc271b6f19c46164db588320c1c60e4cd78afa335a0e3c57d034a099c0e34d93804e008c6c94da780f201d409880271b27300c20c8c1c9a57067409d82551a5601e231acc1f184218d460d8d9303aa30626c9cc211b26307a31ac04b05ea0524317863500f230b46158c290d5a1aac2bc85e50e261d4c39a86e51b6630646da82671b4e30226dac2f50c4235142178c270ada0c7a6d9c2f5033a15d40e0831f04a210bc3104d938096051c6d7472d983e30840258c2b08621cb43cb86a31b2536c63998d9d037d36be03c8dad8d5a36ae38987351a6536a660f8c2105ea369e219831a88630bd42b88431063d3696201845a9b3715ac09e8077185a1ab435587130ea61dcc37285930ba6366c6134da399ba30a26d0ccc90e5d367e0f28c1a9b1b36343734d9d8ea61b926cdc19d038236141288c2b1b3315fc3388d451a7f14c42e8444780ce30640348c1f0aea016c5e9833d0086051c69f4443888e110c25b4d979a1e1daa6cac027183a0dc4610832b1b27051c03c4d91833a15ac28e4d8f85e6152c1834d8d8e261cd46984d8b84720372678c47319e136260238113000601da6c3c13700ed361612e8d769b0718dc3188c1b048230a26c0c02500422fd26bfc571086a0c7a6bec7530d5509c62c1805f065109be13782ad04e101360268181022133fe0cd8cfe9aef06746bb4d7b8dc21ac63c586b09af3112c1944d778ad6014c0e04d75833a033409982550382044c3718d738ef21aea127c3f51a01092e12782a5049535c6277832108a935be2638d6d89d2142a6b5c0ef09a6109a6b4c4eb0a1d0fde1fb85bc9acf0db451dc5550b2904a60928a83059a28da092c2c3057a0afc51d40118252004409245bf87120f422dec4c708f6142a290c5bf0a4216f26b2c2ab05461a0433e4d6384061c863d186ef8f0a1bba379c7210de535860f782129abf158c0dc4d5d89a605e2208c411096d356e2f286029ab317942af86029aaf131c2854d558a3e14842e84c9d8426191464e417d82d605f26a9c7130ee51b560ce8d310e5e1ccc3cc87530daa1b940d9827b038135462ad8cc08d1f1a3c3b5417d89a605f26a7c0fb0491353627784b68c47192c32486868c3f187c29586229a37085c1508d1b0f35352e2c281c69a9313246804513898e3402288c513093a14426a3c7b50e230a8439087108e0f1e4c3834d458afe19c430e4d438c3a186c13384569a8305ac0be4d3f9a62348403c4d3d8096348a69dc257038134e6351868f8d1e1cb46984d37880a17aa69ac0130a7534ce2ba8d3185ea0c7233bc6770ba134be25583d09a5b067409b825d00e234ae0e08d2999461a8a693c4eb07a1349636a87990d49347e68e8d1f00e9348e17a831d00ea34863968d1f8f2e1a8a2f3c53b0c9a179c25b4d1d85ea067436e872d0382183418f4d1b8f561c2a68cc47b0d19345e16c82f09a2b1e843c8c63d0d371a6c3c84d138586194a688c2f30609343e3cb872c9a1b129425a83b492bb2a94508818b12b906c60cd81b09a17268c4c1818b11c9194e32186529a0f018c6834d098c860b243294d0780d60f42682c2f30a860d0c1824d0387120ed2680c4eb0a1533fe11a8545005a06ca67ec6010cbd33ee2678309076933e632584f10c3219ea333c5fd0bf214ea244c6450c12199a1cec2cd0b62195a1cbc39709120e7264bc4c10b56325a330c4d50cc133de324865f0cc217942ac853a8d270024349869099eb32543aa46bd8f261af2679c5450361336e17e8cda99e3100c22c4cef88920ca2676c5830bca09943104ceb844a0ae2093c4cf076d034606881268cff192c33f4ce985f6068c020801c99cf100c25b4ce5899e12da671c7990d6933862b18041062d1ca63a9872899bf1e6436a4cdd8bca188266dc44b06be0ca236dc4490c411a6634c86da812b05bc04a4cd989920e241f683b499af06940e34cd581a20482669c0f901d20072079c0e501e60072668c5310c0505ee269817a999f133c2124ccd834a161c0e346b78ef21ada665c6490cc133263cc87248e931eac3a446eb8f3e1baa3a6c75f0e991d2e34d874a998f1d343af8708998b05ac26c8cc48edb1c943cc876c998b0b540be4cc38bea0b2432a4cc18b3a16e23bec77d0bb51ea638087930f411e0e2bf861c8efb1ea43d5877c8d3b1a743c14cb3859632ca65fcc950f3532f60d381a9057132963218ca499770b5c65346c18f3e1b0265cccaf05e11bfe3cf86fe996f0bfc18084b6996b16b41014cb3898a16b432b4cb18c860a142fa82f10ca632be3ce8716995b0a2414289349957260c47e89eb19530b440768c8e994f085c12f4ca5898a1952651c7970db932863da871f85e21a86350871e8ec71a3c3b1851c993b32743364c9f842632763d886f98f0a1be237ac7ab0de9326e068801c9933100c2134c978bb6195c3bf879d8f3e1e72363c7ab0d8d1b363af86cc992b1eac3d44c938f521eac38a46c5853a080a34fc69f0d89324616a84d902f705ac077817a991f05ac0bd408d811a0582646c38d079d) (ReplayFast.packedGroup 6 0xc2b48d309b5f00fc00e43bb9b5e000a09ac0471b6a0eec09a454985ea15a4025831f028e15226dac023028601da6a9cc030286354a6d9c433063d36be31b8c1a9b1730846c58c1a9b570bcc2a183069b530d6460e4d9d8c5a30aa6c7c6a91855362e0018d7f8c6637126bacc03004604fc03b4d538a920c72696c65b0b6d308e3568d530b252cd620b862718512cce6a986ac8a93000c19f85488d73106c6144135819a04d408940038d72000a3eac06916691dee09b80708e17103c25b45cb85fa01a422983288a97014c6ba4003984607a4001444786560c6a0a6c03f062e107c1eb40038e1630645e98049029a308c3bd806900ca30242238555183a009c0018c2b0ae634b2001c0031846155460e8349184215446128523183630243858c1904aa2fec024814d0af6112430d86651b7206742b7820d0b3207042a585ca888f0534611857b088e000a3bdcc1b17a6308c0a680030ef630a43148c2b0ae230841a4811118391dee0a680030656308c2bd831a8e17074461143d7871212da1e9c3d3094e0f5a0a6c6b902991abe3cb86ae8d73079c61146a982a636720a6cc1f0006308c0a68c21067a1aa20a6cc23029a1aa60f48bd2829b307c0018333183a10640a645c98b92152e37387130ef5053660f814d1832308c60d8d9300ae300c0a0854b0af230ac03c86918dba1e5c35180708a97307c6118003066630742aa8447865616521b8c4ed0a1d075e2798cb6829b308c0eb8c21029a012c22341d78006308c19e8446829b05342a58c2b1846000c0eb8bd306660dc460e457d8f561c2c150437186e2306a2a5cc230afa000c195844d04ce18842918594888f075c5e943bb8d761de43544371882e36ca0a6cc2303ae05320e3c4cf077505366048c1b00062f4c1998d930276307403886a50f321ad420c8417180630a40668d8a8007308c0e3800303ce01a402f806b17a6010c60c8c1b181204ec12a8d2b0ae630ac0888c1d004e01dc35286ab0f321d4c39286e51b1e30a461685530bca36fa088c57b0299000e61181c703ce000a039c5e50c3501366138db70c3d000e0f48c1b183e010c5e98dab022230840018c19009a30242238c20809b10cc6dd4003983e2f4c6d581111842019c604843300c62fec60d814900e6000c02686bb0ef21aa40004073983e2f4c6d581111842019c6048c1b0292010c03986ad0e261cd46d441119836010c08880671832364c0a28d808223364c60d804318120dc40888c1886e304ec6e441119836302409d8d9305ea010c03986a502221e64392854b1b69044617a80430d4a1ab435187990e261e5c39286910e6a1ae46bf8c2b02220dc460e83070a2a34c2088cc03019a018c5fd857d00861f5459980090bca070c3108923085e02b40884dab983e010c6d5806718322f4c0968dae9b770bd46dd4dab9b56307a6e4c0771a522fd26d5cdab02bd36ee2ba8dc917e936ae0218c1b181204b45e98d9300ee1aac3a986e51b762fd612a8dbc893f015c5fa8dbc885b35ec05944298852127c216443180ae10c25facdab0dcd2cce6018c1b1852092c11c8934838f071c5e981e9184504be0978c0291cb300c5fa8b3302e635744724dc98e5a0c7a6e1c4ad094e11526d9c629185136b63cb86b89b4f09540e043b185f600ec1d8454b8832106c2a58c1c9b3b11341328010886310c439680789b2b012c6c0cdad00ed347e1c483d480f3067403c4cef885e187a59ac57b05fa0d946bc472d9b3a1cca1d8c3b1062d0ebe1d783a3096d05362aa814c8ae30bf42bc836519dd145e2b68d30838f308c28b81c68a97152c61445499a42000228cc04b0861145e29e85190a2a145c2a48c210ae230ac3968c1900922cd435587530dca370a396c571185614f428b85491b6630822b8c5150a7a145c2a48c210a32074460c8049166a1a9435587990ea61c9437281c104a2079c6d38c1b08a634ac60445498af6151e1b285948a2f145460f85170af215c43964517983e145c2a4872c8a2f307c2a385491842145c60e82fb009614f468f8075003e36041d88d95062d347e28a8d388a2f012c013854b00ea145c61445498a2a15c22a3c53d184a152460e8d1f0a8d370e0e082571b8536ce0ea862f1835347e2bd814c8a8f145460f804b0a8e15f42bc8c1918561cb46c98d1e8a8f012c6128549183a151c6148417184214c435687130e6a10c461585178bca145a298c1470001145e28b85150d5a1aac38987530e6a1b9418f8db3085e10cc2988c189b8f1e643b2851c9a33196c68c4dc5882e30a269dc13f180501ee0ce804900f315cc69d400180f2000403d414d86b61652068c14d01a1370e0f38c1a947715d469e45318c42099c60441c79846071c2988c2103a230640248b350d4a1e643928a3b06b6370460e4a3b8af6370451d8c1c9b830bcc31a4b358af60bf459a8b3300f201d409e8143003e009c6c08c09180630741ad8555062e0ca4201841f0746114425b4dbf833a15ec0e0856f184e19c42ca83210c35369e2bd82fd065218841ad85e5183a30a466bc0271b1d18d601383068a6315ec17e83650652112c2248c091856011c6d386ab0ea61b942988c19033a15cc12e81c08a6315ec17e836506521124615853103aa306a298c62918520c6e2a98594838f308c60f86351846012c6c980750d561d4c3728cd704a2)) (q (ReplayFast.packedGroup 6 0x1ce63c987388e031e4c380470d8f3e1c3234ac79f0d29033e3cf80ce8e7f1e7c39f459b8f56166a24dc7ab09351c0e3d587028e1f1e2c3a346d18f161b4210ec7990439166e3ba859a8e1b1ddc2cd451d8ed2147237ec7670a39126e3a7849a8d671d4424d42a18e1e0a8234ac70d0541087637e821c819f1acc06740098d2a002234bc69700111dce0b58d5c8a2f014428b472588de35ba373c0571b79146619e85188d77068c6af46b58c9a34da354c0571a6519f62768d648cc3192433045eb80d2336a06ac16d01a907de32685ea834f069c0fb46798c9619e233dc64b0cf5198e325867c82ef05ac0bb417982d605e20bfc16b02fd06e60d181b88cbf192432f432985fa0ca2113c1a9044d197632486628b970b3c652431785f60c5a2a4c5830b9505461758cf8826b01ac666411385f63382026c3a9062d000e0018c1f0226015c09a8c18800701340018151184204bc615862d1b3d0eee32e868882a3054400186370c5618c460d8c2b1852114c676415182a2306c0268c090006152402a83bb183d128625083d48a93044c02681511836000c1ddc3bb0d5230821ddc3bb02a301340e985490006306c0a88c091832306c001805302260134354c12f1b3909c60178daa825f0d9c17e844904e1044e0018c1f025e044c19d83311842307420b8c290c66189c6c78c1a82271ad40898003183e15a41408135183236346de412f8226302409786bb0d52308235dc04d000618dc6cf46b9893a12841e843b18ab60ec2089c0030226308431b86b58a92306a089c1130d5301343548d9e8d571c4c37346a9800618cc35c468f8302181e04780b08b2f0e241db41138a92044a2c7c57f1b7d15260f2804c838315a434741138226181a0a8c6371841044e60d8003183e044c1988d7f1839044e60d8003183e15a40898c09026a30640ce862d185636340e08251089a01340a88010826b073c0264113809a044c09a8bfb0302022c47e4135809a022c09a43059b2e164a09ac04d017a2392089c087009903461c483ce809b2f4c00180d106560d2c19f8353183a307c61082fb009a010c0248047183230242c38d78809b2f4c00180d1069630741a98c2108322f4c00180d10696307417d835318420cfc60f832b009a112c03483290b060c12026cbd31806008c09a800301a20d4c610833f183e30240668131009a10bc2248c2b0b2e044c35d87790dc635dc6dc404d97a60344001834b183a0d4c610833f183e0cac2c7804d060b2cd4615404d85f6160c194806500d62fec60c8691033a07040df8251041a013209ac0d117a6000c1a58c1d06a6362a068cbd30d52306402486a918321524068830518422f4c21780030c5618c46158c29185a114c2f28c09026a300c6c18421183a150c0138d9b184a156432d86028d5307343544135827a179400180231b6a04d406686a50d5a09443cc87131a8a1c9435a8773184e159c6d58c1d0d56309429f85d30b251aae32d8d59045203722a4c0d1085e0c146108bd30006152460f40d18d520c146108bd3000618ac3188c2b185230b42f286dd183215ac02486ab1812099466e8d450b06309c60f8db105ea2fec03080d11aa51aae001862b185618c461486dd1832012409e86ab1b6a01dc601802708423072355c0030dba30642b586ad0d561c4c3a987350dca35dc1288cdd0b06307c3b2c2f51b651b762c2826319b91aa61828607877630822f0cd3f0c35104620f84108b2f09746dc430580062f4c182842f0d521124615844b181218b460d81cd1832361412e86dd0dc61e5c3bc86a30d7604dc6c4430597a6346418280491b710c161828bd30006165c61586271852106c6ba4597860a1aa42f08c0900d234645e982651a76364a182c6a90bc230240348d1917a6000c35286ad0d56368c3cc87130ea630643b287250ee61b940ce856b038209440688c030046364461580030c0e189c6168c29060a105c60e430580060bcc2a183050a3a164c1c885970b4a30942ac8d2c9b23000c2c185cb19ba0d646148c1d0a820c1e17983068bc32f4c2f081371b25178635482fd00061a9435686ab0f321c4c3a987650ee61b946d18c19033a15ac6c281bf1aee30ac128858319ba187c3108c290bc215042c98db7184e08342e18bfb1b2201941798da90651368e35287990e4a1aa417e8bd3000601ac2c3832906b2307431ac2f30a8618d268cc003183636745e98d190092011c60c8d4b1811346668c8bd3028a364e6c98bd29a332f4c0018d190092011c60c8c091a96367268cc6a900061aac3a986e51a3236742c180031b4637141288267184e30642b38da7833a070268cc6a91a32302268ec19d0ad6369a68cc6ab0ea61b9435687130ee60bf400186330c5a30a46158c2d0b06368c6e28251184e35dc2b38c1900d60ca41ac8c1d0a86164c2e98d1918490c7617a8251063a36f2354cc1f1b761aa46158bd30096000c2b486271852073460c8d1d0f2e1a8c6e4813f0836300a6dcc1cd18311aa660f8db90d5236ea69dc0d11a7536c60ce8517041a36c26dccc1f18122f4c09b8db89b9300045e9431d8dce1c4c18e4db997a6012c6dc87130d5a364a6e2c0030c6630a461685e51b7f19c430d4d939b2601da6ddcc1b17a6012c6dc87130d5a0514000431d8e6a0c726a5c067034a099c6a54da3800618cc6d14db98e6a) (q (ReplayFast.packedGroup 6 0x30bc20c85eb191200946028c13047604c4066805180a206ca1f4cd7d000108c60168bf1046201146794231846205346408cb3185e15141f48c850ace00b45f8870b00ed08c60a68c81196630bc2a28c850ace08c4670870b9afa1dc42c985d5018e31d2118c70b18d600b45f880470092304c61b81450462310a670c3e9005a01d45f84cb387d200b45f880bf17fe011403a80bf19662ffa66ec421191132ce0168bf1008a05346408c850d46328c0e48c37185b083453543e98e1631ac0168bf1004e31740128c2f0ac61a441f48c748d230d5c34843e9829a32040168bf1004a30bc0138c5d004630142108c890a821c2c6358c850ace17542c9876f0e1e0f9c1f4839102260d6427e8c7c8e1732140a68c810ace00b45f88319009634f400f8027004631746028cb318ea175460c870b0a8230b41c04cbb826201da659c14d190200b45f88025004e008c6178c5d180a158c348836b04c310841304c198ace30623c9c55506da1a4601d804c8adb009c69e4451805a2fc41a78345197631f2227c2371a0905366428ced0d222fdc0ee81e703a230bc6218c370ade0534227879317fd113e195802d17e2113c63580650eee0f042178c75068a0d3c62e8c7d08321f546598c04889f00b45f8802119da0cf41998c7d18ba10646028235028201c43528cdf03661534614414d990a074461b802d17e21a445fb802119da053463a83c517fe0f046358c850ade10760168d2317e10f162b7802119b9053664281d1186e15bc0f38c4303ba30bc0168bf10d222fdc0108ced176e2ecc2b68ce119f201d46958bff18d61a9460980651992337c3bb8cfd08a2113c1e28c5d096e15540a68c05046a06cc2a6841d191134162a681b28adb0cac0168bf10d222fdc0108ced190a01d43528cc919fa15b462e4cfd8a9e2f4a2b6c35b18d615b467cc0211a7933366668c6a99db00b45f880490daf074461b46b7828e31f2348c1e7188633b464281d1186e15bc0168bf10092077461780250d6e1a440df820d17fe0f0463586d71b011e7e3cf86a28d2300b45f880250d211b5e0168bf10dae0ccc01d8c5c8d6f32140168bf118ea07740f381d1185e310c61b80250ade33e41a28339069e31746358c7d08321f546028c130282033411a8c9901ba1adc3714cf9990a074461b802d17e20774617802519c233ce05f8bfe99db00b40a28bf099c315bc0248cdd841a01d469481be99b72cd403b4ccd87822ffa59acb350d4932961ad83168daf00b45f8832b06720ccc36b4305860a34c264cc05304aa369a64bc54118ba30a620b8c88984303d464c426184c231f24a0c4031a991eae018854f060e08d4395869903651b5e63a8c5d0aaa013236ac40701a904e62bb859480a31b5c35b80dc805f351c334402d992e00b46108c7c805b0794621802f00a230140f481db190230bc67f8545005a1b643948c29060e3172017c0c117fe013c0288c05027231d436a81e518861eac62e802f03b630bc2a7823503661b4c65181e9190215ac68e8331037e304c635820d0bd6160464247ab8daa07946218c2919491b5609c8c7501822ffc0278051180a31f40f48c81067615ac63581e503b6310c6178cff0da6328c0df820d077e321209cc13918fa0d34652413983d207946408c43068630a462e4051984231f406481e918ea32040288343197501460288c6b00be308463e836703ca310c0e78c3703d232040648c7501822ffc3d58c8511ca112c60981391281014664b857501822ffc0648c75018a2fdc02881e903ca076c6408c43185e0cdc2a280290da9330e66f827b036532ee20c8c5c996b07446404c2183d207946108c80928303fc0e781e5010e022c61b826f188609544a04cb38a96304a652c1e91901325e0e78c36985b106c6444c2b8c6e31f2614c4170c663222613c0ed05a2135c6474c258da606ca610c63718853026018830684c318c4644423184c204d20d8c6a50d46337c65181b3036206fc6d382c5046207bc16f86950edb1c1412f4731809236d2385c569066e34c43988d0f0e1e1dac60444158eda00aa099c4150e15043e0668133021d1d9602a8764816f1bbc15040b5844a1ad2002c0b7000a02d260fc4ab096a0f4260ec093034d306e17582b88e4f014c68e43e58e4e1c3c27e83e4983334c42ea83048f3f343c354402b80561e7a2f2c5e50b1d1cb66d3872d063d30261f38593072214f418b40738af201ca601cda1063d2fee253850a97eb156c2cb4bd3872634423b6c76d11d52cd6664830694d715ac0df48eb8a86164a472c58106511eae2ea820d14d51e7e1c98d048f33027c00e4797899a05e23c9c08f041a02ce0598d7b037d1e2e27585be8f0b253c481818711d51de62c383288eef15ec19440ad815a1a4a0a6c2fb02991dd62c28d428ed3190c64b45e18afe17823b3c2cd1969013617d804c8ebf015c5fa475d833633ca1cec64307391d4e3248cfc8913138c24446598c8619620d9c19b036505d60b281748ea309dc65d418382ce060a0dec19d03790c7e17a831e837f06740df46698c8a19a2337c6450cdd19ae322866a8e9f190c65947478c86330a32ac6430ca9195e32186568cdb19143364271868e09c2359c75f0d651d0e3af875c8e271d7c3a146978e261a5a356c7130d5900263a980088e671d4c39947418f0a1d0239dc7850e75) (ReplayFast.packedGroup 6 0x5362a9855518b5037e0308c9a805b037c0a6802d17e22edc5d983cd078e082c013802318ba1044602420b84c2053406f83cb18d600b45f883c318ea0ce4105807484c3053406f83cb18d600b45f883c318ea0ce413086a31a1e1aa436b439f8aea06fa105c14d01be00b41058bf084c3037c0a6802d17e20984105c04b0415098606f814d04c2082a113c0d3044d09860168bf1073e009c62e8023180a320420c8260873f00b45f88c81067e15a420e42a188260ae211cc545004a1a943518cdf19461d740d98a6b058a07bc2b5804914d6369c10b82df0463084c37c82a084170f2c635410f885e094439640df805a2fc40878bff008a037c62e802700ea1a94664830701be31742a78543185e0774640410f829a00b45f880df18ba0ccc6358345073d037e06f810f083231f20dec545004a15ac02286a50d46337c651875d036629ac6d38217058a082410581738afa1ba4101410f821e2fdc06f817319021e4c63a8451037a00b42988bf0837b06f40b98c80837b1a8c687810f17ee037c01f8231186e05345db8bb30aaa1e4c63a84510d5231ac65283a3079210420b9c0df0c623372087c0df021e32042108c8902e618c463e41738832037a087c02d17e2008406f8231186e106463e810f18d615d419e8d3c821f155406f803f194a0e2406f8555007e107c652814d012e0efc1db40df846230dc0168bf117fe01146028023074a310c0a080710d4a02b46648c1301be14542ba856b18d632043ea8c7d021e044462e410f804617aa06fcbff005a2fc40228c0500460e94621814100e21a94671810f190206f462e80df18ea0d1411c40df829a15dc0168bf10282008c0638bf702e6037c6448447047307743d58c2e81bf08e406f41bd980a00b45f8802317fe0e946218045028201c40878c810aaa05342bb86a31a1e1112087c3a51886043c1de8c5c821f0e94621802d17e230140118bff008a0504038834b0b4102b63518dad19461a940ce8c9904aa033428d81bd015a043a1dec6330c6e325c64443a5805a2fc4602802303ce32041188c37074a31f41a987310d4a337c5ff80450d46328c2b58da704a209d45d88bb503b230bc2a281b3036208a407f815b05250e960f38c81005a2fc40118bff008a0ef403a86a51992338c1d280cd026236ac62e8c290ace08ec6114567805a2fc401180dc874b2ffc0f38c81005a2fc40118045046230dc1de80750ad6159c635814d0d4a33246098069089623941ac83a48e17331c21d46b786560c1a348cd2503651a3e2a78c088bd70d2418344458b2a00b45f8804506b60cac22243bd805a2fc419f83bd18d516862a18b348acf008c69e43bd829a00b41de8bf08a2f2cd403a442d8ad20cfc0128545085910560d382b8882716840d34231996a05345ff802d17e208c42098351067e31d41df8c6a882700b45f88045039230bc0128074878b009c03b42318462072461743bd86a20e7e1df8c74846300b45f880250d4a337c0e68c43089e322467f8c05083630aa0a6c3c5186e05345ff8517039a310a0a6c413029a320464283bd073e30bc2a285670462164c2ea8c750d1e32ca209cc85029a32041de839f185e08c42a285670b26175463a802d17e201140258ccc8463104c60983bd04622fdc642814d1902159c0168bf10ee235f42218bff00c210540168bf104622fdc1de87711afa1a421e2c02d17e2321402483bd04622fdc1e28bff029a32041cf8c2f0a8a11040618c748a2f0534640839f185e15142098c13077a08c45fb8c85005a2fc4022844308821a8c63a8d0f0a2e31ac31b85870bd631f2221c021008a01d21cfc3bd005a2fc41188bf70042053464086b70d4a33241cf83a59b5631721cfcc85029a320438585d518ea1dec63e8c8b0a0e104c6098bb717660dac08983a5073e105c2218c890c66120c0a98c428e171dec63e86b71afa1dc4385477b829a1dec64046b78826304c1de823117ee32140a68c810ace00b45f88cb300861056024804b186e00046358ce118ea175420a8c5d0d6e112c1ac877899c3161c0168bf10bd61ada659c3bd005a2fc41188bf70d23008403a4413877a00b45f8823117ee00840238d87005a2fc402383bd04622fdc642814d19021a94664869118ea1104015854118ba32242098c430c6e325e20b8c7c8827104c611c1d9185d1dee31b81d918851c2e1de8c85029a32042b3859311d6325a348c413185e00b45f88047077a08c45fb8c850d1e2ffc1e281c9186d1a3e3518d0f077a32140a68c810ace0f04222cd3118d5104e0168bf1008e0ef41188bf7190a053464085670a8a110463a841318d634e41de802d17e208c45fb80470042361a220c0210ace1754216cc2300e9104e0168bf1008e0ef41188bf7004201d435186af07821a3c5ff43bd88260ef4609441384622fdc0a68c81005a2fc41a88c75067e31ac1a98c7d190a17ac2c383c1186e2ffc024820d011e10b461643bd84622fdc0168bf10042011c3bd802d17e20534640834b18ba0d4c63e833f18d60d4463a8bb717661a8c65184450d22104c1de8440888b05346408c8500d601942224691805a2fc40a68c81067e31ac1a88c75065632143bc83c1088b30dc6168bfe8883111422084b684630534640802d17e208c41958351067e0d4c1a58c7518d631f462e83a90d22044c29e851f0abe)))) (q (q (ReplayFast.packedGroup 6 0x5bc5348ce9153d03f60b6816b007a08fc0ab80fc953f00840138afc950f290c4c88189138d29ee66885b894d300940108afa8bf700f42fd442d809610b252ec04900e927ae025831e92c30524000495f864202ba4aec16d0896048a4acc55b06d60e9e1d3831692af012c0a48076905f20bc0c38894926b0f045814923808e04c403845c9966601d20dfc5c9037d1d4e26882d30ea524466628037149517fe2018471084917ee1218d24840f17ec2ff853a8403081c14c82008d8b11cc68545a189be1384505457798a62f9c1998c62873b063c3e140af8aee1b142d08a8714d213343d580af0aee1b140c58911057e0b6c2d08a8714d213341fa872512b213941ce895f05aa1a0420f8961195a1824663439d8d8a02bc0c58577150e29a42d082db122225744ab839d057e248c07d8cb11269248e2bb86c5015e062c48885a1150e29a416d895d12ae27243d186ef073a1e5c04b8d371245257615f84cd07f6029c66282610f2e257c16889351962168c0e383b708322fea445c0bb064e0f4a1cec5770d8a02bc0c589110b5e257207cc2d1012e0982074c64317a102be2bb85a10d8a2a1c5348a3d015e2a7c26683fb014e1e5c1ce894904c20b4453d82870e4a2a84082824f07f61c9455084e5014e1e5c07c80e904c20b4453d8cc5154e17d406b82ab0576222c443816b0a0204cc552838b0ca600743cd87a10d8e1c0411e807f053634121cec50f0a22129c20c83b4815f1b142bb8a8714d2168426687ab0d8a15dc2d08a8714d2133412785770b421b145438a69147a02bc4ae86851552141c6628097149616bc27382e901f61c9453d8aa1058a182433587ad0dd63332057c39113d61b142bb8a3d0b422a1c53484cd15921a04290895d18261a0455385b1129229ec2fa828718820a4c128824f0d022a9c2d88c4109820e743d186ef0f421a6c3cd86f5059a1174283864118e616342ea81e5039a29745f78c3505ca07bc10980af141a110c6948da695931b142bb8a8714d230ac2d0465f85aa197a4f5c9eb0d8a15dc2d08a8714d2133460949eb947a29ec16285770b422b240538c9b0bda2a7c55389eb0f461bbc2d88097199b283452e4c9b8d8a15dc2d08a8714d22b2e2668ac714952b262bb86c50b422a1c53484cd0f2e2b1e20d824e950f06340c7894894d32a8c0c5895a8aef1b143bd857693b713644ed4a4b89b233322bbcd1d031e292c2bb8a69150e2b246628acb057e0b6c64d4a699a66292c56480a7158e16bc04b82bf0982195c3d186ef14d234de15f8a0c9a6732445654a8782ee2a1a68ec5771a3a2a7c696c0a71a41348e1f78d02954b16b45524d1d8aee28f468e85b11a4534962b081b899db13646764d1d8aee3474691cc91154d347655184bb147a15dc68e8aa507c20e743d187410732025c690c0ef0ee505de16881769a3b2a8c2708a3d0aee05ac1c2817b09a60aac4a08aa108c234641f08aa49a3312ec307839c9a23025c0654bd197a2195a685c0ef084934160c18cf98156032a679c4cd195133b60768ccc99c3029c6624cdd899613b4340850e999b0b546474cc785e2324c3354cb9899a1d7265ac1570f2d32ce04b80d70f2d32ae0538178993716b46584c978b6232c2645c4bd0e8d32260f785af013a080a642c4cb0f5532061fa872498fb171c63ac2e909ce19b2286c4ed0a1931ae115857c98bb021c065417781da05da2f5c3e10bd514ae2958d3e98b7130432b4c43899a093a2f4c1ef02e5089e2f48226986f18f420e866a985f15f437481fe985713343d546fb8d9a1bea362c6c513fd0f2626383c898530e6424784fe9847171c3344c0b8ac2157432e4a13812e28360f7820293d716c4260865893b70b5466549c989820e724c1c38907651b164f58a0f032a260c4ed812d1392134c077817b195605e416a8097014e284c50684bd0e8e16c43d186ef057e1b146584a1585e2284614d823c93d7131c3ae89db8b4223f40cb8a0f13d6284c47e84cd05aa0a2466280a7141a025c64789c9057e302c3408a11142a16bc16e82f10e2e1bac10181ef13b5302e605865e89d313a42874c0b8836031c28849eb8b4223f40cb8a0f1392133415f8a11051216b460586530bea27ac609c2d1083d302e15f87a10f461e9c38086ef0d420bc414e829b0406025c130879705a2035c4f585f5047902561c7809494d7138c5354c0985ba19aa602c3fb1a912ffe2e38768879b137c1e64bf787f613242854bf18b8e19b204ac0b901292f56288850b09da1a125e8c6b30f492f3e65c8654976f055c12743bd85e232bc32b4395877a0e525dac4c7049d2ec627686810a191c1e17084e5021a18340c1825f0e0e1b2a2afc55f062d29ae304866a8aef15dc4d1818f1361239620184568f570fd46b447a988ba18f23becbfb076d1dee263875d88fa093a398c5c70bd51cb627583f5098e143a36bc3fb0b2d183e3d2874309fd17ae3be866c8b43342c2d08191030e23f22d0c949030a27fa2bbc189030e2a8a2b3c5ad0e9e114639081fe888f1be410844458f5208f220fc0fb191d107634d87ae8827183c33543cd85c6182c33543c989d211bc28643c78e9a1eca1dec7130f490e962fa83a38f421a6c3204261899a350202ac2610746015c02a8bce874709845ea805317a1098602380490096302a105c049067a15d403b8d21063d) (q (ReplayFast.packedGroup 6 0xcc576804b003e01d6195807480b3014400580330632013422e81dd06fd01460268b7300160cac0158b9500a22e941bb837306c22bb45ce8b85004e012c0f08b590396052403b879f168d0146005802b172a01645768375173a077c0284059809a2dcc2a181a300160cac0158b9502da05bc0138059170a0bf41af801d173a010c0348b2b027a336a02cc56900b1017668780dc80b301345b9800b065615b2026c02b172a05ac0b7804d15fe0ea401d80a8809b00ac5ca800b06de2bb41b58b9d00b22c4c0a1804d166e05bc0b68ce900420d5c5c2804b06da2e942b4832b00ee1a8c6518d0f13d61d942178b2b00ce2d1c373825103b20584008405980562e54005836b173a0db45d2863108422eba026c02b172a002c1b78aed00420db45d2836b173a01343188bae809b013434940518c6e2d62026c02b172a002c1b78aed06da2e942a28357170a012c2b4836b173a0cac56d81631b6a1a8c31886370c56343c5d78b59176627ac3b2842f03621b745a3400b80562e5402e80ad16e602bc0058b0300ca01640308b8515da2cac19f833d174a2e743c98419082e2bfc5898baf03ba00840668131166e153411d8050801702bc0568b7300ba010c0158b9500162cac02d806915da2e1419f833d174a2e743c9841915fe00840ee81e70109002e0568b7300ba002c0158b95016601fc576802500422cdc57f8563009901fe03f805c816700ac5ca80c700ba010c03f8aed026e01c435186af0302181c57f40ad815e01740058015055e0acc0598aed06960ccc1a48ba5170a2e742bd80ad00d2079c18d8b5904d22ebc31485951766148c36d40b3805603245ca405d817a02cc5d2802b172a05b40b780c901862bb45818157015e011419f834b06a62e145b98b9d19d22cdc2a280fd007e2c4c09f80710d4a337c0d9823b00b903f617e816d02de007429383ef062d02ce05e80b281bb0ccc69840bd8056031c5ca40b380562e5457f80bd170a0f041df8b03175a023c0f48aed008a07440598b46817b02bc0e88b4700ae07a45768157067a0ccc5ce8b730832079c0b7816d19d2021659b8b1316b2050403886a519be113c02ec417175d00ae0158aff018a00ac57f808500760bec06e8b0300ba2cdc56d816315da009402280fd015a2d1c1b48075037a04445d240ad82da05bc0d2806b0039021602e8b3716e6153c01880dd160600ac57f80c515da0d14022851680bb00ac57f816d02de068c01c805d168e02140568ce9003a2dcc17e8b85021602f457680271475042e0158aff02de00e41ed84b502da02b40d1801d05fa34ba056c0ad01fb0f6c25a84ab07a2037601580bf15fd02b6034805f15da010c595808500ba2d1c0ee8ba50ad634ac0ec8b58810b01745a3808500860374576833906a20d141a78b6f170a2e945b98b9d1656019420c8b031626008c0f08923015a2d6206ec08500be2e1419b81e3174902160158aff0072068c0b6816f19d203f400e405d82da05bc04280dd15da01740a68ce901fb0bf45b9832d17090376042816d02de0ce41a28b8516e601ac674408587b612d42558d0700562bfc01c81a307b612d40b684ab02de007417e83d100562bfc0b7803907b605b467481a3003a0bf405e80af03960df2015c239072600ac0e48b46805708e401581dd174900ae11f8aed0042012403a86a31a1e328c3528ce3199206ec11c808516060f6c25a84a5012e0edc0b682a902de162c2b5802b1b4e2dcc674811300ca01845c28381165610cc18f80fd082e11fc086810702162c4c5d7865d120e17d406e4239847e2bb4010808515b6058c59b835b174a0d442a28367168e0124220823900e90d9e59b823f15da0d6c5d28351010a2c0c0b6816f034a018c0e68b59028a00043528cc919be00ac67f8b7316260bec6d7435b86b607445a3435b966e0d9c5b9835b072708fc1b4c51515d90d6e11f8aed0092008403a86a31a1e02bc1ad86a917090d9e11f8aed00420d1467e872b03a21ab452e8b46847f02140608b02829b05b40b7823e810b02141ed84b5094a025c1db814d15da12ac05583d108862dcc1c9832b06d20d9c5d28b9d07ca00aa042c3db096a129404b83b7029a2bb425580ab07a2110c5b9839300be0bf40b6816f010a22a40f483431749110e02f8035153e0d742938316829b146c5ac814d004214540e481d108862cdc5d286a51992337c67e844f19fe2dcc5d7869388422c4a28dc1cd029b14542218d290299145619c8351068a2e145d2811116e505360478045168e02cc5d685151656067401084430d4a1a8c6648cdf1a1e1aa45c2895f1b4e35dc28d8ba50d2603340f38b1316b205340ee8b36829b0f6c25a84a5012e0edc67e844f16e6053401f8ca492bf094412e802d1b322eea28acb47004201145b784430d4a1a8c6648d0f0d522e1428a8ca31b4e09444af45158a2a15ac2b98ba5176615241ad8bd316e52dbe19c8351069e2e145d287d51739257e3518d0f02da1aa45c2806912be04aa059c20d0ade02ca5b3c18914012cce2c1832895fb14fc2c94afb898a0b3c32b4ac98f9e061440e455b8dde1c6a219cb4716562e145ac8b950aea0ce4695420b827a10cc10543a78ab600d41b783a695530cdc1a18b66954b0bf41e74a9f82da05bc17d803500390216042801c94d30cb45b7423f834600cc00e415782da) (ReplayFast.packedGroup 6 0xafc161885e986b0f7468c410b814e042a616c18d0f9d308e23580ae902720a440989c91079306624884930af9304e2308a0298131394086818290b30f7c42c4c0385ba3284535422d845a28325fdc2d909ce191415e81ef029a1eb43da86eb17021a84554822b05e12fd616e82db1459297652e874692bf257c3d8422d845a1ba25f8c14d197e0dba5f7c2330c812f4e65f865697a3085c5c04bbb8aa233025d9c591015d2ec62b0860286b7134c1ad455d839606e42ae83b28543005c11182a0975f08fc1494b3789a6109253ccb3714f12eb60b2816713112e96151817a94f729ec63c4b9d995e345a57fc41d0c7d29a631685d88e2308fc49c46bf95fe29a462240b782ca1afc05b817483f30b140fc823704561c425cac09719892df62d68b7c847b0af411e4b918b5a078a2b7c56b0ade17625c2c2c30cad179e2c185e6970307bc162869496fb17d43294659859219625b9c79d0ca62d663758695046607fa534ccc10b3a2d62219c43315a2294c2d78ad2886729a42d5843294d329a4528408d88fe02325b7c2eb09e61b0c2e6867e8d8713cc29d83770b9e19fa35ac6b50d8629fa35ac28504f62a4a250c22504d5127624e84a085670acc35a4b6b85920dba595c29f042a2caa5acc51f0ba12d1e2b58da6966f0a14143894e8d6f0bac35b45f78be217dc28e4b358af614ea53cca7f051224e2361c27f14f108b664a814c816f08d411680b703f91afe16286bf0d8615f43778b128f231e841438790965709ac0dd821096270a7c11581fc8e231c443d3865294f7156453d4b0389e6047430c8cf095ff171c6234afd8aa6180a253c4a707692bb601c803704892b6e345875295530afc0ff4085810a0932552cc9518112a7e2a281b28b3f0afc101459b8dd6080a1ecc59f07b106d60da859a8daf2a7c28b86d6953f145c5494a698b622b3a52ec4870875296e181839a947711c420189eb8612333a4afc69d0bb125761c6894092af1c8432949438aba16e2211c40308e2133c18484228a5314a42dc4935899e339a1bac38906e9109e201842b084e11c41d843c7878e10da205c40b096d145630085149247181431c414385ce1bd40a148c78b8e0b9c64f814c91530b9c2e3821290b316442ef48098b0618723cfc5850c391e4e25784a30849081e2e682068483136452582410cb91de60248da68d070b7c341476589e6198c33d85cd06ed081e2e782068e630cc45ef4253843e09a2017c253005d1c3619086dd89de0f3a2bcc5790c391b6e1738a6a805f0b7c12b8209005d1b5e140894e8d8b138c0a6437f89a60dfa35dc4d70b2d195616186548d6f186433f469385820afc4c946838c16308a21fc319087d197e27985cf038a19fc2bc81ec8c8f156c69b41b1851a087c0d842478b46196c0ff81ab048d15b626882d30ad90e4e30083928c0f07d42e182128b3703c4122456d8c0219720a1c1430421159e2d681ef03fd153e27986628a9b11cc2018d6a8a4706ac122451b84fe267a07bc0e701ee007228bc28904fe250a1cfc4cf073d14561688d4e896b0b6416d89e08963025c69b422184fe27ea0fbc22103ed12ae34e871a8887215442c853a88832314463853a886716b45264429898213144d943778c2e0dda20fc4cf0765104e16c82d714b50f9626088ac875b148c28f862087530bfc55243a18b8219fa1cfc30907650e4e184847f08510dfe07d817e86ef184c29d437587d633ea1b9c6ef1a6d08fe168823e86df16ac62d436d85a2323a1b5c4ef07a90da6173873086cf0b3c2b340cd86620332056c33701590d8e2b58afc86c30cf44ab435f866e30620a6c2e717e101b61c4814c805701b4015435b88061b121abc04918590b8e323859a82d3191c38640cf82d2033a10ec1a1043906f627381bc82c70b8c0b1414f89d6053a183c4c90dad09c602b839e84cb01a44ae425b8692335a11fc4d3083d08e62658bb083c70b0c65840fd8aba03f20f0c4d90cbd077e03587788397010435d41bd85d219aa0d8c2d301ea1804124416389c6104a0abc4ed05d619ea0a7c38907da0f520a6cbf50769050e64a866d0cd2124c12d857c826f0b440bd411385ba1cc2085c4d71a8103f601c81b881bb0e841d684b6819b009c2a18cdb0ad2009c2a1846918060c1a05ec4cf07122502059c5070d0502b602b8c18810b0764124407f87d616fa03ac187155901b65548b7d06622daa00ac0151a6901760ca818f11b1016e0c488e280b30e04057405189560abc15984b103ee196c33d404d864601b2015c02b172100ce0198187031e2022019c7fb03122262018c8210fde0654419402b94d22e0200fc5510b75002e005802b172a00cc5768363170a0ddc5d2856906ea2e74195816d003e1c8c68787650c562cac5d9863700b62d64132814f0241007e005804d16e6007c59b854f00621ada019c04d16e6007c59b854f0062002c1958b3500662e14025804d16e6007c59b803100ea002a019c04d16e6007c59b803100160cac0158b9506be2e740198051028e01da028c01f166e002c0268b730a9e00c41958b34806700ac5ca80451269007e0268b7300160cac0158b9500a200cc01e8aed1626007c5c2835f06c22e745d2814304e21cac3568000803f01440198aed009a2dcc005802b172a012c02c8b9d06e62e942b4801f00ba1a8a00fc00b00a2))) (q (ReplayFast.packedGroup 6 0x192c226861e84170d8c1a986331a69033669f8457019a2e1c2e98b890afe3512066cd3f0ac60bec32784b3056e12a425181a30bce16043168bc30ba600b2013c05503b62b8c59e8027169e34fc0668b51041615ec2c08b6316ae2d7c2298d3f0b022d7c2bd8b5704921dac3b7877119461c3c6be835716020c145aa83530a610c1669f857b16ae158c0208359062e0f041c88b5306a20f9a124cd3f0af62d5c1f48248819b03340ee8b56819b009c5a78d3f03b62b8c59e8049067e03340e0824986c60c7a066c45716ba174c2eb8b5f16ca2d4c2bf8b630c92192c0598d42804f2cf40138b5103ba2d5c2a181db15c60ccc2ba8049060a076c57180cd16aa1924325845716ba175c5b280b316a5009e327864d03460bf40138b570aae2cd2013cb3d00aa076c571820b16c615cc17e834b049216045af802711d6114e2e9831f88ae2d72013c34b004e01242e442498c9e19340d1853b036e1162105c64d0c96114c03dc5830c3501560ed864d0562192c15a826903ba01545718b3d16ae2c84024856b04922d8c2a5820b169e01ec3b8831f1afa2d441e28583027a18942248b5480f7193432588eb08ae1e0c03d8b5c863f15ac024876b0ee2328c6878d7d0dce0c7c08383c48417076c57181dd16ae152c024864f09660adc25484a303460bec2b185e716a2070469f857f16be12a40d182fb0946193c25982b70ac6179c5a8804103b62b8c0ee8b570a9616241058b608b1315ac2a08631015a164c5aa8b530ba625645ae420b8952068c17d84a30c9e12cc15b85630bce2d442fd8b090046082c20b8b548a970d2c19f8b4f16a2160c69f424983b601545718b3d00922c840ee8b5705560ad46c286e51afa152c1a9834b16aa2d3c20c82490395152e3138b610bf62c240118cba88b31934324862717622d821f4c3531a722d5203dc5d316bd01560ee805507d211645a28b29009201ec09d86e51afa152c5b8802700e1152e0ee86290c5e2e9c20b8b9a88b318b402a44578c9e19244a143e983ba076c3168aea84ab193c32485d312862bba02ac1dd056a0ac413481db0c9a192c02a825510122bd212ac2fd0c9e12cc32682b70952128c32581a304aa2d1458e8b4b008e04ec2c185e71a7e18942b08b3f08922d241e28b4307d21a9212ac04904aa160c5d48b2f0e4e04ec3728d7d078a2de400083531742105c6a743c586960f1212ac04905fa193c326864b034634fc29d856104aa353c31284490c9a12a432584af0c3a116212ac2550c9a192c5948ba916e22e9c09d8625004e01dc22486a517360fa6664825a84ab1934325825517522dc4312834908922e6a12ac64d0c960d4c1a58b7916da1124312405583ba0ad4158826903b6193432583e91a7e01546ae8d591a66354c3128d3d085e095419f834b16d109560ed8add15cd015602a864d0c96095430e8af484ab152c12a84568a971934325861d165d095612a813b0a961d7c3938b828a97193432586e30dca35cc6be8d8900ee10bc013862516f1115e326864b1a8d0fa60ed805503ba0ad415882690c9615941f48b4515c22c745a08b4b067e115c3518d0f19de0c7a22bc13b067e00021f4c1db03ba115c2bf8ba915ea2cbc5c6833f0e4e04ec1f486e488af076c02a81dd056a0ac4134864b0b12152c12a8adf1652187c592833f0aca12a4257842f08ae0c7c3978cc90c662cb420b86351645152e2b281dd03b612a42578da70dc61b946b98d7d0e663524217845716222e0c5928ae70a9604ec5858d89069610645b44b1183b60c7c56e833f165234cc2a5841916212b760ed8aeb15be0cc42a58ae508322b726afcb7b06662bda6aecaf5171a0ccc5bc4d5995c22d041998b3e9aa7354c5748b7f06662db26a9cd5315ca0cf45b44d53865e0d2457345798c9a192c2bc4d4f8c662f223c2c05b0f0a35366a6818b030a26a26a6ca05032226226a5cb650c5a2f326a4c64b0c3d351e30e8b4a9a8b18b45c64d438c5a18ac5aa4d3f8c9e19340d182fb0ac614ea69ec5690ad62d0269dc6370c562d8a69cc4170c4e2d8269acb8b082e2dfa699cb8316e20ccc5754b778a8615045bb4ce587123392680c3f11a01195668a86549a630a146014d2f8b6a17f432e4d2b85d229aa694c64503de351c0a64d1d85d2060a685c60908790e4e07a8392819b012c0664361804a0d82604c2e1181110a625e8428992f0b3464b40e9858603a2683c44b19c534160c6882099ff2f6c1a18bea99fb065c3df4c2d831e30b2678c38f015133a627a8ce882c725fc0b1898e983727e40b18a0a8c27184c60d4ce9806620840ca87ee8493105c1244ce789de115a671c0690651335e2c3853a99a30b4c32e4ccd89b219721bfc2d106fd33061a58c5081ef03dc6474cad995a315c1998c68996332b45ed833117c132b619f834b1899329626a83b288ab352c22a4ca1834606940f64c9f8522326e07a808c855b0ab41264c79847e016a576caed01512a862358aa098e7273451285b1142d316e052801c9827304c0c4818f08c2269a609cc13032a11844c34c1b903a06243fb4b67822a0562309c18f032a1faa0c9cc6118da0cfc5f2405d80ba2d9c4d2405d831e06544c2405b80ba016c02e88fb0326260202ec19700b9016e0c6805a89430bac30984a084a7192c10f8c1a80c701840318252988f12f425d8a1c9883) (q (ReplayFast.packedGroup 6 0x8c31b8ba28047008459d8545025e2e3c0568bc50afe008a199cb9903d22eac19b834d171e2e8c0978d4a86630d14057431f899a05ac32580a7063b0de41c483ef09e60c062088d02815302a45438993030e273a121c00f0142316a0a9c00f01461e6203ac05d143201d44d94141932616bc4dd40a9815206240c78990815325e40ca89c6801f003c054815307ea090a054cce9047e0504292853702f60f9c05441c18d1a153a0a4c3e3063e05320a0c39d02a605040a48649063a05ac0e0833082930e740a984c70602052434287aa86630504199831c860305ac18e42ff89be053217ec31f07990bee1738d2884c71d1c230860e84170cdc1a88bd683af32fc4e441c988360912054c2fb060203bc1d44031859a00ae5e98c74803313cc2df400f801e10ac0e4801907b600ac26381488057098c296852505fa0bec18e84810b2a00ac057401983ae00c2007c42b0c96072422e82ff05f60eac1d9800f02a600c40b589db09a632dc26d8019014e0ee200cc3f1097a13fc3ab879d0842204c68c818f1099003e325852d0a4a0bf417d826309da10c418e84810b2a02bc00784c90a06082c6328c55066231ba007c00f0032112c28783fb015110c626584310552332a1d9c3ab0856072433a83b30a0a134434643b38c9632dc0b5800b0766082c3408030876705ac17f82fb0766141c01843ab8a6614942dc84530b760bfc17d845902a60eac1da80a719d10eae29985250b7216ec1d58cc500611166215845787da3372229c5330a4a09242dd444b8a6614942dc82ff05f632dc1dc800b0417082c46b88630b5e22f20ebc1d708550cce0f0841b1495075e0b5864b03ad0c7618e83330fdd10c62658148885714b429985d0849313542dc41c9839209221cec42b073a1f4a215c1971a091086448818f10510fc641e818f11450f1619f8bd883af134c0eb415382a622621d8c10b0789054e01883f10fbe03bc0a983b087e3062c419437f814e0dfa1f4c4f30d150d9e0f7836687cf0b5430143c58b76276a1d8c2fb06022cda0bfc2d502fd0ea6269842a82a7226422e852505fa14dc1808a4b06f2233445884c10762221413f823f10fe180c2fa86550c0a183430588c311a613c41d4815308b50ec6525823f11322334292853710fe180c14285f5051e0ea63468c4886f3135c655436387de32921afc2c3179d0d5e268842486670c7441081910f850cbe0f58baa863f33d427f431d863a1f4c0c287fa863b062c0c387ba8283050429685250b2a0fc42894305899613b4340850884c705ac26681488417082c45b85b110b9082e2d585ad10a5050610582fd05f605041f88249815e082e131831d041609240f48304863b09241a08347065e082c17e81e90192318a182c2fd05f60c14627834d18950c1619d833518a5092610582fb060a098c0f48248860b0bf417d8c4d065614b4292826318c20d0c2ca8c6884c703241054249849231441988c6c84930cdc1968c5684170bec17e8249041632b419e83530692313a12ac4f1096d0926292852d0656092417d82fd196216545f542498a4a14b419582fd04aa0cbc124425585f60bf4195852d0a4a2f5c5ed833b0b2a2f72124c3470b2a2f8a0e4c2fd05f60722121c4eb0751082e195852d0a4a16520eec34b0e61076e262839515f507261f9808b06f507062828501196d052632584ed196d043e023810e82830de4057410f804a04ec03b4033859a16b425e8656806300cc01840cd96ca18dc5d5407b8c9a192c2c282630c39015e3138bca8043072401040558c9e193417e8cd680430764010402d8c9a192c016404b8c9a192c404402d8b06112430d40278a860d2c6e0402180420774324864b0d0a2eaa011c57500ae1934325861b021e1872010c02700aa076c010802315c22b940ed802d15ce18dc574844b019a1934325807a805b15ac0ed83310c5a2bd4016863711d618cc574825515e62bdc22685e515e100b619880570381008e010802700aa1934324864b034618dc3168633005a15845d882430f26012c011814906963704391872b19461ab40a0844d0c3e186c12885650b061de45a0414196962c6402481410789052632784b3056e12a42518b7916d202ce17e85e68097150c29f845716e9008e19f804b00aa008401386370c5a18cc016864d0c922ec412180b3160e2cfc011814119b502ce19f804b0f2602142b4864b1a96113418e861e810b19243258684805b1934324864b16ee2e7c5e48bcb169211342c780490c362f042c18b8b06be02cc5cb4021804e00b41058085004218dc3198b9e804310840108637168500860a4833f00960c6469f858b03b609241c08d81067e008c0108b0f161a0ec42188b15163214fc2bf80ad162d09260a48249018e00820a4c14902822c3a042c41705560ad420c808484930cfc6ca40218042008c57c420b804e082c20b81db0c662bca105c1db0c6e2ba2016c56305f6076c013864f09660adc25484a3034600b457385e7019b18b457a402d819a00b422b8b86805b0334013856305f6193c25982b70952128c0d185e708ae18b401640cd804e0aac15a80cd0416106420b8085810a072a105c4a90ac6068c17d84a30c9e12cc15b85e70c5a34ec5d040cd804e033469f856500aa2d04024862d171a082c3b58771194635f46d3825104922dfc1a989608493) (ReplayFast.packedGroup 6 0x7761a181dc8823135469743f189ce3472106c1c5134107ee1628b5883f307ec0fc40b7859602da017c20d005d0f9e14d8b2a879b059c5fd42a182da0a8203dc2d100f50f061628b7c80f30bac03c43bf852e2c4a1dcc2cd0acd06d614881b480bf0bac02f43b387de02f460f816f02da0c9c121801d062a34321b5c38907de0daa1d8c40308e204f2097c681025d0ebe3f98869032a037c43643ab88fa0cca090c4ef0026006c190870d095a116c6b8847902410cce1998ac90fed0ea629a852707610906120817b052508f613b821704790e9e44d88690b8e22921cec2b10fed0dde4af8c7481bb33642758c05081a0372138c28904fe1f32125c28504fe21c206fcc8105620ccc138824b09da037c1bb838d88fa355a1bbc507030e14d42978527106a20ac1fe83fb0b2a02bc2db882508ca16442d58c7a81bf061c27685350a5e149c41a80df0b6e20942d5837707fa1654057859119050dde2888c7709020d861ef80ae86970b6c16c881486670ac40c881870f7d09c613882b0865f11f4602425787f6095a125c2b1065e092c138c1871071092e199824b030e20aa125c2dd032229ac3d6879d0b96061c3df85ed034609c407a828d04950cce0c3883e865f0ac40c8832f0ef61f9a197c2b1030e0b741978332867f1204194433394d620aa197c2b1030e0644009801b0f5a1e743df88390256172c13880f508fa021c0ad42b185621edc0c587ea85631fac3bd818f1009050e32281ef0b8e050a14ec68103c105fe26c817e840f081c438888305061f3213cc21705f509ce20683ae84e317d440b425d84ba217c42d85ab109d099e1fe85bc84bb097446a85af117109762d885ad1165096e309882f1009033626480cc84b31e8c3d386ef0d42167c14e82f084af13243be4237980a093c26687fc846b216c4e488b2840f081c13c82770f9d081e3e4827d10e907ae0b5864905aa32f20eac68b1995074e3008c2080ff13bc190807e83a3043413d860d05c2329a0e7c3ef0b2d07164fe81c51536063c54a41c9857a34c20e2ccb9128a2a540c589fc819b13ac06641bf8c2a184401a414596b2196209ec32119cd04ee2d1856c826313c433c412f89da132c33d80430cc5043e2fa82850ca90246266850c80e3173c2e68034806f01140a28070801f024401b800e81ef1804213856c808715fc665859d008503ce2ce85810069037e26480cd87f6143a056c1150232090a042c4f3071a17341ea400f801e037a03dc00f01ed01e600786c280ef003c5b74073801e081a02fc00f0ec9015e007837680ab003c079404b801e334a023c00f0ccd010e0078cf6806b003c29d401d801e0072016c56b009200940168da7006a0a0403b40358a8a330c352402d8092151401286df0dca337c6be81b3050e01da013c03500be0d7419480bd062d0056042801480472e0438b40158086005457b81e50045005600a8b8f067e02ba00ac00f004e2f34011864f0c9a0ac415a8047174600b40258bab0af61f542aa84191662075400a853b163607ac5a682730eee2bdc12e813108e61f32025c047174600b40138bcd082e015a016c0af16f600b45d5834b06862bdc0648b98808f009c5e6862b00872eac016c1e70045009e0578027175600b45d1858300862bdc1a4834f16f6359c5cc404380460cbc013c5491662008c0168ba3004e2bdc0e98b4d0ad6014c057834d068e2e645bd83bf074e0f045e28bbf160a16642e9820d037d009e2a48b31004600b45d1802116760094023813d06a601dc3518ca300f6012c5a68251168d008e0118b65004e15e45e686290c5e2f2c0e48ba2804f2d94010864d0556192432582b5175603343198d4b17462f2c30e851f025d008e0218073171e077c0118bab019a352c2248ba28047010c0d28073171e01542c3802716ca008459d802315ee009415882b50aa615545e58b7b089e1b64394825b174615c4683826c80e7010c03981d1175501ce18c804316ca008459d802315ee009432684a90562192c15a84af067e15140398b3104da043c3528cdf0eea02b40d940738086099c6a5404384a22d940108b3b00462bdc01282b10c960ad45a6826b04d215245c786e70dbe1b9466f8d7d089e0d845e58ba3015a11340d980730a8a2eaa013cb6500422cec0118af7004a0ac432582b5004e09440218079169a09a408f8069171e1b9c36f86e519be35f4227836117962e8c03980ad153e2eaa03cc1c3004d010e15882b504d6019c136402796ca008c57b864f0c9a12a4257802700d6019c5c78b3100862f3422d8259086a2a640e28d5f067e00542aa8baa80871934325879e804f010c5e6802700962e3a013c043179a2d345b2864f0c9615d401386e504e232645988061160a08345e2857f0ba1009e5a6857500862f345b280211676008c57b80250c9a192c6be872906c22e8c0138bcb089e1b4c651827119322cc4030844d160a1894106857f1789009e20b857916f6009c5d54043969a010c5b280211676008c57b802504ae01e436f86e519be1ccc2278bcb027601a45c781cf093d04ee5b280211676008c57b8025169a010c03c86e51afa2cc409d8070839f2bdc28c8d5f082e2e8a0e4c0210c9a0aac32482b503922bf2097c1c91ab502b60108b3b046e08d45e5841b1635008e0648b65066607a45d58d4b1732008c0e78b4c8047))))) (q (q (q (ReplayFast.packedGroup 6 0x1f92135c31705620abc12081a904d6164416d8cf311020a1443085af025e0cce25585de856309ac11c82b10b5e219a158c2af04d60bcc18d877f0e7e0ac218dc859062f069405742b1972a0e5a120c2f305ee0902157c1a506c10a6e23e87e884e31a04642426b84d6061c0d4426b976a09ac23e87b884d7062c0d4c1a505e60bdc41183df0352090441d425d82f61f020d4c1a90fda0b540d2882307be13341798d411022025c2d7839710b21c4c3c341a9872206940b881910f8206a441d84cb049e0fd422e847719ba20b4124884084b716441aa424b830e1ffa0d4c2f305ee208c41387ed07be06a2120c2c309820902124c2dd04870be417a860914d6138c1e342418b560e541b74237939216c411ac7a30e820e6a104c2d501bd081e3e88c910ff107ae1908dc30e1907a6266841a81d313042d580e883b702240ad41bf8112032a0d4c5ab03b50696263847b1a01068e1f6878a82fb09fc140827b1265054e07080dc825f0afc17840d189d60fb406841238b3a0f62006c00d0765003e006800e815b003405640f3801a03ca038c00d00e1048600681be8087003402140df801a04ba06ec00d02a50326006824280f7003403d40b3801a02ca03cc00d00f101de006807680e70034039405f801a017a02bc00d00ad01560068054809700340254047801a011a01ac00d00690076006801c81830b9c64e401b87820a6c6598258802707bc454400d801a0324060801b0025032600680130a6a149c2dc80270037033412d4013801a004c00d80c185aa0ea200dc00d002630ac29a8527034a16dc12e8c390036025c05f84431802310425984af093e082410183e50dde1e8c5c2401b801a004c0be82bb054630ac00d84f30cc603042e0889b111a227c28187688183003400985270a6a16dc12e8bbd1772068c6188bf902fa0aec16880c118560d2c0c780c90966127c0fc887a8193149c29a85b704ba003462282b1046d030641c881d101e116440b834b0f4e07e438f401b84ba149c29a85b70a5e174464383a7095e03242e388cf031e20fa009c00d04b61eac26580df0181003600d800d014e02fc1f7825b067e0cca006c52f0a6a048433b82af001a006c26a81cf07de19241c4801301ba33ec05e832907d20f3a090c00d003607ac12d832f06650036090800d1135048600d85270a6a16e40138444801b006c29385350b72009c1ce8849113e16b40068afa804f0fbc05386ba801b149c29a85b90036003442f889f1882009c18384b2801b1e9c35087a30d3a149c29a85b900360fbc00681a50346048442488431882345c13a81ed0b1617642e085c710ca13cc68f849f017e0c1a090c5270a6a16e400d82cd004e0c1c34640278f461bbc04b80a7141a0eba00dc0270d0a097400d889b113e212444682cd06de1e8c34e868d113613cc1fa85bd10b2221a00dc02700361a32064c5350a5e149c29c8835031e110200dc00d004e03241a58c41099a093c09082a305a2006c17887170f3a081c0f4401b8a5e149c0d28013003606a40d18275049607b413582690b2a11342408122840f13ac1fa8c4104ba14bc293879d040e025c2de8595194209d411b836f056220e2103c79d0dd631041034121801a009c0648685099a093c1fa864b0696310412e816b0a6a14bc1308cbd012e02fc33b83d30242328413a82f10e2e1bac3ce81e9040f081c1b7885f1a6e21ba103c84f1a6e21aa0f4c23511a9048629785270a8d032601381e9018312b4221402781821a0401380bf08e9009e060868104b603040f586730a5e14d433b82d502d6114c01384210d0200340d281a3198a090404b80c703da0f4c18d83650242057c064849f04e212bc15f8d170e2e1bac69b8207118a16bc4564207985a33f2064c81d185a2252060c02701821084565868a81831a2c26583aa804f14d429385ba801b14d4293800d0b76081c00680c50182032429a8527062e009c1248d02862f14d429783d30b7e19dc25484f309d60eec65e40278a5e149c013835d0029003606280c1019214bc293800d0b2e071c25184a5004e1ae2103c16b0a0907a606f825a801b00340628cc50a09003612e844b0a0a0a8c06080c90a5e004c1688685011600341e983290e4a1a32006c08703ca03240d281a90ce209ac1038c3d0a4e069400681a90ce2022c0f281e9010e09ac18b80af040e30ec1a18c3e8897031406080c90a6a14bc2828d41093a19dc2254505810e0cca1d5c3ab049d140e44d889507c22232090c01300360484095433f89d614bc0098c050b7e11dc19f44b39192063c41c44af902a063c43644ad90921fdc04e888c893f203c0c78854888721a4424889f111a07bc16685b11ac62722158c5350a5e149c29c818f030e062c25684430fe2127c3e24237904a063c0c3818b115a0ac43eb8cb5046d12b615f82db031e061c0c582f10e2e1e744e488c905621f8c24fc4cd176e1e5a23accc504b5114616689c90b62114222cc8251392203a229c64b05d632f21f2c4bd07c9112e25184a51979111606f868c886b1e843d387010d42285214dc2850586078c684829b088910c6142835e8857135432e441b88ea35b2202c60914d611a457f429d880a339211cca4b053a106c11c4427897a17d468a874687470a1c2fa83a30781108616a8ccc882f138c68541d388e6074a07bc4d101ed) (ReplayFast.packedGroup 6 0x4d4343862305fa24fc0dc845d08d6252420184d11ae2016c176816b05aa331452580f70792089c60e82b8826b13bc17e893f0372117423589490762100c19083f3026a319c61986a90e6a1ab4045800117d10bf60c689f908da06e626f82fc82ff09fc48f403d837200f401c817e81e735540794135826a11521e4c64f12b9090e2778015048504f608b813c878f13c4338845a84ab192c12a435788060d5a1e2c4f10d6d0eee204833e876713bc121413d88f204f21a3c353068e2f620e9c4d103a50ebe07a8a3a875712f425f89ac875305b4205433f87120f3c036807082fb0cfc0be8289050a24c219fc17d127e0a1c53b430586b6157c2a6411b8aee07741e28c4a806b081c01a41178236045c00e40d38d320cfa00bc01701a6105207ecd2501fa108211ec5ed047906b623d8304801306b40d78008874f1a841d2c27f1a2d0e7e3a783618e421d9a004c00906c10ca61cf832886170c2c4c1439d8c9a33aa06ac0d500390e6e16e82db144d006e00d85f686cb006c34b436180361bf21aec01b1b8d0cfe00d851c865f006c3b140098036002217cc98305ef103467242f58b2218fa179c79d0c862e14689848d03f50a6e236826b850e109a12ec74f195e04ba126c2d30b46196c12681ab1551092e161876881d30bac30c8236803703a400d81950312207a0e7c0970b46073a00dc01b0495096e04e8a0c83ef10240fb424388e6090a125c89701d2061c4184243899e0d72120c32107120fac36e423789e60cba040c081003908d61f5839e801f100c03f838913d6003c67d40438ce2010a103c5530aa210820f5c32719cd05e6335866d0c0a17040f540fb83de0302074c26b01d203ec103825b046a08dc3e3823506f208dc3ec84bd09be191417c82f713921e6c24d816702f108de1bc84bd09be191417c82f702f2059c0c7849b0f3605ec15d8657109616c4447417986f205e211ac0ef0535081e10380fb046a063c0cb87c0846b081c07d82410fa1081e103826b01de292c450420781f609ac0c78c91107503ee135801b04861f7444b801b1922232c69688af05ea348400d8097046a16c442b40e984d6092c00d8237040e232c074801b112e062c64887dc81ef03ec07b817e840f092c1358237040e22840c7883a840f09ac103818f032e0b5412e4207840e09060c6881e846f08dc449801b1182063c416423785e608dc420818f114d08de17984bd0c860be417b823702ce13840c786b30f4a1d1c11f8876846f0bcc120883682f3134c25e823702f1090640f864b02d6090405e8826865f1a3433d42f382d6006c468864b05e6006c418801b112e0b6c00d823f10fa0c5e2fa843085e702f417a424187c20902158cb9d139109ae3f6801b04d5092e12587ed0036092c135c807031e1fe211ac2f305ee08d45c2424b856209ac00d8c911a42092c17a88bb0976232a17ac01b097a1304457424b812e006c17982f905ee092c46588af1062215c321816709ca16c424d873d0735092e04b82f905ee137417a8167062e190c0c7849b0e7a092a18bc18f1141046608a811901b90bd641d8237812e0bcc17b8811046e209a125c2f305ee212c125888e856334b4135c26b00361f7414dc7c1031e1f42135c24304b706340cb881e849716c41cd42498c120922121c01b1062062c44b40e99062006e00d81a51112320444980e90fa2119c12587f90486229c11f823910ee228444e85910746212a074c01b04961fe412188a709da320444981a5111233cc23e8c91109621dc6ab88a107b6227423280e907821e7439b424b8036131c125875d0fa1092e00d8185103d090e00d8243103d0926143863c8487320400d889309c60be417a81a51112119430484370e961ebc0de41a988ca02ba074c2f305ea096a00dc01b062e03a412584cb035222fc16e8243115611bc12741a984d606a400d8c0508ba09240c8829b08ba11f419f4249901a0924400426b88de3012125c01b0d0a033400d831701d222fc16e83c9048622aa0d4c0e90352006c45f831705ba090c64088aa8353069400a801b02d613ac60280cd07121a140998a4a803703a40d4824b003608e445d401b835203a445a81a901d22144125823f10f217d4161826b0b5a006a135c24b035203a414482850fb233cc43c424b835203a441381a901d2092a0d4c1a908ba30120d4c1a9056230120d4cc0504d606a41b28289050a08fc23e87ca83530cbc0d4426b8ca20c5c135859106c20cbc3f681910f810ac618b826b0b220bcc17a847d0562337434083db06aa1ce43c085dd0bbe17042d1867d0cc10e56340875286cb0b0c16d831704d6164427683650bea0e5431f8605073a1c6c34e83a50b5a17642e0867f0546042a1d2c23f108d0e7616d812f0316211c61387c6872b1e543508d17025e21121b2c2c30b22190438f879486c3204441d823f10320f0414283a484d70fb426484ed0a1611f4135435f80960de21aec3891282100c0b7816d0696046c19388e48697015400e83150849090e232824281d3131c074824e868717d416c835e85631f940c5883a81d311f4074826b8fc2062c41b41a9830e062c3dc40e98352059c13584e701d20ac4265818b049e117423e846f067f09243ed40e985f20bdc07442b183520ac40c3880a856309ac33282af8d0a30aa135c2af04820ac40d4826b0316)) (q (ReplayFast.packedGroup 6 0x7841258bf100561e8c1ed83df09c61bbc057890103d2047a0bfc4c102fe254448b890508c60ac42d88317170a24ec3d182d10dde12c4130417f8ca20bf406f890f02fe255212dc6ef0f461d3a0bfc4ed02fb272409dc4550f45047e479825b11b1037e32882fd09d60fd426081e10f461a7442c811e8123112c04889250896037c332813b12a6241c0c382af11dd04ee22580911256112c0488921012223d4048890b030e024446e80df0122132c1fa813b02fe0a2c222413b8b5e0afc16e8c0305e2249c22c871a81cf1a741f240df812224b41fa8cdd125d024604889651296244c4b388ff030e0afc26588e7198a292c04b827112d2139c11685a3158e1082048c09101be25cc4a98919120e0bf40c382bf09ce0f34477822d01f224f206fc4cb01be039c48288fb11e60afc2d783f5047e236404e822d141a138c37589010efe106a073c0df0276037c14b83f5099605f44a88463198a039c04b8d370dd2325436d8c7512d617044454297921e061c11f88da82fb0fd427584e706d20f7c08fc5bd015d037e26583f5049e037c48288fb11e623dc2d7845a81bf059c273817d198a025c08f80df08de0e5208fc917121e243463e82bd050a047a06fc1ef01be0a5c101822d0dd6254449d871708db0a140bc43958b5e254449d896b057e34c20bec463072a05f2233c55b02f10e562d7839488c725440c388ec88b70afc142817918061c6c48084598d3a106e20d83e482fb05f41cac90f030e236a0bec4e702fa254449988e3058a0274116417d830e23b41e688de81bf0b9c32281ef02e60afc16289328123116404880df072a25cc4a98919120e251c17e82d9057e061c13f82f111de1c5c16886eb1426098206fc09102fa0a4c13889730a42037c17e8c4488b325d44aa891b121225dc2d782bf030e23c4662809702af2834375877f0635037e22c893c8123024417580df12a6241c0c3823f11dd037e16980de81230bac0488933127a23dc06f818705aa237a048c45902ae1814642897312a6148448c890705fa0b6409282851a2e07bc0b38187177a1c5c38c88ef03f61a6c3d4809088b313b4340897312a60bf409282851a2e1c6c22ac69d08a7216413380ae889b0b6c64b411f823e1ed2225c90312c61e14494894f122a0afc4b685af089625c42738bf1045a2e544b7444b92da253c0b5892905b2245415f85af08960b5466284d9012e027c50686eb0e2e1dfc097885904ea145c142895b05d624e4073825300c6069c1f98084889725b44a782d912de2e44388436d8c1223a2073c2d106da039c06e8d408693314c636834917cd1116222892082ff05fc4904445850a2472213c60d084d110e2fc85fd00f106e613581970371110665f803284d7065c1354437863210da135c05b047e016c1358cc5012e012c0c68a0308c6271c4f482c5140e16bc1e489d884d7012c0c6805b088208fc50189e91412118c27a826b0c0a183411b82eb13f10a2e10f828b0a2902d605a80788883065c220804b09be12ec22183e1088a118c0c684ff0eaa325417f89d8888b06345014443831a281a220c18d141510c62d78ac2884b27442d88a2e882b0afc4e1440d87c23462205c2cb013a0fa62d783c887cb216405743c987c20f243788a0c87b30fcc63b43c989761d0c3898c28873328bc4e489d0870b245c4e4897285fb16ac2d78918844f16ac2d789d28273355409c404b8096089c0cb818f11fd03f615f82c3149d003e238800e80970e4402540f38a5603ca01cc03901f90a76326829c83f3190c0fc402f8c8a00ba12cc2bf04b10bb616c82db13b9012e02583e1044e065c0c7890485730b6416e82db13cd0ac616c82db13c50a0616c82dd14dd089e0258227031a28041f08a06844f252c1f0895083c316ac5c2404b8096065c0c7805b11fe23d40f08907044e242447984df139204d468c879b0c5e2a92113c90709ea03a447c827f026a23ca0f0c8ff11ea23cc0f0890909be2414089c5af022507ae649817883c323d407b88f911e607bc15f8cc5012e23fc13f8179120a1c5c2d7859a82f30afc68b413585860ac208fc6a11a2d01ee1668768809713d403d804b01d2168408f818d140228242368d19138d047e2d0894b1242254c47d895505ca047c22e846b1292243c1f981d702f1047e68c890e809701ec02d8cc51496027c07b85a10096047c0c689d91402282c25d84ff0eaa32540a68a06823f03dc2d084f512422554345813480971174201804b023e07aa09ac9db0b460da44a840f7998a0b5432484ef05d6186435b82a101ba0c9c08f8da480f713d403d80f70f0a06344fc82810d1a28045048a070b5614845d78c4481ef252c490893f12a6016c47d816705d901ee27a80f7031a1e1426c8cc513b2280404b809f138e11b425d8a070b5e04d427f848f07321d1439f86f30efe28342ed8859058a17044ff89e907e6222c03d41358eae1d6c39f869d0732176c42c83850b820bf44ff40f78c9204d44a589550976016c47d816b09b20b546628a4b09c2025c48781e112a216bc1ec84ff08ba11ac20180f7079225246b88227183a19cc15c43d98eae1d6c39f869d0732176c42c83850b82252417ec3f30e19078626c816b13b607842ac83c90b750bb632182df047e243c49981ef13920b3468d4135826a12ec4a581b9831a280209ac66509ea) (q (ReplayFast.packedGroup 6 0x97c4cd829f042a15b407a824d0ea502ce60486fb1ac1026e0a081870f0a02cc0a9406385a6087c0da8087051a0bac03580630172007404d8b668167061c0a0899705d60b6c34980990e2a1bd40598d610b820e2427983ef1a3e19fc1e780bb00af185c02b832881671e14055806b87de021c14780cb015a02cc0354043882213cc26a8d1f010a173c0218071008e0acc14e40b3871213cc1f783d1010a0a3c279838905520a9417584d504d209b40ef8057061602ca03bc4d500ed015e2d985b500ad02d6064859680ef010c2088443016901ae1f784f307120bac26a86491a3e0f4402182a104de09b40358225019201da0ccc4ef014e05ac1c483ef0601050616a810b028101de1f7806d00ed05060a0807b031628620a0c2d50216000203dc07b145201ec4e785af00f60e44000819113123314144809713c2024615f809080f70e440c58000807b0b5426c8c0b007900de1978c24806b01540ad4005892e10fa000c0310002001450c8aad05b601d45268aad159e2b445c88137151100b638a83a4800b00040188c9100e900060008a05005a00d40008abf157a00142738bf114c500161668a42800301ec514807b005a199401a868900621484219808717e600dc219852102e2066436786d10d5e1a9c00083df18ee28ac1618bff01860014600407b805a00d4018807b14e22b4c21981f714a1044e05d801c80f7199434486450a4210cc03d818702ce070c0f581e880f7139c0c3807b010e0a3c62282ef02820a140898bf114b105060bb80ed02320562089ca7314a62a340db822c80f726f44cb82c317e100d601a802d0062298c5028a43157a16bc2738c9113520684165822c806b00b40188035192228a401bc69305ba27844e789890b8e16bc04e8a0d0dd21bac64a87170efe19a4534812e806b061c01a8c91137500d60c384e7010e32443498997015205042e381ef022608b406083db012e33e2016c031006e2b0401a852114c600b454982df148607bc55f82cd0982190c55e85af0d1a2ee432b879b0f4615f43778217141a29fc04b8177034100b65218a63157a2afc50282e505d607bc16684c10b5e1a342a7865708a217043cd87a300f61bd434e8087051e0f7c10885d917e600b462240359582281401a8a93157a298c64889a90342290c16585af141a1bc434f86eb0efe1c4c374870305be07bc42c8aa30496327c53f424b89860b2c0ba80d702ce085c0e88173156a12642688a5b0bfd00d65318a43157a16bc043828f006a26a40d084c30596283437886eb0d3e1dfc0ba885901ae2a8c23f8160812726ec0c38a28806f024c0188521086600dc56b8ad50d1229545dc8a7505860dbc3d186ef0f36190c16c81ef026a28341dc857d012e027411589bf02ee2a3a01bc037145200dc5288a7101262b4c219803103ef059c0f782d90982190c15f8135170a11440c3879b0f4626ec2be86ef045634dc0db8a8a806f024c2198521006e00c20fac187137906de04b817680bf0af4375869504562aa201bc68d17722ef40438bf300be061c01b81b703d20a441108c44836f104c11486b5036e28d412e8a72806f061c0b8828f13c202a451582d9172200da02fcbbd1772017c20981eb0d6a07a40db8a35172229ca0f5c291188a09fc09b899e83d32a3451c86b5026a29620e1c41304521ad40db8a35089a29ca0dbc2bd1a2e1c5c3ce836f14a62f4454e405f810e2fcc1478c45050a00de62282eb0a9e017c2e0853d038606dc618802503661b646be8037000230041ef83c318ed070e5468a3914b2092c0f783df08a200040128690837f06c44f841538362266a049c031012628a46488109830e26ea078c285025d024e04982c102e200c40c380a913c202742d78d370dd61c5c3bf85af013221644f88c9f141d024e018810901e2024c4c440f18062042426c8cc51952025c04989cf13c227c415f85af01e104264df8a7514aa13646628ca9057e16bc04b8a8f01e334dc375871701330a1468b40938062024c648899f132e02a40a084f3057e0b6c13f8d170e2a1c5c38d86c70dea1bac34e8a0d10b2025c4d883f3011200e40558d61181217044db832108f21c34646837b0702370c2aa812081270b6c01a80a90282265c04c80971a6e1bac38b812f04ea0a144cd82d3043e2bb40b7809304a5026616d81b113360a1404c8647025d026e07180f10039026604c809b09e607bc40182eb05b60a1409787150e2e1c6c38c86c70dea07a4375869d0d362aa442c81ab1362022401c828f0156358410785c10b8a06ec1e2867f03da26dc302858b09ca18ec0c1801b0212014c1b24035998a292c01a815280730fcc0df4035817601f426c8ca900720bac063828f0386021432f84a1006a07b2039c5cd00e601c409081f683d30e1c2e185a503ea0b8a0d0ca43013a26a20cfc19f034215f20ebc1d714d507862d889c906e61e8a0bfcc6b0f35047e0c388ee81f31a1439640df8d0609fc0f5409188ce2832018c091006225944a5891311fe16b40c382db01be239a015c5c70055037e0f1823f126d00c6048844b006224ac22580910062248404880df089500c6328864302fe0b9c0188951122e24142318385058616c40f78451026a059c3cd87a30afa08ac377893b01f234da018c4c10ca20bf42e3811f121e00c447d411f8b8e194417e84c10586) (ReplayFast.packedGroup 6 0x1ba016c285057a00140168a2b05b60bc438a8c950002018c53984d7014e00145698c7d15ae0fbc01384f31a06354468f80bb01720d7a037c3ef012a044c0654063805a0014037402d80020a14016404983de16b43218062805b00b425a82bd05e201e438b8093009216b40f782f2812727840c580b2805b12d432182bd175a02a401680930b5a02dc0c3899703de018e031822b03f217a205bcbad0c8627844c481ef098a02dc0fc8062805b12d415e82f100f21c5c2d6825d005a0bca059cd2d125101264e7818b009101e651480b3030e25b469689ba80ef135c0cc40638c8630bc11780628047008c0bc406392ae07fa024cd2d1229000600080470092001434480010a4210cc5de8bb900c60a0c5218aad14c62b0455f8077058a27240f782e702fd018e002843300f229345688aad01fa29b4140806303de03c6179871680f30014219800100f20b2426086570f361e9c64a86a100c6298c55e8ac118fa281203bca4300ee2ab203dc07b00d701ac1a3834880d70d041a6834f17b90126002806b000204b4024868d14f2079c62280b300f216ac50c818b155902ce55e818b145102165f3819306762f7a03dccff17c901e655f818b145501260028433000204b403580490d1a29e46224049800a10cc000812d00d607340ec81e50d1a0a4c6188c8318722fcc12881510ad601240a3813f1b4e31fc60386df09061064664832b0d1e317a03bca63157e07bc228406f83ea28aa035c0050a41019e043815880bf0b4c12340578446039436a404780be29fa016c1ef132d001601680051579010e2f6842a807f0e241b140178e9a1e1a002c02d00ae2a4c5318005002e04b40008a05008617042e38ac109e600fc1c483ef07aa2ad41e780ab09ca0434306831918121b2c3a58393087a11945514043805a281402b8a931486298c0028017025a000467089a905961354043804705be00fc55a8043015602ca021c3ef05a6010a02bc01703620012023cac1008e139c2d1804183de03040558369045a0f6c6884005805a290c5318a7f002e04b40008ce113520b2c0b28a05000a2b04273804104f22a4a020c02d14c6001456085c7140a139c52181ef002e04b400084d50c920e2402b84ef0752010202bc017025a00041f7802d14c600145608a05148607bc55a85c709ce182434580c10156060402b80ad18b9015e60b85e1182900160168a63140a290c00b812d0002015c53f8a9319c226a40b2864909e60fbc35a807b042e0b94272810d0e0e18340e880ab0e0a1c242df8b810e9a001202bc017025a000402b811d02a20f1427884d50c920e241f78051075202ec1e580c907760f1a02bc01705d604b400084f307120fbc03580bb00ae02ec1f7838909e6135432485cd079601dc15484b7053a101c064833e803f0b2c6444017805a281400b8ac109ce290c4a78d4d05aa042c5568a63003e2b6c53f401f958216bc6628097058a08b200bc02d002e290c4a78d4d05aa042c55685af198a292c53181ef047e1b5c2798a05129e2a4c08182e1012e059c5218a7f007a0a4c162821702e62c7c5ad80bf018a335403480670246007c0f64017805a253c6a68a0501ee2ad411f894f08d2139408282d51486042c5568a6305ca0bac2d78cc5013e025c52580d7122205ac3248a7f058a0a1c50686e90dda1bac36386bd0efe060c0a58859015601bc55183f3010a069c00b839d003a01e41918207061e0df203dc3b31569010602080c0805b00b403d8a28816b111c3d8407b805a01ec5678ce1021100b601681410151026e1f78042805b00b40a08d4c80bf062c4f8404785a60752017c08907f2032a016c047005e050402f8693145a27844fd81430059018e1788d1705ba29d202fc063008e00bc00084d5028219240df89e103de28b45fa8bad00021a4c02f8a2101361c5404c409b93c228b42e38bf5192a1bd4336821309b602ac039c38900e5017e0f7864509c61b1417d87ad0f6a1bac35082f100be073c1df406382821e12023c02f1206026c01789e1120600040a086931442018c4fd8047044218341d287190d3602d423282f4808f00bc03189e1005e27ec4f8827705b2050448180010d2604bc4fd821705b207bc5d687150afa125c24887170dd61b043a487030dea28844c4838909e60fbc306875101fe021c02380ab017202ec6b080550b82056c1e7845d086d011e1f784f3091602140218d1f01960aa42e78097053a011c0fe81750c4208ec5e34063805e240c0008063005e27c44f082d901e200bc4f082d91206000438a86f505d627841c484f307de01ac05580bb1ac2170402bc67f00ae0f3a020c0ab0081026e04d8000816b0e4c507409b8c920eca039c3a9008101b605c80bb003a032418a83b4808313bc1f7836b0b7e03cc19380b4805f010416d81670002050434981870f0a26fc4cb84e70b8e07bc0a682fb01821eb43d887b501560fbc37586f90d420844178802f133e06c43c2818713360efc0438d10808300040a0809b0c920ecc3c2403f85a613c426a864907120fbc02883a9017202ec064801d0b2e0ed4036803f0b6601040398121026219fc32d82ac80a313c426a864907120fbc68f85bf0752021419380c9076e01b403881210812014412a409b85b600040a081870f0a26dc04d899f021a146c306812f0e2a1c5c38186eb03a2)))) (q (q (ReplayFast.packedGroup 6 0x317404b812101fa026c154829d00e20c4c2da89828047281c4c0840b00ba0b1c25f816502fe06640a482fb015e085c044830908fe0fe4017802313f1018604483f906120dec325840309e228ec049832501ca05bc030409381120c241fc8a3b06f60c9402a4003800613d4054818f032a051c049805d0b5e25ec05087170dd634dc04b80391845028627a80a9057e005c04c806e8127063c0a3800309ee065400b806f09ea02a422e897b08da1c5438b8c950dfe05340bf8c1308d6100c58180af13d6069c21180d70479020e25f84bb1309008e1bd8323008d000e00b84f5015201bc0c78195057e051c001805d12f6020c1f4809700460284049402385b2063c248849309ba01fc58181a7042e09dc01140a187c216bc25d806989fe1d6c34e88588007063c0a384f501520afc0ca801700de133c034848b091a13ec4bd81ef07de0e2462e8097014a157400182850142024405785a301a9028616c82850132164438a87190afa1a6c5f74069817a02bc044830908fe0fe4017838306f602840f3808d02be01a402a40bd832a063c0a3897b09ea02a415f801700de0cac1f18015001a01fc26e80b789fe1d84350809881670ecc03f4093807202ba037c06f13d206244cc407f817a06240c789a680df063c0ca897c80c3133c25b838b00dd010e16f821709ba09ec230860d0126097c24b870a8033118413d8426802f08fc02d8019097232a425d805d0452038403f8043003212e465484f909f612fc2438485075626042b681b1072626ac2d1899d015e1644086860d0bbe005c21d4043803212e465484fb097e12f427a818f0152263415f856d03620e4c0a385a312fe02bc2c883330749006663c823f003100ce51780330b5e031c63b4033945e0f8450e4019803202dc114807f0166137427a80a9028e00cc05780eb02e500ce0b18019816e069c114807f0166137407084f50152051c00c80af07c603ac27f80fd0eb61d64169869d0d3606d402e85910c1a18e402185de8033022405b822901c2051c0d3803300fe02cc26e842f09ea02a40da805d07f20a4423f815f02c2038c095806900c200620dac40b07c2260427f82bf074e1d82019c22901c202dc0bf807f0066137405980af0292051a019c03302c70a3464d40b3885e304a019c0b7045201fc0b187ad0f3a05fc07082e709ea02a40a38033016603f41c9805c834f27e40ca897e8087168c021417f82fe282a0b1cc1b032a058a0ccc4df0b4205fe0ca898e82e706c407e41479316065450340fd941206544c640bd81fa280a05bc189031a063c05b823f017a13d4054818f031226b44d580330f4a1d0c270814709fe327c081415180da347a073c0eb015d02f611f815105a6063c0c480bd08c213442b685a31356039c02e809b07de0556036815382da101c09b40e789ea1e1427083e109fe1d6c64f80e6817b06240c784f5017a1e120a8c4f515b5051e1f18c9f015d05164d68033135505061cc8a1a81d3012c23080e8827f240422f88fc827b0ce4634406d899e0e2403641378c9613cc1eb413180c60f52091c05f0ad9020e4bc898f13160b9c059408181060202090c1ef06c200ca08ec79b0f4615f437782150a460812081c46b134503f60ca8986803b11e400e40e98372240200ec3ef003902562e38376805716b4166802a80ff03f404a8197031e065403f8901026e261a03fc095032a063c03f823f131501fe04a8103031e065427a823f131a0b0c25e805b05b201fc03a83e10b562ffc1de898f04fe03a44bf4095812a281c0c4823f1355025604a8a03031a06244a68137134d0256081823f012a117402d846b00e602ba04ac4f5047e02542708189135a047403a83e11a32264208ec23f00b60ebc05780eb1321025627a8a09047e016c4c080950b42192c1d980750816271a04ac23f13020b3c25e84f5023a01d41f08094823b08fc03f805a8207040c0e9805a822706e44a6407f875e090a039c40309de0c841f9808906f60c4409e838f01720f4200ec321011201fc1bd80bb01720072028c4ef0c92135402880728213192c1d9410399da0dfc02540fd81c2275c0c78a5680cf03b40bb811900cd0076186801c81d712f401983e30c1d038607580e1031e065409b897a81c327640c480e081d703ac48e818d13ad03de4ec818d124103ae07b80eb0372063c47a40f789ea0dfc3c240eb924209ac52f40e1847e265206ac389046903262308aa0817b074c4d340b7847e238a007c0bd002a0fac00783b08167137c2e385af0bd50256307836e8127085c16f8b810ed901e62fa863d0f1a1e3c3a4879d14b901be267834a808f02b402b80c8805b020c0aa80d4800300b455e8005157e290c2d68a0502ce29fc53181ef05ca02543d6800118fa2b02000c001005a2af45028a6305ca290c0028abf14fe059c1f7807901560b24049864b008e01bc4d440958592190c5b9404783de2af455f85ad0592190c262874f008e1e6c37b857d1ac2085c2e08a9305d6070203cc001005a2af453f8005157e0b245218a63012628140b382e5009216b4065807903ca1a2435f8ac08127001455f85ad012e029c506825b135101e632580010196021c3c2806f82d6135c18e40638712133c0938d511a05011e16486430f3a0512016c001005a27c40c3899b014e011c085837912720a9c07080eb010e) (q (ReplayFast.packedGroup 6 0x14a035c0030096010c32584f50f0a0de40358077129901ae02184f500061e1447d84e1014e12f4131895107c60dd44a4406988720c642df406182161e1202ec03302a1016e0c681971411015e670804280a723d447d82850685012e4a9818f120d0126479818f121d010e001802d0086063c4a5895100a613d43c284e118f22484499890f058a01244a98461081901262d78cc5012e11841e44043800600b402b8055009623fc48088fb11ea241447984bb09ba0af402d82d907c216bc4838521077a10340248043027d016e01688ff198a03a404b83e880af31e447b40558006016a029c04b0225013616c8210808311740354035857a0262019c4cf02a5006e16d801a805b04b40dc4023857a10d200fc4f30712133c1f7815300da04c200cc5c70081000e01980190006007c230846b148200b451e401f8066005c00c8a37000632445238c8b0f4a1d0c4e384e1003e28fc25d84ff07c2291200cc01f000600d40198023003201342d88651003e13d4290868d00a613f41ec40538ca213d434685b100ad013602680af019230d200cc0230066007c0018a0100a602bc00c802d1555006604480170006007c0198a7d00322a44077877308fe04640ad405389c211ac0758aae8047000c011802d0046007c00180ef0ee6028c182402380aa000c00f803300a613d40118ab90a421a3401c846100af11fc63f4055802e000c00f803300a612ec02680af01920f7427f87550e0632445048a831572074454b80ef0ee600bc06e811900fa0a3c0ac405399222ac2026c4dd09c2280a01cc5b1086100ce0c78033007227340018023009a02bc016c0ef06b600b43b98311013e045a026c033002e270c4e98c8b0f4a1d0c001801f139612ec27a83dd08d613fc08784df0c0a27545d28236807300cc00f89cb0976005c4e1800309ea118464889d30032043c4e286050c1200e44ea402d81de11cc201817b0ee605740ad82a5013e01f4016404387e62e4a019c033003e000c01ac0ef08e60d6c3b9803b013e0c1408b81da8067007c00180ef0086008c0198773012e063c00b8a2513de31cc1428259139100ce0c784dd000603bc3b980970046010c00f84f50a421a3401981e1006a278a021c023003e005c0c782ed188e27b418b8a1c80730bac11b4035806a117423f80e6806b16b463f80c709fa31da011cc910005007e6968002803b0fbc036401b85d20b9453340038036008c00184f5015206240a389d9003a2824090809d00ba00e400d8189028e13d40548023003a28244ec8121013a01741f7801700de16b434685f514f631da00ec0030046006c0c4814713b213d405480b90176007402e809d0b5e0f84205801f08ba1bc402a871301420e5a00ec0030156008c00d8189028e276427a80a903de00742798061006a00e61f180af07de02e405d8042806b0fbc32480b9017600e401a80af008701b402a830908fe101c66740358b2200d201cc4bf0eb613fc26e80b2806b0fbc1c4873b0d3a17742ef85c10b460f3c01f831906060d5200ec5a1118e282a00dc023003626944d58981000626544c880b9017616bc0b380171332021c00e805508fe02340ad8073051e03fc03f8043133900761f084bb13021384057810300d1006e011898109c2264400180ab13560fbc4ca81ef118e26bc00d84b902a9006e0118003015626042708995132226ac0f788c7135e0b943fa8017133200d427e83e3015e007436486f70f1e060c1078d610c0e03fc0dd80530b8217142ea824100fe30244ce8da7051e1aac137801b12450076279864b132a0fbc4c0879d028a135400e807f009a059c0868042803b0e241d4801c806b008c4c08003132a0b9405c80bb09c226440558017010e00e43648757030613fc07f845d006900e6055898109c226544d581ef118e26bc1f78999058a00e4026c99d005e01b201cc4f30c9626044ca82e507de0e240b389990156085c13d86950e0e2b6449a807e80470654011402f822a015a011c18f005e26144c583e112f216bc15f8083002e25f400180ab12f60b640f780990e2a1c5c38d86f50dd61a741078aa90bbe21640dd81ab0b1602bc04381ed051e069c10b8c1901321c743a184ff00461174039402f831e00bc26e8199021201fa017c4f50152063c0a3801700de000c05583ef12f60b640f788c7131e2e4407e84d502a9008e60980b68007008c0018189005e117401c80af00e6304a01cc32b020500be0018023031226ac00b806f09ea02a416284e1005e017425d85af07c213fc3ad869d132a0fa404b803907c900be0018023031226ac27a80a9132a00bc4d784f307de347c62e8097024226b404d804785520a7403883130b6a00fa017c4f50152000c0118189132a07bc17289ab0fea005c03782c509c2059c2e382ff05f600bc3d8821707b60f8c37c899d18ba02bc10880ad008e02240dd804c8047008c22e80031302005c4f482c7097e281c4e384fd13b2024c02e85af013a007c09086f101fa1a7c3898175072e035c050c30306ae304a049c00313b2008c27e84f71302005c4f482c702ca281c4e3881b005e05fc030c45d182611ac03080ae805f07bc2e382e705fe0bec1b480c10f62085c10d85a90b4e1be434e82110bba013c2b5835d0dbe369a011c003140e271c00b89e913022764205805d099e008c27983ef1a3e) (ReplayFast.packedGroup 6 0x369c34a86df0dc2178c35880b1000e023c10e809103fa06bc2d3835c80731c94000401187ea0002007c017001e29142d68039002100ee0468d27034600ec678407785820afc04440378ade05a401b402392a2008c040864b006224140c388ed005e0de403b896a804719940438031004623b4670895107f61324342802f09d225aa043c951030e2412041c3ed09d613242df80e506b2260a040c90900eb255403a818711e20abc04c404187f6162c5d9847b0612022c020407592aa00c40c38ce111e101b613a826e80d707bc1cf4067858a04a202cc0d5014101560c589ca805716bc04a4021803a053a00fc31900b100162d783e4800716bc18d40018002001411f806d00ce008c0018001047e02a40f780050042020c05284c5073e00ac04b801f00d500860118003000208fc03380a90b5a00143c28087052203d464d816102b200842398075030e1d3c3cd8053192a015203ac0230b5a00140568bb3012a0204029c4cf07de13cc019800b003a038467185be8007008c0008005017608fc03380a9000a01b416684290cae1e8c377869d141a014c00180c10f0a01d413a8c9b07c902860c38088813f0b3c166808881370fec074402185560082049c0ff19a100260cd8008807f039401f408d86fa03ac0574085884217b4016407f89c618242348c3680fb16b4078402d850e11a430484e3005901ee1e085f50f2101c65018185134d0166042805880cf000411f806680df040410c80d90802033a033c07f00f6061c05c405785ce02d43374053817a027a011c09b014603dc011829100c2026c05180570165008e03e802300de026c16b80010146059c050807105a20dfc04640238046026c05180b30316024c03380c88047026c07c802300a6024a07cc0a3051a03de0c58092810b021407c80f701fa2f82081c3fb038e106412b40ff89960012078c2d903de03c40bc40fd81f20cdc5f540f9810a03dc1a6833517c503de1a8834f02790216042819306a60cf463140ed81da26140c88a0081d703ac08d81dd041503ce2248359166503be50184051415016e02d8191030a281a076c18b030a2692075c11b01d60d141968be281d72f7419c8c4e81d313242538bf6811b03a43218005002205dc0768097017602340f789c9059a0472039c9ab005e26e2008caaf00e603cc07780eb006200442378acc81e701cc62189b501df03ac0c8803081d71dec03940b787fa06b2017c011016e03ac0188ce1005e241205bc0b70ef6028a05bc0110ef602da075c01111d900be05b802f12e632e44e0402f816e00bc3bd88ec805f02dc27284cd01aa018414280eb005e11f41068bd5021a18341fe81a900f103ae266803107f6029c1bc8bd50832348a06accf306fe00c205bc0710126001405b80c9184e05dc0398097011a078403e40c980c2015e00280b705b634b40398c970119004600880238316028a008c12d085e008c1068011019209f4306818b131608fc0308293181e0eb430f8239145e356c2fa8c0c8047015c14480230316274451882bf1805008e14482eb0412008c085818b13a228bc50d813513c5008e144818b05d608244e8802301ae0de43cb814101aa025c12c402385a201841758209145e17d418f8023028103a600280b681cf0a1c271860908d201e2044c97901ce236c3bd808881cf062c4c840e587120fb427581a301e60f52005c00b05f1038e4af8488802b13ac1fb83ed180a0e24093841f002a09ca070c51f0a51037611389cb0b5a287206ac42514350326082810713f9008615a8021048901061c180408167028c03880a1830e026a036c06d0142061c05940c185860ef2030c06113e5000e00184b4800b000c0024031800600c205ec003034102ee00184328173000c4f040b780062b4a059c003137902b60018988814b000c50240a3800628a2050c003157d027e0018aac8137000c55e4099800625c2049c00312d902360018a508113000c4c94083800626a2040c003137d01fe001899680fb000c538407b8006298a039c003159d01c600189ba80df000c54d406d800628aa035c003158101860358061127500be69080ef005e11f404f81190102056a035c18b15010186001877b1515016e4d580578316262a00bca090006016c55f847d00c2254c00b81851359005e001805b157e14042838057002e1a12030c0030e5a2afa02dc003176a2afa00bc003157e08fc1c68aa7063e254c54182871586164455880170a420f7c61e81e718dd015e00181a5157d01560018a21145a1b144f040538ef60006001800080970bac1d040498cca03e2020c041015d010e2d78a00808301ec020804306920d1462b404386a2330200bcac3148e16bc558400f8b5a16ac51f40038086000c0078197031e005c27a89050f0a24241bf805705ba23dc0258b910091003e00180f700a6005c2d0800f097a01540c68a07138e11040a64055924223ec487802b12a1014e00b8a0b031a2552016c2490f1a1e3c64a86ff142219aa007c05500ae000c029400d929a003c0b682b7003a003200bc017000600b402d818f032e23da02dc003005a27a40c6893280a7016c4a9402d800613d43c280570059011e27983ef0066014c00e80471a3d014e019801d013500b6035805305361814016812d09ea0184151823680d7016c029c003009601ac0c784bd0006))) (q (ReplayFast.packedGroup 6 0x1af43a58201029610b420b400f8012001c0118287001a007c0c5810509ca0004234801701ce01e456286050c1a13b40e282eb0cfe170418f80170bea190c16281670002003c684879b0f461bd43778a6505ca07bc6b0857d040602ac1f3809707ea079406540098046003400f8001004a08e452580d7198a025c6708007050e062c082816708d2006c00c8a6714be1914535807f080a16bc3d687af0f6617c42c686eb00de07ec35e86cd040207c40f9814b07e2011400440199496035c66280c5012e338416280070316139401380190b460212013c001156616bc0ab4025803e008c003800d031600042668469002e0e8c5d983fd08f62f52011c007001a007c0c584e5047e0004266816b0046295c0f784eb188630ac01281290d0a00a409b840f06f1009652b827500c200046708cc5047200f404380c5150a162c31685c703da06ec02b4023804608fc0308007001a007c0c58001004a005c0138a8509da0c7c014c23f00c2007c003800d0316009400b85ad000229f409d836e804f001c0c5800105d210140eb804114f9009611f8061000e003400f818b09ca00046708cc50472022c04b8a85045a295a011c23f000e003400f818b10e6018408284e5000213342348299052a0aec033810b191e098411c808b01ae025c542860914d601fc20287ad0f5e1ec42a086eb0d7a1d2c34e8a570402052c21d85c7004a12541ff803700ad007e006823f000e007c0c58a36803f0034003818b148a001c00682870316041400084690046291c6628239018e0314524860905d206f420287af0b162ecc3a5847b003e105a011c007050e04140008469031617d407382c9149213b41338bb30c821e3c3ce8b6b0ca600a451f400d847e00040b8800708d2008c144802f006200342768239004e274c4e185f504ce2ecc320878f0f3a2dac68980550053168c02c4027847e008c0008171005e001c1448031001a08e401389f513ae00040038289026a0c7c4f64027800208fc0118171005e001c1448031001a08e401485a3004e0372014c00102e2008c017823f000e0a24018800d047200042768029024a001c14489e51a2e1c6c34e826707ca0c7c50e4029800e11a40148000801b27dc4ea800d146616b415c81e2801b2754003828919c2331400680970122279a018c1c9082a300a011c0311416182411f89e9138e281c0038469004601ec01c8ce1002d00c611f89e9138e281c000800708d213b411c801700530e8c1338bb28047271c162800708d2138c304807b002e331404b8013845a2762006c9d50b5e287a005c3071aa2053a003c001011e11f40188007001a001c47d801300ea000401884c907f613b4287804319ba005c011890f1242002c306893f05d619fc18f806311c6025c035400b800e23ec0098075000200c426483fb09da143c011890f19ba002c00b4013800e243c49081ef11f60b940b3808f08ba000401883fb0cca139c2758389019a008c34288c719c202ac471803f0106014407283d505962ecc4a6856d0bc20bec00a8609009e24cc0e582331671001e0038013030e00a448c804b011100a6009802900d9010e0478031000219c4068814f00ca02fc0798cd88053004c0188001019a1a140118029000e002e2d6864b011e0004018838909d60fec264847b08de0104005803300a600741ea80630ce235445dd80c50085004e003800100620fec02380310002338403b8029000e0b6c273866b0f5a1ed400986eb0d420bc40c38275050a022446e88e111be07bc066821f0245011e66e8074805300a402f806d0062001c047800108de011c040818706d901b602f811f000d017e0478031000205ac0858379055613ac1c481328053008c00380290142012e02585a3004e00c202cc379014e040a025c00705b600040f18059121900a61618643000e0b6c0b38001030e16b45c8804b03de017c04b809502f21c5438b871b033e15f4375879d0d3a178c1dc8d13005217cc31381b300da176204ac2c30c0a09fc314862d0ca602543d180750d3a13b42ec85c10cfe0a8c175826111c1017e2d682c30122283431489568097001c0c380010096035446e404b800e0b6c5c8891c800f001c16c88f4800f026430288f3000e0204000805f00461a0448385ad09da078c47b80d511b21d3c12e87a304fe18b434e88f90096176204cc8f3000e0204000805f00461a0448385ad0f7a023c22e803111ea0b640f188f701aa23643a7836700d609743d087a300521a6c34e80410c7217642f985ef089e01b62e285c301a5017e0008007006213241fd83710101001e0008031019a00c4000806d060e008c16e86650c8a23cc15f868519c223640b288f501ca07bc2e38007015609d41428d61046223dc37b82150dd6017a036c0310002199405f80e5011e0004275803107f602fc2df84c913060d6447a866500621a14047800109d60fec2df814f0b02341c01188f301be014429588f903be163c0368006811f00046028030811b27644e380fb1415022e03085af14f9021e0308a57146e29f40158a84809f1824535841d0c7100c6000877b006101361388000808731646088bed03020cc45fe80c318e100e64e38043140d004e13f860b198d00460088038800f0afc0f785c70c8a0b6409787150e2e325437a81430dd619a40a68013009a15cc249804f033a) (q (ReplayFast.packedGroup 5 0x34003823f002200140c589ef050600045128a2300fa277a000c00d0022001400380010316288a000c00d0022001400380010007062c4e6400180020044006800504720e6c0048ce1000e04bc38d869d0316000c50b400d800a004455b8001002200140078aab07f6003455d84ed148200cc22b8389003a005c53083d5063e07bc03189a7012e0e7a007c011000a003455d800109da29042d7804d02fa005a006c00500222adc00084eb000a004450186651482003461582670d0a33845308bb300562aaa006c0050022001c005c071031606444c340098512001a002c001000a012400280090002002c00680171302282c50384ed04ce00044e384ed002628041fd874f0f461a742d68bb3001d004e3a787a30d3a16b42298000801b002c0028009000e0a240068191011226344c2813512f5003600580090026263c00084ed001200144c6800d011216b403b80070512099c5d980150f121a8468b897a802b000427683fb001f17642e0805c801b001c004805a8017001c0c58007030a00244d7800b05ca2652005c009132a001400b8009011210bc03985ad000213b404f83f500161ba43cd8a0d06de025c4d2806300660082005c00107ea16b4004809f000e0414272800508d21b1c3a481830156099c00587a30cae0dbc243806901d9002e377869d141a0f9404b80ed00163362002c007001a0414002400d800e002400a804d00b611a421780011302282c00789d900820b9c2e380ef009e038c14385ed0b46024c4f44005800a001c0048015009a016c0068001099619240c28a0b09c6003c00c830908f6026a00cc001176613ac003812d0002093c66c82f7003209940888b26803300040d180d101561704046400f802a271c165804d1416001c004805b0072280404e800e800b001c0048015009a016c2348001135e02244c08d2b0f5e1ec43d9874b0d3a1b3420b83f1063202ac27581a304ce00144d2401580020024003828900ee062c6018013131e1a04217807301121d4c4be8015130a16bc05b83e50f121a8401a897a802b00040048007051201dc0c58c030026115c4c740138322001a006c009000e00040638cdd001a0a2403b818b180606444c7400d8002031c66e809709960024003805b001a260450589c70596003c2d180390ada27a406d802d0bda19741548014801f138c00989c6801b00040638cdd0012001c0068185135d00360038105001200040638cdd018a02fc23482e914d61ebc3a5841706320f4c275803b04ce04e2004c00708d200040068105003e062c0118287058a00240078cc50472292c04b8ac501ae0ba45358405010a1eb43d785a30dd6) (ReplayFast.packedGroup 0 0xe0014008800b001a004400280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22892 : (runProg 6 (evenMask 217) (s22892,get4 s22892 0) p22892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h79 h80 h84 h88 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4167,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),(R (R Z5259 u79 79) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2096 45),(R Z7166 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u84 Z175 84),Z4463,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u60 Z1423 60),(R (R Z5604 u96 96) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2286,Z7835,Z2286,Z2286⟩,Z3293⟩,⟨⟨Z516,(R Z4931 u79 79),Z516,Z516⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2467,Z3566⟩,⟨⟨(R u16 Z729 16),(R (R Z5062 u79 79) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1869,Z6578,Z1869,Z1869⟩,(R u113 Z2613 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4212 u79 79) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R Z5298 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2182 106),Z7539,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u72 Z277 72),(R Z4547 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1483 29),(R Z5711 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2315 109),Z3339⟩,⟨⟨(R Z559 u79 79),(R (R Z4968 u87 87) u96 96),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u103 Z1796 103),Z6252,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2507 113),Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5134 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,Z6648,Z1956,Z1956⟩,(R u113 Z2720 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1349,(R (R Z5458 u86 86) u96 96),Z1349,Z1349⟩,⟨Z2217,Z7724,Z2217,Z2217⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4675,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1503 29),(R Z5746 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2337 45),Z3452⟩,⟨⟨Z579,Z4992,Z579,Z579⟩,⟨Z1829,Z6416,Z1829,Z1829⟩,(R u49 Z2524 49),Z3675⟩,⟨⟨(R Z960 u20 20),(R Z5188 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z2010 103),Z6692,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2787,(R Z4055 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4363 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,(R (R Z5536 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u60 Z2248 60),Z7769,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3208⟩,⟨⟨Z486,Z4909,Z486,Z486⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2386 45),Z3501⟩,⟨⟨(R Z617 u80 80),Z5020,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1850,Z6524,Z1850,Z1850⟩,(R u113 Z2557 113),Z3764⟩,⟨⟨(R u84 Z1030 84),(R (R Z5230 u79 79) u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,Z2893,(R Z4107 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R (R Z5266 u79 79) u96 96),Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z7312,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u72 Z185 72),(R Z4515 u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u60 Z1432 60),Z5620,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),Z7846,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z525,(R Z4936 u79 79),Z525,Z525⟩,⟨(R u106 Z1749 106),Z6192,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2482,Z3578⟩,⟨⟨(R u16 Z781 16),(R Z5068 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6588,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2626,Z3832⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z5303 u79 79) u120 120),Z1307,Z1307⟩,⟨(R u106 Z2186 106),Z7543,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z298 u86 86),Z4554,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u93 Z1487 93),(R Z5716 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2320 109),Z3355⟩,⟨⟨(R Z563 u79 79),(R Z4974 u87 87),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1815,Z6272,Z1815,Z1815⟩,(R u113 Z2511 113),Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5143 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1963,Z6668,Z1963,Z1963⟩,Z2747,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4326 u86 86) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,(R (R Z5463 u86 86) u96 96),Z1356,Z1356⟩,⟨Z2223,(R Z7731 u64 64),Z2223,Z2223⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4702,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1507 29),(R Z5779 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2357 109),Z3462⟩,⟨⟨Z585,(R Z5002 u96 96),Z585,Z585⟩,⟨Z1833,Z6440,Z1833,Z1833⟩,(R u49 Z2528 49),Z3716⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5212 u79 79) u86 86),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u103 Z2020 103),Z6704,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2810 u39 39),Z4070⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4378 u87 87) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,(R Z5546 u87 87),Z1407,Z1407⟩,⟨(R u60 Z2252 60),Z7776,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4915,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1569 29),Z6004,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u109 Z2409 109),Z3527⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5028,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1854,Z6536,Z1854,Z1854⟩,(R u49 Z2578 49),Z3774⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5236 u79 79) u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6862 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u113 Z2934 113),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4195 u79 79) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u24 24),(R (R Z5273 u79 79) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u106 Z2171 106),Z7386,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3037⟩,⟨⟨(R u65 Z221 65),(R Z4520 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1453 84),(R Z5654 u96 96),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2304 45),Z3319⟩,⟨⟨Z534,(R Z4956 u86 86),Z534,Z534⟩,⟨(R u106 Z1753 106),Z6212,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2486 u80 80),Z3596⟩,⟨⟨(R u16 Z789 16),(R (R Z5091 u86 86) u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,(R u60 Z2645 60),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4235 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,(R (R Z5309 u79 79) u120 120),Z1315,Z1315⟩,⟨Z2197,(R Z7560 u64 64),Z2197,Z2197⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4604,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1492 93),(R Z5723 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2324 109),Z3385⟩,⟨⟨Z567,Z4979,Z567,Z567⟩,⟨Z1821,(R Z6292 u64 64),Z1821,Z1821⟩,(R u113 Z2515 113),Z3645⟩,⟨⟨(R Z906 u20 20),Z5152,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1969,Z6681,Z1969,Z1969⟩,Z2754,Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4335 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R (R Z5499 u86 86) u120 120),Z1360,Z1360⟩,⟨Z2233,Z7741,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u65 Z434 65),Z4707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),Z5809,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 (R u106 Z2361 106) 109),Z3471⟩,⟨⟨Z600,(R (R Z5008 u96 96) u120 120),Z600,Z600⟩,⟨Z1837,Z6500,Z1837,Z1837⟩,(R u113 Z2549 113),Z3739⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z5218 u79 79) u86 86) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z2025 103),Z6770,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R Z2835 u87 87) u120 120),(R Z4079 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4422,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1411,(R (R Z5577 u87 87) u120 120),Z1411,Z1411⟩,⟨(R u106 Z2270 106),Z7806,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3242⟩,⟨⟨Z499,Z4920,Z499,Z499⟩,⟨(R (R Z1628 u24 24) u64 64),Z6016,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u109 Z2420 109),Z3533⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨Z1858,Z6548,Z1858,Z1858⟩,(R u49 Z2589 49),Z3799⟩,⟨⟨(R u29 Z1050 29),(R Z5242 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2061 103),Z6876,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z2950 60),(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4203 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1260 29),(R Z5280 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2177 106),Z7493,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3044⟩,⟨⟨Z257,(R Z4536 u96 96),Z257,Z257⟩,⟨(R u29 Z1470 29),Z5666,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2309 45),Z3328⟩,⟨⟨Z546,(R Z4964 u86 86),Z546,Z546⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,(R u49 Z2494 49),Z3616⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5116 u96 96),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1948,(R Z6628 u64 64),Z1948,Z1948⟩,(R u49 Z2682 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,(R Z5438 u86 86),Z1323,Z1323⟩,⟨Z2211,(R Z7626 u64 64),Z2211,Z2211⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4614,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1499 93),(R Z5741 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2329,Z3422⟩,⟨⟨(R u16 Z571 16),Z4986,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1825,Z6394,Z1825,Z1825⟩,(R u113 Z2519 113),Z3654⟩,⟨⟨(R Z934 u86 86),(R Z5179 u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1975,(R Z6685 u64 64),Z1975,Z1975⟩,(R (R Z2782 u86 86) u120 120),Z4051⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4352 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,(R Z5516 u87 87),Z1370,Z1370⟩,⟨Z2238,Z7757,Z2238,Z2238⟩,Z3183⟩,⟨⟨Z462,(R Z4904 u79 79),Z462,Z462⟩,⟨(R u29 Z1555 29),Z5923,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2365 109),Z3495⟩,⟨⟨(R Z612 u80 80),Z5015,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1846,Z6514,Z1846,Z1846⟩,(R u113 Z2553 113),Z3760⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z5224 u79 79) u87 87) u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z2029 103),Z6840,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z2862 u24 24) u64 64),Z4087⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4435,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1416,Z5593,Z1416,Z1416⟩,⟨Z2277,(R Z7816 u64 64),Z2277,Z2277⟩,Z3258⟩,⟨⟨(R u106 Z503 106),(R Z4925 u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u16 Z2448 16),Z3540⟩,⟨⟨(R Z719 u80 80),(R (R Z5058 u79 79) u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1865,Z6564,Z1865,Z1865⟩,(R u113 Z2603 113),Z3823⟩,⟨⟨Z1101,(R (R Z5247 u79 79) u96 96),Z1101,Z1101⟩,⟨(R u72 Z2069 72),(R Z7030 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u106 Z2978 106),(R Z4147 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4169,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1119 u24 24),(R (R Z5262 u79 79) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7207,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u72 Z178 72),(R Z4470 u96 96),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1425,(R Z5606 u96 96),Z1425,Z1425⟩,⟨(R Z2293 u124 124),(R Z7836 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z518,(R Z4932 u79 79),Z518,Z518⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,Z2472,Z3572⟩,⟨⟨Z750,(R Z5063 u79 79),Z750,Z750⟩,⟨Z1870,Z6580,Z1870,Z1870⟩,(R u113 Z2615 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4215 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R (R Z5299 u79 79) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2183 106),Z7540,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u72 Z284 72),(R Z4548 u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1484 93),(R Z5712 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2316 109),Z3351⟩,⟨⟨(R Z560 u79 79),(R Z4969 u87 87),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u103 Z1798 103),Z6256,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2508 113),Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1957,(R Z6652 u64 64),Z1957,Z1957⟩,Z2734,Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4314 u86 86) u87 87),Z88,Z88⟩,⟨Z1353,(R (R Z5459 u86 86) u96 96),Z1353,Z1353⟩,⟨Z2219,Z7725,Z2219,Z2219⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4676,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u29 Z1504 29),(R (R Z5748 u96 96) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2338 45),Z3455⟩,⟨⟨Z580,Z4997,Z580,Z580⟩,⟨Z1830,Z6424,Z1830,Z1830⟩,(R u49 Z2525 49),Z3677⟩,⟨⟨(R u84 Z970 84),(R (R Z5209 u79 79) u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z2013 103),Z6696,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2791,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4364 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,(R (R Z5537 u87 87) u96 96),Z1395,Z1395⟩,⟨Z2249,Z7770,Z2249,Z2249⟩,Z3209⟩,⟨⟨Z488,(R Z4910 u96 96),Z488,Z488⟩,⟨(R u29 Z1566 29),Z5988,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 Z2394 45),Z3503⟩,⟨⟨Z618,Z5024,Z618,Z618⟩,⟨Z1851,Z6528,Z1851,Z1851⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z5231 u79 79) u87 87) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2047,Z6850,Z2047,Z2047⟩,(R u49 Z2908 49),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4183,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,(R (R Z5267 u79 79) u96 96),Z1165,Z1165⟩,⟨(R u109 Z2122 109),Z7323,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4516 u96 96),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1441 84),(R Z5643 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2300 45),(R Z7848 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z528,(R (R Z4952 u86 86) u87 87),Z528,Z528⟩,⟨Z1750,Z6200,Z1750,Z1750⟩,(R Z2483 u80 80),Z3589⟩,⟨⟨(R u16 Z783 16),(R (R Z5069 u79 79) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u109 Z1906 109),Z6592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2628,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4230 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R Z5305 u79 79),Z1309,Z1309⟩,⟨(R u106 Z2187 106),Z7544,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨(R u93 Z1488 93),(R Z5719 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2321 109),Z3357⟩,⟨⟨(R Z564 u79 79),(R (R Z4975 u87 87) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,(R u113 Z2512 113),Z3641⟩,⟨⟨Z883,(R (R Z5144 u96 96) u120 120),Z883,Z883⟩,⟨Z1966,(R Z6672 u64 64),Z1966,Z1966⟩,Z2748,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4327 u86 86) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,(R Z5468 u86 86),Z1357,Z1357⟩,⟨Z2224,Z7733,Z2224,Z2224⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4703,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1508 29),Z5781,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2358 109),Z3463⟩,⟨⟨Z589,(R Z5003 u96 96),Z589,Z589⟩,⟨Z1834,Z6444,Z1834,Z1834⟩,(R u49 Z2530 49),Z3719⟩,⟨⟨(R u84 Z1019 84),(R (R Z5213 u79 79) u86 86),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z2022 103),(R Z6708 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2813 u39 39),Z4071⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4386 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1408,(R (R Z5547 u87 87) u120 120),Z1408,Z1408⟩,⟨(R u60 Z2259 60),Z7789,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3234 u64 64)⟩,⟨⟨Z496,Z4916,Z496,Z496⟩,⟨(R u93 Z1592 93),Z6008,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3528⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5043 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1855,Z6538,Z1855,Z1855⟩,(R u49 Z2579 49),Z3793⟩,⟨⟨(R u84 Z1035 84),(R Z5237 u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z2057 103),Z6863,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2942,(R Z4122 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4196 u79 79) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),(R Z5275 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u106 Z2173 106),Z7390,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3038⟩,⟨⟨(R u65 Z226 65),(R Z4531 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5658 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2305 45),Z3320⟩,⟨⟨Z536,(R Z4957 u86 86),Z536,Z536⟩,⟨(R u106 Z1755 106),Z6214,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2487 u80 80),Z3613⟩,⟨⟨(R u16 Z790 16),(R Z5097 u86 86),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1937,Z6609,Z1937,Z1937⟩,(R Z2651 u20 20),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4236 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,(R Z5312 u79 79),Z1316,Z1316⟩,⟨Z2198,(R Z7611 u64 64),Z2198,Z2198⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4606 u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),(R Z5724 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2325 109),Z3403⟩,⟨⟨Z568,(R Z4980 u96 96),Z568,Z568⟩,⟨Z1822,Z6370,Z1822,Z1822⟩,(R u113 Z2516 113),Z3649⟩,⟨⟨(R Z907 u20 20),Z5160,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1971,Z6682,Z1971,Z1971⟩,Z2768,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4336 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,(R Z5501 u86 86),Z1362,Z1362⟩,⟨Z2235,Z7742,Z2235,Z2235⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),(R Z5864 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 (R u106 Z2362 106) 109),Z3488⟩,⟨⟨Z601,(R Z5010 u96 96),Z601,Z601⟩,⟨Z1838,Z6504,Z1838,Z1838⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨(R u84 Z1023 84),(R (R Z5220 u79 79) u86 86),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z2026 103),Z6798,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2841,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4425 u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1412,(R Z5579 u87 87),Z1412,Z1412⟩,⟨(R u106 Z2272 106),Z7809,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3244⟩,⟨⟨(R u106 Z500 106),(R (R Z4922 u79 79) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u109 (R u103 Z2422 103) 109),Z3534⟩,⟨⟨(R u16 Z682 16),(R Z5052 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1861,Z6550,Z1861,Z1861⟩,(R u49 Z2590 49),Z3800⟩,⟨⟨(R u29 Z1051 29),(R (R Z5243 u79 79) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R u72 Z2063 72) 103),(R Z6877 u64 64),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,(R u60 Z2957 60),(R Z4134 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4209 u79 79) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1261 29),(R (R Z5281 u79 79) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2178 106),Z7514,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3046 u124 124)⟩,⟨⟨Z266,(R (R Z4538 u96 96) u120 120),Z266,Z266⟩,⟨(R u29 Z1473 29),(R Z5698 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2312 45),Z3333⟩,⟨⟨Z547,(R Z4965 u86 86),Z547,Z547⟩,⟨(R Z1787 u39 39),(R Z6232 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2497 49),Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5122,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,Z6632,Z1949,Z1949⟩,Z2705,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4247 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R Z5441 u86 86),Z1327,Z1327⟩,⟨Z2212,Z7692,Z2212,Z2212⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4615,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1500,(R Z5742 u96 96),Z1500,Z1500⟩,(R u45 Z2331 45),Z3427⟩,⟨⟨Z573,(R Z4987 u120 120),Z573,Z573⟩,⟨Z1826,(R Z6400 u64 64),Z1826,Z1826⟩,(R u113 Z2521 113),Z3656⟩,⟨⟨Z936,(R Z5183 u120 120),Z936,Z936⟩,⟨Z1976,(R Z6686 u64 64),Z1976,Z1976⟩,(R (R Z2783 u86 86) u120 120),Z4052⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4354 u86 86) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,(R Z5527 u87 87),Z1375,Z1375⟩,⟨Z2241,Z7760,Z2241,Z2241⟩,Z3195⟩,⟨⟨Z471,(R Z4906 u86 86),Z471,Z471⟩,⟨(R u29 Z1556 29),Z5935,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2382,Z3496⟩,⟨⟨(R Z613 u80 80),Z5016,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1847,Z6515,Z1847,Z1847⟩,(R u113 Z2554 113),Z3761⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5225 u79 79) u87 87),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2030,Z6841,Z2030,Z2030⟩,(R (R Z2864 u24 24) u64 64),Z4099⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4450,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u60 Z1417 60),(R Z5598 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2279 106),Z7818,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3260⟩,⟨⟨(R u106 Z504 106),(R (R Z4926 u79 79) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6046,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u16 Z2450 16),Z3542⟩,⟨⟨(R Z720 u80 80),(R (R Z5059 u79 79) u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1866,(R Z6568 u64 64),Z1866,Z1866⟩,(R u113 Z2604 113),Z3825⟩,⟨⟨Z1114,(R Z5253 u79 79),Z1114,Z1114⟩,⟨(R u72 Z2071 72),Z7087,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2979,(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4170,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1120,(R (R Z5263 u79 79) u96 96),Z1120,Z1120⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7285,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2999⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4496,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u60 Z1426 60),(R Z5607 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),Z7844,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z519,(R (R Z4933 u79 79) u120 120),Z519,Z519⟩,⟨Z1735,(R Z6168 u64 64),Z1735,Z1735⟩,Z2473,Z3574⟩,⟨⟨(R u16 Z778 16),(R Z5064 u79 79),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1871,Z6582,Z1871,Z1871⟩,(R u113 Z2616 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4218 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R Z5301 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2184 106),Z7541,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3051⟩,⟨⟨(R u72 Z286 72),(R Z4550 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1485 93),(R (R Z5713 u96 96) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2317 109),Z3352⟩,⟨⟨(R Z561 u79 79),(R Z4970 u87 87),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1800,Z6260,Z1800,Z1800⟩,(R u113 Z2509 113),Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5139 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1961,Z6654,Z1961,Z1961⟩,Z2737,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4315 u86 86) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1354,(R (R (R Z5460 u86 86) u96 96) u120 120),Z1354,Z1354⟩,⟨Z2220,(R Z7726 u64 64),Z2220,Z2220⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4694 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u29 Z1505 29),(R (R Z5749 u96 96) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2339 45),Z3456⟩,⟨⟨(R u16 Z582 16),(R Z4998 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1831,Z6428,Z1831,Z1831⟩,(R u49 Z2526 49),Z3679⟩,⟨⟨(R u84 Z972 84),(R (R Z5210 u79 79) u86 86),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z2016 103),(R Z6700 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2794,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4366 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1396,(R (R (R Z5538 u87 87) u96 96) u120 120),Z1396,Z1396⟩,⟨(R u60 Z2250 60),Z7771,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3211⟩,⟨⟨(R u106 Z489 106),Z4911,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1567 29),Z5992,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2395 45),Z3505⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5025 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1852,(R Z6532 u64 64),Z1852,Z1852⟩,Z2575,Z3767⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5233 u79 79) u87 87),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6856,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u113 Z2921 113),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4187,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R Z5268 u79 79),Z1167,Z1167⟩,⟨(R u106 Z2164 106),Z7350,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u84 Z187 84),(R Z4518 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1442,Z5645,Z1442,Z1442⟩,(R u45 Z2301 45),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z531,(R Z4953 u86 86),Z531,Z531⟩,⟨Z1751,Z6204,Z1751,Z1751⟩,(R Z2484 u80 80),Z3591⟩,⟨⟨(R u16 Z784 16),(R Z5071 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6596,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2633 60),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4231 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1310,(R Z5306 u79 79),Z1310,Z1310⟩,⟨(R u106 Z2188 106),(R Z7545 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3061 60)⟩,⟨⟨Z314,Z4602,Z314,Z314⟩,⟨(R u93 Z1489 93),(R Z5720 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),Z3359⟩,⟨⟨Z565,(R Z4977 u87 87),Z565,Z565⟩,⟨Z1819,Z6284,Z1819,Z1819⟩,(R u113 Z2513 113),Z3642⟩,⟨⟨Z900,(R Z5146 u96 96),Z900,Z900⟩,⟨Z1967,Z6674,Z1967,Z1967⟩,Z2749,Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4328 u86 86) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1358,(R Z5476 u86 86),Z1358,Z1358⟩,⟨Z2225,Z7734,Z2225,Z2225⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z408 1),Z4704,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),(R Z5803 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2359 109),Z3465⟩,⟨⟨Z594,(R Z5006 u96 96),Z594,Z594⟩,⟨Z1835,(R Z6448 u64 64),Z1835,Z1835⟩,(R u49 Z2531 49),Z3722⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5216 u79 79) u86 86),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u103 Z2023 103),(R Z6712 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u103 Z2827 103),Z4074⟩⟩,⟨⟨⟨Z139,(R Z4402 u87 87),Z139,Z139⟩,⟨Z1409,(R Z5554 u87 87),Z1409,Z1409⟩,⟨(R u60 Z2261 60),Z7797,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z497,(R Z4917 u120 120),Z497,Z497⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6010,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u109 Z2411 109),Z3530⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5047 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1856,Z6544,Z1856,Z1856⟩,(R u49 Z2587 49),Z3794⟩,⟨⟨(R u84 Z1039 84),(R Z5238 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z2058 103),Z6872,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2946,(R Z4123 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4198 u79 79) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R Z5276 u79 79),Z1254,Z1254⟩,⟨(R u106 Z2175 106),(R Z7394 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3042⟩,⟨⟨Z244,(R Z4534 u96 96),Z244,Z244⟩,⟨(R u29 Z1468 29),(R (R Z5659 u96 96) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2306 45),Z3325⟩,⟨⟨Z541,(R Z4961 u86 86),Z541,Z541⟩,⟨(R u106 Z1756 106),Z6216,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2490 49),Z3614⟩,⟨⟨(R u16 Z793 16),(R (R Z5104 u87 87) u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1945,Z6610,Z1945,Z1945⟩,(R (R Z2675 u120 120) u124 124),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4238 u79 79) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,(R (R Z5426 u86 86) u87 87),Z1321,Z1321⟩,⟨Z2209,Z7624,Z2209,Z2209⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4607 u120 120),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1495 93),(R Z5738 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2326 109),Z3413⟩,⟨⟨Z569,Z4981,Z569,Z569⟩,⟨Z1823,Z6372,Z1823,Z1823⟩,(R u113 Z2517 113),Z3651⟩,⟨⟨(R u84 Z923 84),(R Z5161 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1972,Z6683,Z1972,Z1972⟩,Z2777,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4350 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,(R Z5502 u86 86),Z1368,Z1368⟩,⟨Z2236,Z7743,Z2236,Z2236⟩,(R Z3181 u64 64)⟩,⟨⟨Z455,(R Z4714 u120 120),Z455,Z455⟩,⟨(R u93 Z1536 93),(R Z5865 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2363 109),Z3489⟩,⟨⟨Z605,(R Z5011 u96 96),Z605,Z605⟩,⟨Z1839,Z6508,Z1839,Z1839⟩,(R u113 Z2551 113),Z3758⟩,⟨⟨(R u84 Z1024 84),(R (R Z5221 u79 79) u86 86),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z2027 103),Z6809,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2846,Z4081⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4426 u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1413,(R Z5580 u87 87),Z1413,Z1413⟩,⟨Z2273,Z7810,Z2273,Z2273⟩,Z3245⟩,⟨⟨(R u106 Z501 106),(R (R Z4923 u79 79) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2435,Z3536⟩,⟨⟨Z696,(R Z5053 u120 120),Z696,Z696⟩,⟨Z1862,Z6552,Z1862,Z1862⟩,(R u49 Z2591 49),Z3801⟩,⟨⟨(R u29 Z1057 29),(R Z5245 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6951,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,(R u60 Z2959 60),(R Z4145 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4210 u79 79) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1278,(R Z5283 u79 79),Z1278,Z1278⟩,⟨(R u106 Z2179 106),Z7523,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3047 u124 124)⟩,⟨⟨Z267,(R (R Z4539 u96 96) u120 120),Z267,Z267⟩,⟨(R u29 Z1474 29),Z5700,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2313 109),Z3335⟩,⟨⟨Z548,(R Z4966 u87 87),Z548,Z548⟩,⟨(R Z1788 u39 39),Z6244,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2505 49),Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5127 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,Z6634,Z1950,Z1950⟩,(R u113 Z2708 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R (R Z5454 u86 86) u96 96),Z1330,Z1330⟩,⟨Z2214,Z7707,Z2214,Z2214⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u72 Z380 72),Z4616,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1501 29),(R (R Z5743 u96 96) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2332 45),Z3434⟩,⟨⟨Z574,Z4989,Z574,Z574⟩,⟨Z1827,Z6408,Z1827,Z1827⟩,Z2522,Z3671⟩,⟨⟨(R Z957 u20 20),Z5185,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2004 103),(R Z6687 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R Z2784 u86 86) u120 120),(R Z4053 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4356 u86 86) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1380,(R (R Z5532 u87 87) u96 96),Z1380,Z1380⟩,⟨Z2242,Z7761,Z2242,Z2242⟩,Z3199⟩,⟨⟨(R Z483 u42 42),(R Z4907 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u45 Z2383 45),Z3498⟩,⟨⟨(R Z614 u80 80),(R Z5017 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1848,Z6516,Z1848,Z1848⟩,(R u113 Z2555 113),Z3762⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5226 u79 79) u87 87),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2041,Z6842,Z2041,Z2041⟩,(R (R Z2865 u24 24) u64 64),Z4103⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4451,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1419,(R Z5599 u96 96),Z1419,Z1419⟩,⟨(R u106 Z2281 106),Z7825,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3261⟩,⟨⟨Z506,(R Z4927 u79 79),Z506,Z506⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6062,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u16 Z2453 16),Z3555⟩,⟨⟨(R Z721 u80 80),(R Z5060 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1867,Z6570,Z1867,Z1867⟩,(R u113 Z2605 113),Z3826⟩,⟨⟨(R Z1116 u24 24),(R (R Z5254 u79 79) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u72 Z2074 72),Z7161,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u106 Z2989 106),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4171,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z5264 u79 79) u96 96) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7286 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4514 u96 96),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u60 Z1429 60),Z5612,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),(R Z7845 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z522,(R Z4935 u79 79),Z522,Z522⟩,⟨(R Z1736 u42 42),Z6184,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2478,Z3575⟩,⟨⟨(R u16 Z780 16),(R Z5067 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u45 Z1879 45),Z6584,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2617 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,(R Z5302 u79 79),Z1304,Z1304⟩,⟨(R u106 Z2185 106),Z7542,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u72 Z288 72),(R Z4551 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1486 93),(R Z5715 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),Z3353⟩,⟨⟨Z562,(R Z4973 u87 87),Z562,Z562⟩,⟨(R u103 Z1809 103),Z6270,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2510 113),Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5142 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,Z6664,Z1962,Z1962⟩,Z2738,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4319 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1355,(R (R Z5462 u86 86) u96 96),Z1355,Z1355⟩,⟨Z2222,(R Z7729 u64 64),Z2222,Z2222⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4696 u120 120),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1506 29),Z5756,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 (R u106 Z2356 106) 109),Z3460⟩,⟨⟨(R u16 Z583 16),Z5000,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1832,Z6430,Z1832,Z1832⟩,(R u49 Z2527 49),Z3691⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5211 u79 79) u86 86) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u103 Z2019 103),Z6703,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2796,(R Z4063 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4367 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,(R (R Z5541 u87 87) u96 96),Z1406,Z1406⟩,⟨Z2251,(R Z7775 u64 64),Z2251,Z2251⟩,(R Z3232 u64 64)⟩,⟨⟨Z491,Z4912,Z491,Z491⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2398 45),Z3506⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5027,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1853,Z6534,Z1853,Z1853⟩,(R u49 Z2576 49),Z3773⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5234 u79 79) u87 87),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6857,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u113 Z2933 113),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4194 u79 79) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),(R Z5272 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u106 Z2166 106),Z7351,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3018⟩,⟨⟨(R u1 Z195 1),(R Z4519 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1447 84),Z5646,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2303 45),Z3318⟩,⟨⟨Z533,(R (R Z4955 u86 86) u96 96),Z533,Z533⟩,⟨(R u106 Z1752 106),Z6208,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2485 u80 80),Z3594⟩,⟨⟨(R u16 Z787 16),(R Z5072 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6600 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z2636 60),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4234 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1311,(R (R Z5308 u79 79) u120 120),Z1311,Z1311⟩,⟨Z2189,Z7559,Z2189,Z2189⟩,(R u60 Z3062 60)⟩,⟨⟨Z317,Z4603,Z317,Z317⟩,⟨(R u93 Z1491 93),(R (R Z5721 u96 96) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2323 109),Z3382⟩,⟨⟨(R u16 Z566 16),(R Z4978 u87 87),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1820,Z6288,Z1820,Z1820⟩,(R u113 Z2514 113),Z3644⟩,⟨⟨Z901,(R Z5147 u96 96),Z901,Z901⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,Z2750,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4334 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1359,(R Z5479 u86 86),Z1359,Z1359⟩,⟨Z2230,Z7735,Z2230,Z2230⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z429,Z4706,Z429,Z429⟩,⟨(R u29 Z1510 29),(R Z5807 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 (R u106 Z2360 106) 109),Z3469⟩,⟨⟨Z599,(R Z5007 u96 96),Z599,Z599⟩,⟨Z1836,Z6496,Z1836,Z1836⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5217 u79 79) u86 86),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z2024 103),Z6766,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u103 Z2830 103),(R Z4078 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4414 u87 87),Z141,Z141⟩,⟨Z1410,(R Z5558 u87 87),Z1410,Z1410⟩,⟨(R u106 Z2269 106),Z7803,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3237⟩,⟨⟨(R u106 Z498 106),Z4919,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u16 Z1618 16),Z6012,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u109 (R u103 Z2419 103) 109),Z3531⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5049,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1857,Z6546,Z1857,Z1857⟩,(R u49 Z2588 49),Z3795⟩,⟨⟨(R u29 Z1044 29),(R Z5241 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6875,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,(R u60 Z2947 60),(R Z4124 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4202 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z5279 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2176 106),(R Z7397 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3043⟩,⟨⟨Z247,(R Z4535 u96 96),Z247,Z247⟩,⟨(R u29 Z1469 29),(R Z5661 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2307 45),Z3327⟩,⟨⟨Z542,(R (R Z4962 u86 86) u120 120),Z542,Z542⟩,⟨Z1761,Z6220,Z1761,Z1761⟩,(R u49 Z2493 49),Z3615⟩,⟨⟨(R u16 Z796 16),(R Z5110 u87 87),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1947,Z6620,Z1947,Z1947⟩,Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4239 u79 79) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,(R (R Z5432 u86 86) u96 96),Z1322,Z1322⟩,⟨Z2210,Z7625,Z2210,Z2210⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4608 u120 120),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1498 93),(R (R Z5739 u96 96) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2328 109),Z3417⟩,⟨⟨(R u16 Z570 16),Z4982,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1824,Z6382,Z1824,Z1824⟩,(R u113 Z2518 113),Z3653⟩,⟨⟨(R u84 Z924 84),Z5178,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1974,Z6684,Z1974,Z1974⟩,(R Z2781 u120 120),Z4050⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4351 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R (R Z5510 u87 87) u96 96),Z1369,Z1369⟩,⟨Z2237,Z7748,Z2237,Z2237⟩,(R Z3182 u64 64)⟩,⟨⟨Z459,(R Z4716 u120 120),Z459,Z459⟩,⟨(R u29 Z1554 29),Z5868,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2364 109),Z3493⟩,⟨⟨Z607,Z5012,Z607,Z607⟩,⟨Z1845,Z6512,Z1845,Z1845⟩,(R u113 Z2552 113),Z3759⟩,⟨⟨(R u84 Z1025 84),(R (R Z5222 u79 79) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2028 103),Z6839,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2852,Z4086⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4427 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1414,(R Z5587 u96 96),Z1414,Z1414⟩,⟨Z2275,(R Z7811 u64 64),Z2275,Z2275⟩,Z3246⟩,⟨⟨Z502,(R Z4924 u79 79),Z502,Z502⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u16 Z2442 16),Z3538⟩,⟨⟨(R Z718 u80 80),Z5056,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1863,Z6560,Z1863,Z1863⟩,(R u113 Z2602 113),Z3803⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5246 u79 79),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2067,Z7029,Z2067,Z2067⟩,(R u60 Z2961 60),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4211 u79 79) u96 96),Z35,Z35⟩,⟨(R u93 Z1281 93),(R Z5284 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2180 106),Z7531,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u72 Z275 72),(R Z4546 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1477 29),(R Z5708 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2314 109),Z3337⟩,⟨⟨Z558,(R Z4967 u87 87),Z558,Z558⟩,⟨Z1789,Z6251,Z1789,Z1789⟩,(R u113 Z2506 113),Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5133,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1951,Z6644,Z1951,Z1951⟩,(R u113 Z2713 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1347,(R (R Z5455 u86 86) u96 96),Z1347,Z1347⟩,⟨Z2215,Z7718,Z2215,Z2215⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4619,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1502 29),(R Z5745 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2333 45),Z3451⟩,⟨⟨(R u16 Z576 16),(R Z4991 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1828,Z6412,Z1828,Z1828⟩,(R u49 Z2523 49),Z3672⟩,⟨⟨(R Z959 u20 20),Z5186,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z2009 103),(R Z6688 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R Z2786 u86 86) u120 120),(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,(R (R Z5533 u87 87) u96 96),Z1383,Z1383⟩,⟨Z2247,(R Z7762 u64 64),Z2247,Z2247⟩,Z3207⟩,⟨⟨(R Z485 u42 42),Z4908,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u29 Z1564 29),Z5968,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2385 45),Z3500⟩,⟨⟨(R Z616 u80 80),Z5019,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1849,Z6520,Z1849,Z1849⟩,(R u113 Z2556 113),Z3763⟩,⟨⟨(R u84 Z1029 84),(R (R Z5229 u79 79) u87 87),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2042,Z6848,Z2042,Z2042⟩,(R (R Z2866 u24 24) u64 64),Z4104⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4452,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u60 Z1420 60),(R Z5603 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2283 106),(R Z7826 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3263⟩,⟨⟨Z512,(R Z4928 u79 79),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6082,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2456 u64 64),Z3564⟩,⟨⟨Z722,(R Z5061 u79 79),Z722,Z722⟩,⟨Z1868,Z6576,Z1868,Z1868⟩,(R u113 Z2612 113),Z3827⟩,⟨⟨(R Z1117 u24 24),(R (R Z5258 u79 79) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2095 45),Z7165,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2990,Z4155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22892 ok22892)
