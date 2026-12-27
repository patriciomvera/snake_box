import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s36486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 131953275027624) (lf 810743593928343568) (lf 131953275027624) (lf 131953275027624)) (node (lf 16577650899) (lf 9371864822732938641460) (lf 16577650899) (lf 16577650899)) (node (lf 141303419363537) (lf 936856480001851400) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 909820592747806859) (lf 107213926793232) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1564843) (lf 1144050653250650128) (lf 1564843) (lf 1564843)) (node (lf 193520556802128) (lf 9150539935839179931724) (lf 193520556802128) (lf 193520556802128)) (node (lf 69827109511223) (lf 936839987327189014) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 1135014320024813612) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 1080956277062631464) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1130531059214909452) (lf 16577781927) (lf 16577781927)) (node (lf 9445872513899808129212) (lf 140753059053672) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127555161366692) (lf 1144026466477916236) (lf 127555161366692) (lf 127555161366692)) (node (lf 7449862215) (lf 7527082325669036064814) (lf 7449862215) (lf 7449862215)) (node (lf 110016824881924623630434348) (lf 1130531062973005892) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 3557187605) (lf 98962489376784) (lf 3557187605) (lf 3557187605)) (node (lf 778333) (lf 9372026952319524274228) (lf 778333) (lf 778333)) (node (lf 9445818464107209818288) (lf 882782497342128140) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 112159649513604) (lf 13087014928) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341871) (lf 7527055300772736909352) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1135023662652194900) (lf 1892515) (lf 1892515)) (node (lf 136905775308983) (lf 1098987168514752534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 918833290969448500) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 8855220876281263800364) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 138001863180308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002361) (lf 1153049061244076102) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351139264859291684) (lf 1135024764781297750) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6510223377) (lf 9371765740242601426990) (lf 6510223377) (lf 6510223377)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 963880277192015888) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 954863183003811894) (lf 2056395) (lf 2056395)) (node (lf 68727329415221) (lf 1153029266142167052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224988445433233416) (lf 918826688060915747) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1728707) (lf 9371756729744811786280) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1135039055815114848) (lf 7852564517) (lf 7852564517)) (node (lf 8121147509) (lf 8560226089090658467876) (lf 8121147509) (lf 8121147509))) (node (node (lf 96218610196615) (lf 1144021519816441908) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710733) (lf 7822239236948668891180) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 138004682096662) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 1153056760912593012) (lf 3318163) (lf 3318163))) (node (node (lf 8707709976289488437388) (lf 1135039058432458864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 9150548926545760272430) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1130538762775740532) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 450601) (lf 1117009263874179088) (lf 450601) (lf 450601)) (node (lf 138553297895628) (lf 9372026953419035902006) (lf 138553297895628) (lf 138553297895628)) (node (lf 136905641205941) (lf 1153049057485979662) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252030384766599174) (lf 878297596391964716) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8412670170696942895236) (lf 9298059825442386935848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 138002668584968) (lf 7047274567) (lf 7047274567)) (node (lf 1024123) (lf 1153049059096592422) (lf 1024123) (lf 1024123))) (node (node (lf 2751782921) (lf 918844288233209928) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 9371900847131911159852) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819)) (lf 3408145)) (node (node (lf 131403519221903) (lf 92365419511824) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544200348022960848916) (lf 7896026217641687826484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144046262788341934) (lf 936838887815544840) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 3691405331) (lf 954858784151683088) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553951430) (lf 9371900851529957670964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057856721) (lf 936857579513495560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5167489035) (lf 107214463729680) (lf 5167489035) (lf 5167489035)) (node (lf 2056363) (lf 6715389554328785485864) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 9150548943038434689100) (lf 827427) (lf 827427)) (node (lf 65428660084791) (lf 1098969576328445974) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150666016837537234984) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 140754333827084) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093884496544902529086) (lf 140753998577782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 90068884478223274941366282) (lf 116559172075604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879407054862) (lf 8855247898978539700270) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 7852171301) (lf 1144013269854748688) (lf 7852171301) (lf 7852171301)) (node (lf 778315) (lf 7896107283534492270646) (lf 778315) (lf 778315)) (node (lf 7986913395) (lf 792724803277864972) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 138549404860432) (lf 1171471) (lf 1171471)) (node (lf 1564847) (lf 8855220874082240544808) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 9372062998708729348180) (lf 1990851) (lf 1990851)) (node (lf 140204310323415) (lf 140753058463766) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412490009117514285188) (lf 963869287243235380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 6715425585324827770924) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 138004547862548) (lf 136905372803303) (lf 136905372803303)) (node (lf 1157564759124410608) (lf 9076861048134287851600) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 130303739125901) (lf 131948912312387) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 7896125293534955274286) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 1130534363923857512) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522863))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 7986405415) (lf 1135017065582231568) (lf 7986405415) (lf 7986405415)) (node (lf 6510321741) (lf 9371900852629469298742) (lf 6510321741) (lf 6510321741)) (node (lf 66528305913909) (lf 9076861010750892507148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1204243) (lf 92365419511843) (lf 1204243) (lf 1204243)) (node (lf 97926681079912863791333380) (lf 7896026211044618059816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1144052852273938528) (lf 15638241477) (lf 15638241477)) (node (lf 141303956300021) (lf 9076734923155465437220) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127004935774343) (lf 963877534855512118) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 1130494776941264932) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3449251)) (node (node (lf 34637770711055) (lf 1144050655733727352) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 1116988373153349678) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 936825693675814920) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 991285) (lf 1080981565829988368) (lf 991285) (lf 991285)) (node (lf 8523620447) (lf 8855355999663247949896) (lf 8523620447) (lf 8523620447)) (node (lf 139104664330421) (lf 134152230699028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033059334) (lf 878301994438541356) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4899528711) (lf 918826689403387944) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 138005084798984) (lf 7449927719) (lf 7449927719)) (node (lf 2056435) (lf 1044942877501489220) (lf 2056435) (lf 2056435))) (node (node (lf 7046766629) (lf 1117002671837872200) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 9298122878036193493036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613)) (lf 3195157)) (node (node (lf 7010555477762724118670) (lf 1144006672784883728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832804037) (lf 9297978767246163886132) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946257) (lf 96768163627016) (lf 62129856946257) (lf 62129856946257)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 1116988373152940048) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 9298122882434240004148) (lf 16711868617) (lf 16711868617)) (node (lf 132507057660081) (lf 1071971067906097160) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42334217707533) (lf 109964249595920) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091053) (lf 7895981175048344272936) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1135019264605683788) (lf 1892581) (lf 1892581)) (node (lf 113038991888536552793096246) (lf 114361021104150) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414894044026257412) (lf 95668451147822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 9372062974519473537064) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 1130511268139532302) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358953199) (lf 8560226106682844512324) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745452171) (lf 1117009266760155220) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 7379517380278345973806) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 1130533262130511942) (lf 130307900154029) (lf 130307900154029)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 963870381587218448) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 9298059833138968330294) (lf 1810643) (lf 1810643)) (node (lf 16443662515) (lf 936845488912203788) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 774711497837576227) (lf 3154255887) (lf 3154255887)) (node (lf 1597507) (lf 6715425583125804515368) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1135024762163822678) (lf 7315726437) (lf 7315726437)) (node (lf 9372063017957968363734) (lf 8560036937906308562980) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724216359) (lf 98962489499700) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 17181925396) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304291852528) (lf 1153056758496673872) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 103915460010125) (lf 136352529055840) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843385361) (lf 9371864819434403758126) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 1130534364192292972) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211577))) (node (node (node (lf 2617434119) (lf 3342711) (lf 2617434119) (lf 2617434119)) (node (lf 135802505322663) (lf 112156629106704) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 9298122883533751631926) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028083) (lf 936826793187524622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 1080956277062172707) (lf 14161436819) (lf 14161436819)) (node (lf 125907840344261) (lf 9297978760649094119464) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 137998238859272) (lf 15906676901) (lf 15906676901)) (node (lf 17249018103) (lf 936845490657034278) (lf 17249018103) (lf 17249018103))) (node (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724082885) (lf 9371846803936382615596) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 1130531060825522212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178761)) (node (node (lf 11142328850567594852390) (lf 774711497837576208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 9298239972726016966702) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 140747017928712) (lf 132507192058031) (lf 132507192058031)) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 3473791) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1007679) (lf 131948912312336) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 9371900862525073948744) (lf 17114587351) (lf 17114587351)) (node (lf 9298276040563618382004) (lf 936857579513495572) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 156136825323532) (lf 954857689941966892) (lf 156136825323532) (lf 156136825323532)) (node (lf 98531217821732469624815622) (lf 9371864816135868874792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 137998104690700) (lf 16040927463) (lf 16040927463)) (node (lf 1711436586065756268) (lf 140750777352262) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 128104447402149) (lf 963882483530252364) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 1135001672419639340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 138004279984232) (lf 68727060930661) (lf 68727060930661)) (lf 3162391)) (node (node (lf 8781505959783715618958) (lf 918828887084204048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 9150485879449511854132) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 1062940778772611080) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 900818886352863248) (lf 16308920467) (lf 16308920467)) (node (lf 1745097) (lf 1135006070466150452) (lf 1745097) (lf 1745097)) (node (lf 141303419117745) (lf 1108015258624950280) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81000834017446539126980612) (lf 116561319460880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516143) (lf 9297933724652820332584) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 963886874932985940) (lf 1876131) (lf 1876131)) (node (lf 140204444672215) (lf 936857579513495574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 1144009973803499566) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532530700077006856) (lf 7527055302971760164908) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129453998121) (lf 137999715434516) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106302) (lf 1153052359644790852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1417261) (lf 117654187327523) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 819750796135940142) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091597) (lf 140754334302278) (lf 139104396091597) (lf 139104396091597)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 134153036538034) (lf 1135007169977434128) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827019) (lf 918834385984782390) (lf 1827019) (lf 1827019)) (node (lf 9224480056519836713138) (lf 1107982274752593932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 810740302842593320) (lf 9346855575561) (lf 9346855575561)) (node (lf 680003) (lf 7896017203845363302440) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9298276023513268551766) (lf 7852630117) (lf 7852630117)) (node (lf 9372063017957162926262) (lf 1044931881579905060) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811084653856798556166) (lf 1135006073083625524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 138001997414422) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195139) (lf 1153056760107286632) (lf 3195139) (lf 3195139))) (node (node (lf 8707709976289488486564) (lf 139648916504672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131955422757064) (lf 9298113871936450363438) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211047) (lf 140754334613612) (lf 7584211047) (lf 7584211047)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 135252212596902) (lf 1144026463994478608) (lf 135252212596902) (lf 135252212596902)) (node (lf 1024093) (lf 1135007169977778230) (lf 1024093) (lf 1024093)) (node (lf 134706483601589) (lf 936845489046421518) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3556941829) (lf 1144006675268616232) (lf 3556941829) (lf 3556941829)) (node (lf 117111747289221) (lf 7896107275837910876200) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 137999849668616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16712114409) (lf 7674728331454972461094) (lf 16712114409) (lf 16712114409))) (node (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 1130511269750145062) (lf 7315742763) (lf 7315742763)) (lf 3326217)) (node (node (lf 97318524510351) (lf 900812289282998288) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327135158341) (lf 9372080992216517935150) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788374758) (lf 91262015422472) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3342661))) (node (node (node (lf 9597722763) (lf 107214463729699) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 1117024657037197328) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 9150666034429723279432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2023543) (lf 936838887815544854) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 94564442988588) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 9298113868637915480104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1130511268005314572) (lf 16577847527) (lf 16577847527)) (node (lf 141304224653533) (lf 1098992670099800144) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1044931881915957412) (lf 1080976071694614604) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436399631) (lf 9372062976718496792620) (lf 5436399631) (lf 5436399631)) (node (lf 68726792429613) (lf 138005219508342) (lf 68726792429613) (lf 68726792429613)) (lf 3326231)) (node (node (lf 132503030849705) (lf 1080958476085461008) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672326) (lf 918833286473154612) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107185) (lf 114361021104136) (lf 132507192107185) (lf 132507192107185)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 131953275011240) (lf 819750793317302288) (lf 131953275011240) (lf 131953275011240)) (node (lf 14967038151) (lf 954862083492184116) (lf 14967038151) (lf 14967038151)) (node (lf 141303419363505) (lf 1044942872669356040) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 95668450738192) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 1144052852273938448) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 9371900864724097204300) (lf 843877) (lf 843877)) (node (lf 66528440148023) (lf 1044926379994693654) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1116985074618466344) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959)) (node (lf 9335178535360133824700) (lf 1108015262517346412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 7449665551) (lf 7822230230848925761582) (lf 7449665551) (lf 7449665551)) (node (lf 110016824868412175078228012) (lf 1130533261996294212) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 1080962874132037648) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 9298276004821570879540) (lf 761931) (lf 761931)) (node (lf 9445818464106941382832) (lf 936825693675880460) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 918828891447050372) (lf 131954482479120) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819292335) (lf 7822203205952626606120) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1144030862041153620) (lf 1990891) (lf 1990891)) (node (lf 140204310421719) (lf 1107994367903711254) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229436549) (lf 918841538447507508) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 9150368781461153497132) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 138001997414420) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002353) (lf 9076861042636729712710) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351139264859291660) (lf 1135024766928781398) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7583965201) (lf 7527172397661583638574) (lf 7583965201) (lf 7583965201)) (node (lf 130307497500845) (lf 1130538760359821392) (lf 130307497500845) (lf 130307497500845)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 3691405351) (lf 109957605818384) (lf 3691405351) (lf 3691405351)) (node (lf 1126021967398977738) (lf 8855392018564662329398) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 68727597867109) (lf 7674737324360576057356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1225023080250851340) (lf 918826693899681832) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1613893) (lf 7379517376979811090472) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1144046255204073568) (lf 6778560549) (lf 6778560549)) (node (lf 8121147497) (lf 8707800041680603316260) (lf 8121147497) (lf 8121147497))) (node (node (lf 127005338443943) (lf 900827140072210486) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162629) (lf 7896026213243641315372) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 138005084798998) (lf 132506789159081) (lf 132506789159081)) (lf 3326211)) (node (node (lf 1433647) (lf 1135039060579942512) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 9298122879135705120814) (lf 5839167571) (lf 5839167571)) (node (lf 8523735147) (lf 140754334679156) (lf 8523735147) (lf 8523735147)) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (node (lf 991287) (lf 1135023662652096528) (lf 991287) (lf 991287)) (node (lf 1826911) (lf 9372062982216054931510) (lf 1826911) (lf 1826911)) (node (lf 136905641074869) (lf 9076861011850404134926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047976952643590) (lf 810742501865848876) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8412670172895966150788) (lf 9371846801737359360040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 138004279394312) (lf 7047274535) (lf 7047274535)) (node (lf 1040507) (lf 9076861025044543668262) (lf 1040507) (lf 1040507))) (node (node (lf 7046766631) (lf 954873085252239432) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 963864884700430380) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787)) (lf 3457297)) (node (node (lf 96218744414351) (lf 1080956277062172688) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 819754094670823476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712696983726) (lf 1044925280483049480) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7717969971) (lf 963865983540641808) (lf 7717969971) (lf 7717969971)) (node (lf 14430150857) (lf 963869282746941492) (lf 14430150857) (lf 14430150857)) (node (lf 132507057856689) (lf 1044943972181000200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140957189) (lf 100066497314832) (lf 1140957189) (lf 1140957189)) (node (lf 1126004373065187498) (lf 7379472340983537303592) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876611) (lf 9371909871923351961676) (lf 876611) (lf 876611)) (node (lf 69826975162423) (lf 1107976775717404694) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 9298239969427482083368) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 137998238924814) (lf 62129454243913) (lf 62129454243913)) (node (lf 14093884496544902398014) (lf 7674737355146901635140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745468587) (lf 116554675683395) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407022094) (lf 9150395804158429397038) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 132507057873069) (lf 140754334285892) (lf 132507057873069) (lf 132507057873069)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 7852171285) (lf 900819985864507408) (lf 7852171285) (lf 7852171285)) (node (lf 680011) (lf 900819987475267638) (lf 680011) (lf 680011)) (node (lf 7852679219) (lf 7674593209172499939340) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 138551552344080) (lf 1140973579) (lf 1140973579)) (node (lf 17114325167) (lf 9150368779262130241576) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 9372081013107238862932) (lf 1990819) (lf 1990819)) (node (lf 140204310323383) (lf 1108015258624950294) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526037914533249156) (lf 963877534721294388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 7379508371979579588652) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 138004682096660) (lf 132506789404873) (lf 132506789404873)) (node (lf 1157564759124410608) (lf 1153051260938453072) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 103915728511141) (lf 131954482479200) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418129) (lf 918829987938271278) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1130537662458789992) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309875))) (node (node (node (lf 1543577607) (lf 3342709) (lf 1543577607) (lf 1543577607)) (node (lf 7986405399) (lf 1144024264971190288) (lf 7986405399) (lf 7986405399)) (node (lf 8389402717) (lf 963870382258569270) (lf 8389402717) (lf 8389402717)) (node (lf 68727329300565) (lf 747675606019391502) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1543675923) (lf 92369916264488) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115941660810297348) (lf 819747497601056808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9372081028500401651824) (lf 15638241445) (lf 15638241445)) (node (lf 136905775554793) (lf 1153035864822644772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 100066497658934) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947140) (lf 900814489917128748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 138000521789476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3482023)) (node (node (lf 61027123585063) (lf 1144050657881211000) (lf 61027123585063) (lf 61027123585063)) (node (lf 16309199059) (lf 1135002771931267118) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 738668406630367240) (lf 140203907735787) (lf 140203907735787)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 991273) (lf 1117010363385823248) (lf 991273) (lf 991273)) (node (lf 778327) (lf 9150503904843137646664) (lf 778327) (lf 778327)) (node (lf 134705544077493) (lf 17181310996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 19059081228) (lf 900827139401121836) (lf 19059081228) (lf 19059081228)) (node (lf 6912925767) (lf 8855355982071061905448) (lf 6912925767) (lf 6912925767)) (node (lf 7986798663) (lf 138005219033096) (lf 7986798663) (lf 7986798663)) (node (lf 2056427) (lf 140750643134532) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 1135017070347386952) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 9371909854331165917228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 138001864065092) (lf 68727060930667) (lf 68727060930667)) (lf 3277077)) (node (node (lf 8781505959783715651750) (lf 783720896249823248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482325) (lf 9371765743541136310324) (lf 16443482325) (lf 16443482325)) (node (lf 62129856913489) (lf 891803990382395400) (lf 62129856913489) (lf 62129856913489)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 16308936883) (lf 1135002771930857488) (lf 16308936883) (lf 16308936883)) (node (lf 1761481) (lf 9371909858729212428340) (lf 1761481) (lf 1761481)) (node (lf 141303419314385) (lf 140751447654408) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3020005381) (lf 112161125400592) (lf 3020005381) (lf 3020005381)) (node (lf 138551150149804) (lf 774711501327269928) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925349) (lf 1144026463994642508) (lf 1925349) (lf 1925349)) (node (lf 140204444672243) (lf 135251742343190) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413531813) (lf 107214061436974) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 9372080988917983051816) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 1130531059349127182) (lf 57731139051561) (lf 57731139051561)) (node (lf 140204310388959) (lf 1153035866970128452) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15772016811) (lf 1135023665269669972) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 7527091332868290822190) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091621) (lf 1130534361642156102) (lf 139104396091621) (lf 139104396091621)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460773) (lf 100062001020944) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 9371846809433940754486) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 1044931879969292300) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 7379508369780556333096) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1144031961552781398) (lf 7852597349) (lf 7852597349)) (node (lf 9372063017957968363702) (lf 8707610890496253411364) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30239724199943) (lf 107214464090164) (lf 30239724199943) (lf 30239724199943)) (node (lf 630859) (lf 810742497369554988) (lf 630859) (lf 630859)) (node (lf 128108608430249) (lf 137999849668630) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304157634800) (lf 9076861061328427384936) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 130304812884133) (lf 138549404860512) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192721) (lf 7896161322331974303790) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999)) (lf 3277113))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (node (lf 104465887019174) (lf 1080976068271767568) (lf 104465887019174) (lf 104465887019174)) (node (lf 761941) (lf 9371909859828724056118) (lf 761941) (lf 761941)) (node (lf 136905641320629) (lf 7674584203072756809742) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14094319763) (lf 1080971124227833896) (lf 14094319763) (lf 14094319763)) (node (lf 112713432342661) (lf 9371765736944066543656) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 16844488712) (lf 16443547845) (lf 16443547845)) (node (lf 16712130793) (lf 1044931881714122790) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486285992611741450374) (lf 1116992774085738550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323595) (lf 7896125292435443646508) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 1130537657895387172) (lf 1925227) (lf 1925227)) (lf 3211529)) (node (node (lf 11142328842320922066958) (lf 783718697226534928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309182611) (lf 9372026949020989390894) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 107756703088648) (lf 140203907735727) (lf 140203907735727)) (lf 3227973))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 136347495694352) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 1080973869248675912) (lf 1827031) (lf 1827031)) (node (lf 9150688575524852891828) (lf 140751447654420) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1564815) (lf 954870334929666092) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 954855486422417448) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 137998104707084) (lf 16577798375) (lf 16577798375)) (node (lf 1711436586065756252) (lf 1044949474571255888) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 128104984289447) (lf 112161125564492) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 1144008871808598060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 138004548419692) (lf 68727060930637) (lf 68727060930637)) (lf 3211543)) (node (node (lf 8781505959233624260750) (lf 954857684640038928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 9298059832039456702516) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107241) (lf 140748628738056) (lf 132507192107241) (lf 132507192107241)) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 8929043885775664726162) (lf 918833285130780688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040021) (lf 1144013269855109172) (lf 2040021) (lf 2040021)) (node (lf 9445818464107210014928) (lf 140753863868424) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 112711552835723) (lf 117660831105040) (lf 112711552835723) (lf 112711552835723)) (node (lf 1040447) (lf 9371720700947792756776) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 9371909876321398472788) (lf 1925351) (lf 1925351)) (node (lf 140204444672183) (lf 1044943972181000214) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 819754091852234787) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614661) (lf 7822203208151649861676) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 137999849668628) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099733975230) (lf 8560226107782356140102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 24741897609229) (lf 117654187327555) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965257) (lf 8855256906177794457646) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 1130531063778312272) (lf 139104396091565) (lf 139104396091565)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 134152566751396) (lf 1144014369366392848) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056415) (lf 8855355989767643299894) (lf 2056415) (lf 2056415)) (node (lf 2007157) (lf 140749300662284) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 819747502097350696) (lf 44531361898509) (lf 44531361898509)) (node (lf 1614019) (lf 810740298346299432) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9372062999808240975958) (lf 7315693637) (lf 7315693637)) (node (lf 9372058511608756486326) (lf 140749300858916) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120682653817520134) (lf 1135014320561684532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 9371756731943835041836) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 138002668584982) (lf 136904835899561) (lf 136904835899561)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))) (node (node (lf 8707655931444491223180) (lf 139646433230915) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107839692) (lf 9371900848231422787630) (lf 16107839692) (lf 16107839692)) (node (lf 62129856897071) (lf 1130537662861443182) (lf 62129856897071) (lf 62129856897071)) (lf 3473723))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 135252682399910) (lf 963886874261880848) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832804045) (lf 1144014369366736950) (lf 14832804045) (lf 14832804045)) (node (lf 139104933028069) (lf 140749300678670) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704687637) (lf 1144006672785104936) (lf 5704687637) (lf 5704687637)) (node (lf 8412670172896167502018) (lf 900812290893873192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 16845766664) (lf 1892455) (lf 1892455)) (node (lf 17249018089) (lf 8560181054193896308774) (lf 17249018089) (lf 17249018089))) (node (node (lf 2751782949) (lf 1144014371850010678) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871693) (lf 954857685445673004) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235)) (lf 3358987)) (node (node (lf 131403519221931) (lf 918826688060915728) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135158293) (lf 7379517383576880857140) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372026984762366017710) (lf 108856348950536) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3162439))) (node (node (node (lf 13624254603) (lf 116561319460899) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 1135039055815114768) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 9298276015816687157320) (lf 193520556818524) (lf 193520556818524)) (node (lf 69827109511283) (lf 96768163627030) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 319523) (lf 107213927219244) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 9371900844932887904296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1130512367516958732) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513900345131228) (lf 1107999869354557520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044931881915957412) (lf 1080976073842098252) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747471) (lf 9372080991117006307372) (lf 7449747471) (lf 7449747471)) (node (lf 68726792233005) (lf 17181925552) (lf 68726792233005) (lf 68726792233005)) (lf 3375389)) (node (node (lf 132503030833321) (lf 1116987273641295888) (lf 132503030833321) (lf 132503030833321)) (node (lf 12617996332616565440534) (lf 8855355988668131672116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419363561) (lf 127555160834056) (lf 141303419363561) (lf 141303419363561)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 900815587817930768) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 9150539922645040398388) (lf 16577716439) (lf 16577716439)) (node (lf 132507191877809) (lf 1071964470836232200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957195) (lf 107214061027344) (lf 1140957195) (lf 1140957195)) (node (lf 1466539) (lf 6420241649148895789096) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 963882476886474828) (lf 876645) (lf 876645)) (node (lf 69826975260759) (lf 1062940778772611094) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1134999473396383784) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1130534357749841932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2089087) (lf 140753327489132) (lf 2089087) (lf 2089087))) (node (node (lf 3154485291) (lf 963886879429279828) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054918) (lf 7896017207143898185774) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 110016824881924623227781164) (lf 1130534361507938372) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 1116991671687872528) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 9372062981116543303732) (lf 1007709) (lf 1007709)) (node (lf 9445818463007429755056) (lf 792723703766220812) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 112161729912970) (lf 136350381572112) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564855) (lf 7895990182247599030312) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 9150666041026793046100) (lf 1925315) (lf 1925315)) (node (lf 140204310421687) (lf 140750776483862) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6641602578041397330052) (lf 954862087988478004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 9297942734051098345516) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 138002668584980) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304358969585) (lf 8781695128555888640080) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1351139264859242508) (lf 1144031966183538774) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53331750395977) (lf 900815589428756526) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 140754334384208) (lf 139104127393965) (lf 139104127393965)) (lf 3408175))) (node (node (node (lf 107763146522757) (lf 3178869) (lf 107763146522757) (lf 107763146522757)) (node (lf 7986405427) (lf 1080973869248479248) (lf 7986405427) (lf 7986405427)) (node (lf 1810525) (lf 9150539923744552026166) (lf 1810525) (lf 1810525)) (node (lf 68727597867093) (lf 9002947933666353479692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023080250851336) (lf 918841537642201128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 46734412161093) (lf 7527091329569755938856) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 1135043453861691488) (lf 15906709733) (lf 15906709733)) (node (lf 8121131113) (lf 8781587017975575740452) (lf 8121131113) (lf 8121131113))) (node (node (lf 100616656707719) (lf 954863187500105782) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388872717) (lf 819749696624312364) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 138005219033110) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)) (node (node (lf 25841409253391) (lf 1135043456478969976) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933395) (lf 9371909855430677545006) (lf 5704933395) (lf 5704933395)) (node (lf 7449960495) (lf 140754334695542) (lf 7449960495) (lf 7449960495)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120623145) (lf 1144030862041055248) (lf 8120623145) (lf 8120623145)) (node (lf 6510338135) (lf 9372080996614564446262) (lf 6510338135) (lf 6510338135)) (node (lf 139104664461525) (lf 936838887815544852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033059346) (lf 878300894926897196) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1630279) (lf 7822338313941447966760) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 138004547862536) (lf 7986864231) (lf 7986864231)) (node (lf 2072827) (lf 891820490170613828) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 963880284506996808) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 8855401020266358947884) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1130537658029604902) (lf 15772246187) (lf 15772246187)) (lf 3522833)) (node (node (lf 131403384971407) (lf 1116985074618007568) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916741) (lf 8855256909476329340980) (lf 14295916741) (lf 14295916741)) (node (lf 1974385) (lf 1062939679260966920) (lf 1974385) (lf 1974385)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 92487031301390908245950482) (lf 95663954444304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711868629) (lf 8855401024664405458996) (lf 16711868629) (lf 16711868629)) (node (lf 141303419347153) (lf 140750776483848) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3020038157) (lf 107214597963792) (lf 3020038157) (lf 3020038157)) (node (lf 12685058221) (lf 7527046293573482151976) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 1080976068271931468) (lf 942147) (lf 942147)) (node (lf 69826975031351) (lf 107763951239190) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274378863047984037892) (lf 918829992434565166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 9372026945722454507560) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 1130494775464869902) (lf 57731273269289) (lf 57731273269289)) (node (lf 14093884496544365527102) (lf 8560181070686570725444) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611234443) (lf 116561319559252) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879004368910) (lf 9297969756748374245422) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127639757) (lf 1130517868967493702) (lf 139104127639757) (lf 139104127639757)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 918834384642424848) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696389844770111562) (lf 8855337975369133785142) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16577896691) (lf 882802293383659532) (lf 16577896691) (lf 16577896691))) (node (node (lf 25839664226311) (lf 139648916504592) (lf 25839664226311) (lf 25839664226311)) (node (lf 2089151) (lf 9297942731852075089960) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 1080981565830070358) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310192311) (lf 792724804888477732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 98962489376803) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 7527082324569524437036) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 138005084798996) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304291885304) (lf 1153052360450097232) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 97318390243469) (lf 136350381572192) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 8855355985369596788782) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 1130538761970434152) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 954875276826345488) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 8855401025763917086774) (lf 794717) (lf 794717)) (node (lf 68727329169461) (lf 882783596853772302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 92365419733032) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115943859833552900) (lf 8855256902879259574312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 9372081032898448162936) (lf 16443613413) (lf 16443613413)) (node (lf 16712130805) (lf 8707908128071660404772) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875364007) (lf 100062001127478) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344237589254090412032012) (lf 8855337969871575646252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 1130511269615927332) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3514795)) (node (node (lf 61026049777679) (lf 1144052854756982908) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 1144009971320225838) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 96766552817672) (lf 132507192090799) (lf 132507192090799)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1405189058061565992) (lf 1135024762163740688) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 8523604055) (lf 9298077857433082495048) (lf 8523604055) (lf 8523604055)) (node (lf 9298276040563618513108) (lf 891820483057057812) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 19059671060) (lf 918828892922937388) (lf 19059671060) (lf 19059671060)) (node (lf 5839052807) (lf 9150503887250951602216) (lf 5839052807) (lf 5839052807)) (node (lf 7986798631) (lf 17181925384) (lf 7986798631) (lf 7986798631)) (node (lf 2072701) (lf 936857585956028486) (lf 2072701) (lf 2072701))) (node (node (lf 7046766601) (lf 1144024269602144328) (lf 7046766601) (lf 7046766601)) (node (lf 8707800064226900869260) (lf 1080958476085887020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 138001998282822) (lf 68726792478797) (lf 68726792478797)) (lf 3293461)) (node (node (lf 8781442908838841073806) (lf 810742494416699408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443416773) (lf 7896107282434980642868) (lf 16443416773) (lf 16443416773)) (node (lf 62129722695761) (lf 936839987327189000) (lf 62129722695761) (lf 62129722695761)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 1144009971319816208) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 1080962874132398132) (lf 2040023) (lf 2040023)) (node (lf 141303419314353) (lf 1062977062656868360) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5167489029) (lf 112163272884240) (lf 5167489029) (lf 5167489029)) (node (lf 1564735) (lf 8855211866882985787432) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 9372026965513663807564) (lf 1990885) (lf 1990885)) (node (lf 136905775538359) (lf 17181310998) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119098552453) (lf 1116988376039227438) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532530700077023300) (lf 6641611587432091074604) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642313) (lf 1130533258372415502) (lf 66528037642313) (lf 66528037642313)) (node (lf 140204310388927) (lf 1153049061109858372) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15771984011) (lf 1135023667417153620) (lf 15771984011) (lf 15771984011)) (node (lf 7583965261) (lf 7822239238048180518958) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 103366241173668) (lf 1080963973643681808) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 16577880243) (lf 1062946278478807052) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 7527082322370501181480) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 9372063017957968232630) (lf 1153012775078117412) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 56628540203047) (lf 1116991671687872547) (lf 56628540203047) (lf 56628540203047)) (node (lf 876619) (lf 8855247897879028072492) (lf 876619) (lf 876619)) (node (lf 136905372803301) (lf 16845766678) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 1153052362060709992) (lf 3162371) (lf 3162371))) (node (node (lf 130303739076749) (lf 138546787385411) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579145) (lf 954858784957300782) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1108015258960576620) (lf 69826572574827) (lf 69826572574827)) (lf 3309881))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220161190) (lf 1117004865827602448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 1080963973644025910) (lf 8389369933) (lf 8389369933)) (node (lf 139104664576213) (lf 8560027918612425900046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3556941843) (lf 1116999921246863400) (lf 3556941843) (lf 3556941843)) (node (lf 125908377215173) (lf 7527172394363048755240) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 16844505096) (lf 16443547813) (lf 16443547813)) (node (lf 141303956283625) (lf 1107982276497424422) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 918828888426643500) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 140754334023716) (lf 7449976939) (lf 7449976939)) (lf 3260681)) (node (node (lf 11142328850567594852366) (lf 810740295393411088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 9298276001523035996206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773485231) (lf 108856348934152) (lf 140203773485231) (lf 140203773485231)) (lf 3260741))) (node (node (node (lf 2885787659) (lf 107213926793251) (lf 2885787659) (lf 2885787659)) (node (lf 1414197357364789290) (lf 138546787385360) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2089183) (lf 1117002666804510792) (lf 2089183) (lf 2089183)) (node (lf 9298262528114529304756) (lf 1108015258624950292) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1826959) (lf 963877534184423468) (lf 1826959) (lf 1826959)) (node (lf 1035945575462789314) (lf 8855392010868080934952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1130494775330652172) (lf 15638257863) (lf 15638257863)) (node (lf 1711436586065690716) (lf 1062963873080770640) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 128104984289445) (lf 112156629106755) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747531) (lf 9150666019036560490540) (lf 7449747531) (lf 7449747531)) (node (lf 68727060930605) (lf 138004682637422) (lf 68727060930605) (lf 68727060930605)) (lf 3277079)) (node (node (lf 97318524526761) (lf 963864884028997648) (lf 97318524526761) (lf 97318524526761)) (node (lf 65427317907479) (lf 9371846808334429126708) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419363565) (lf 107763951239176) (lf 141303419363565) (lf 141303419363565)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 954862082686615568) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 9150666023434607001652) (lf 2040009) (lf 2040009)) (node (lf 9445818464107210014896) (lf 792711609138135052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 112711552835717) (lf 10939531280) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228309039) (lf 6715398561528040243240) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1080980466318442580) (lf 1990887) (lf 1990887)) (node (lf 136905775440087) (lf 1062958370958917654) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905424130181) (lf 819754099167117364) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512069) (lf 7895990184446622285868) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 11812167700) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099197104318) (lf 9076734941847163109446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59926403915789) (lf 117660831187030) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 9150404811357684154414) (lf 5436416017) (lf 5436416017)) (node (lf 132507057627309) (lf 1130533262801600592) (lf 132507057627309) (lf 132507057627309)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 918844280247222288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 9150503894947532996662) (lf 1728715) (lf 1728715)) (node (lf 68727597867123) (lf 7674728317161321299980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361898505) (lf 900812289282998307) (lf 44531361898505) (lf 44531361898505)) (node (lf 1630403) (lf 8855247895680004816936) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9372081014206750490710) (lf 7315693605) (lf 7315693605)) (node (lf 2039929) (lf 7674728330355460833316) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 1144013269854748707) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 7379517379178834346028) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108474212521) (lf 138004279394326) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675))) (node (node (lf 8707709976289488486540) (lf 139651063988320) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107839688) (lf 963865984212058158) (lf 16107839688) (lf 16107839688)) (node (lf 8523751535) (lf 1130538762373087342) (lf 8523751535) (lf 8523751535)) (lf 3506491))) (node (node (node (lf 108862792384647) (lf 3375485) (lf 108862792384647) (lf 108862792384647)) (node (lf 1107989974220161190) (lf 116554675683344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 9150666024534118629430) (lf 16980353237) (lf 16980353237)) (node (lf 139104933028053) (lf 1153029266276384782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645083369476) (lf 1144021519011135528) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7822338331541218279556) (lf 8855337967672552390696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 138001863180296) (lf 7449944167) (lf 7449944167)) (node (lf 1153058410315284712) (lf 8560226090190170095654) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 22542605918217) (lf 1144021519950659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 8855392013067104190508) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 1130517866820010022) (lf 15906726091) (lf 15906726091)) (lf 3195149)) (node (node (lf 97318524477583) (lf 954855485616750608) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 7527091336166825705524) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 747687700647411720) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3211591))) (node (node (node (lf 11476787339) (lf 92369915805712) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 1144046255204073488) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 9372081006510169096264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440377431) (lf 882796790993436694) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 963862685677174824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 936825696562053132) (lf 16040911015) (lf 16040911015)) (node (lf 9445872513900345131196) (lf 140751448440912) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127554691580068) (lf 1117004870861127756) (lf 127554691580068) (lf 127554691580068)) (node (lf 7449698375) (lf 6715425586424339398702) (lf 7449698375) (lf 7449698375)) (node (lf 110016824881924623630630988) (lf 1130512371275055172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391773)) (node (node (lf 97318457409704) (lf 1135001672419213328) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104422856248672278) (lf 9150503893848021368884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074449) (lf 17181310984) (lf 132507192074449) (lf 132507192074449)) (lf 3424599))))) (node (node (node (node (node (lf 286727) (lf 3539291) (lf 286727) (lf 286727)) (node (lf 3691421747) (lf 918829986595848208) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 9298113875234985246772) (lf 16577650887) (lf 16577650887)) (node (lf 141303419347177) (lf 140750642249736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3020005387) (lf 98966985670672) (lf 3020005387) (lf 3020005387)) (node (lf 2056371) (lf 6641602578033813061672) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 8855401037858544992332) (lf 942181) (lf 942181)) (node (lf 69826975260727) (lf 1071947978161569814) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 878300895061114926) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 1144006672785342504) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130537656284774412) (lf 1908841) (lf 1908841)) (node (lf 14093884496544902529118) (lf 140753461706862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7181033515) (lf 116554675683363) (lf 7181033515) (lf 7181033515)) (node (lf 12322848423588385046542) (lf 810743596881182766) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091627) (lf 1130537660042870852) (lf 139104396091627) (lf 139104396091627)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557072917) (lf 1135006070465789968) (lf 3557072917) (lf 3557072917)) (node (lf 778323) (lf 9372080995515052818484) (lf 778323) (lf 778323)) (node (lf 1990771) (lf 7674584201973245181964) (lf 1990771) (lf 1990771))) (node (node (lf 112161729912964) (lf 136352529055760) (lf 112161729912964) (lf 112161729912964)) (node (lf 17114325175) (lf 783718700582027304) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 9298276022413756923988) (lf 1925283) (lf 1925283)) (node (lf 135805995245751) (lf 140751447654422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 9371729710346070769708) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 138004279394324) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224751857) (lf 1153049061915164752) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 97318390292645) (lf 131952334995552) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9150485876150976970798) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 1130533264412213352) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3228021) (lf 1105927) (lf 1105927)) (node (lf 3691307031) (lf 1117002666804314128) (lf 3691307031) (lf 3691307031)) (node (lf 6510321749) (lf 9298113876334496874550) (lf 6510321749) (lf 6510321749)) (node (lf 68727597867061) (lf 1153035863212032012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225023080250834952) (lf 954870334661230632) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412128261) (lf 7822239234749645635624) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1144050653250650208) (lf 16443580645) (lf 16443580645)) (node (lf 1693419988264583272) (lf 9002947946860493013028) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 9150404810258172526636) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 17181925398) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3416479)) (node (node (lf 61026049810471) (lf 1135043458626453624) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 1080959575597514798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523735087) (lf 96766418583560) (lf 8523735087) (lf 8523735087)) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 434217) (lf 117654187327504) (lf 434217) (lf 434217)) (node (lf 794719) (lf 918844281589432392) (lf 794719) (lf 794719)) (node (lf 139104664461493) (lf 114361021104148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044238822162438) (lf 819749701120606252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5839069255) (lf 7896125290236420390952) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 138004682096648) (lf 7449927751) (lf 7449927751)) (node (lf 2089211) (lf 936856486444400708) (lf 2089211) (lf 2089211))) (node (node (lf 2751766537) (lf 109964249792584) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 9150548925446248644652) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178773)) (node (node (lf 131403384938639) (lf 1134999473395925008) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 9150404814656219037748) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946281) (lf 140748494503944) (lf 62129856946281) (lf 62129856946281)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 1080959575597105168) (lf 12282405043) (lf 12282405043)) (node (lf 1761493) (lf 9150548929844295155764) (lf 1761493) (lf 1761493)) (node (lf 141303419347121) (lf 1044949469739221000) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5167521805) (lf 109962102112272) (lf 5167521805) (lf 5167521805)) (node (lf 16980091061) (lf 7822194198753371848744) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1117004865827766348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 65427854778423) (lf 108863462883350) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 88255274414891845003001860) (lf 954870335063883822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 9298275998224501112872) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 138000521609230) (lf 62129454227529) (lf 62129454227529)) (node (lf 115457101795695841518534718) (lf 1153030369411907652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772000427) (lf 1080980471888609364) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 9371756733043346669614) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1130531063107223622) (lf 139104127639725) (lf 139104127639725)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 11363716796102272647188) (lf 954863182198259728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1827037) (lf 9150485880549023481910) (lf 1827037) (lf 1827037)) (node (lf 16443662547) (lf 891809492638416908) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 139651063988240) (lf 1140973575) (lf 1140973575)) (node (lf 2621502) (lf 9371729708147047514152) (lf 2621502) (lf 2621502)) (node (lf 1876069) (lf 1117010363385905238) (lf 1876069) (lf 1876069)) (node (lf 135805189939383) (lf 7674593222366639472676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 98966986031156) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 7822230229749414133804) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 138005219033108) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304291885296) (lf 1153055658985029712) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 130304007577765) (lf 136347495694403) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 9150503890549486485550) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 140754334580840) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3277175) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 963882476215304208) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 9150548930943806783542) (lf 6241820749) (lf 6241820749)) (node (lf 112434528969722038816768052) (lf 891790796242731022) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 107213658783784) (lf 5570207763) (lf 5570207763)) (node (lf 117111747322053) (lf 9150404808059149271080) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 137998104625160) (lf 15906676933) (lf 15906676933)) (node (lf 141303956300009) (lf 9076861023945032040484) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6715398561535624495238) (lf 107214598307894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 9150485875051465343020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 1044925281758674980) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 11142112669538808283150) (lf 1144052856904466556) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 9150666020136072118318) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 1044913185854963720) (lf 140203907735783) (lf 140203907735783)) (lf 3178821))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 516139) (lf 1144031961552699408) (lf 516139) (lf 516139)) (node (lf 1040479) (lf 9371864833728054919240) (lf 1040479) (lf 1040479)) (node (lf 9298276040563618513076) (lf 936856480001851412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 19059671052) (lf 918841537910636588) (lf 19059671052) (lf 19059671052)) (node (lf 6912794631) (lf 9298077839840896450600) (lf 6912794631) (lf 6912794631)) (node (lf 6912794663) (lf 1130481581190922252) (lf 6912794663) (lf 6912794663)) (node (lf 14020088513050675347548) (lf 1044943977013116998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 97318121824421) (lf 954875284275494988) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 1116987273641721900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478765) (lf 138002669371472) (lf 68726792478765) (lf 68726792478765)) (lf 3326229)) (node (node (lf 8781505959783715651726) (lf 900814488306286608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 900818887963639860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662171728) (lf 1044926379994693640) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 819754091852234768) (lf 16308953267) (lf 16308953267)) (node (lf 16711852233) (lf 1116991671688233012) (lf 16711852233) (lf 16711852233)) (node (lf 132506789224625) (lf 140753058463752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5167751181) (lf 116559171977232) (lf 5167751181) (lf 5167751181)) (node (lf 516151) (lf 9150359772062875484200) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 140204444672231) (lf 891820483057057814) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905692598437) (lf 1135002774548742190) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101424440460528091144) (lf 6715398563727063498796) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66528037642281) (lf 16844505108) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099734106334) (lf 9076861041537218084932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8633859947400709554314) (lf 1144030866671910996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 7896026214343152943150) (lf 5436448785) (lf 5436448785)) (node (lf 132507057823917) (lf 1130538759688732742) (lf 132507057823917) (lf 132507057823917)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319574692) (lf 1116992771199516688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027)) (node (lf 16309182643) (lf 1071953477733564428) (lf 16309182643) (lf 16309182643))) (node (node (lf 95667109314694) (lf 878297596123529256) (lf 95667109314694) (lf 95667109314694)) (node (lf 614467) (lf 7822230227550390878248) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 9372026971011221946454) (lf 7047258149) (lf 7047258149)) (node (lf 9150697582724241866934) (lf 936845490522816548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88858040197222780681601030) (lf 1116991674574110772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614411) (lf 9150395803058917769260) (lf 614411) (lf 614411)) (node (lf 132506789388489) (lf 138001863180310) (lf 132506789388489) (lf 132506789388489)) (node (lf 3187075) (lf 1153055660595642472) (lf 3187075) (lf 3187075))) (node (node (lf 6936768500368374268044) (lf 138551552344160) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027423944) (lf 9150539919346505515054) (lf 14027423944) (lf 14027423944)) (node (lf 62129856929839) (lf 1130538762238869612) (lf 62129856929839) (lf 62129856929839)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 135252682399922) (lf 1135019264605519888) (lf 135252682399922) (lf 135252682399922)) (node (lf 761933) (lf 1116992771199860790) (lf 761933) (lf 761933)) (node (lf 139104664576181) (lf 891809492772634638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704425491) (lf 1134999476013858856) (lf 5704425491) (lf 5704425491)) (node (lf 125908377247941) (lf 7822320299542938452008) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 137999715434504) (lf 15369543845) (lf 15369543845)) (node (lf 17249018101) (lf 140749300875302) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 9150503889449974857772) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 138000521805862) (lf 7315742795) (lf 7315742795)) (lf 3293449)) (node (node (lf 11142328850567594819598) (lf 819747494782369808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 9372062977818008420398) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 114354578161672) (lf 140203773452463) (lf 140203773452463)) (lf 3293509))) (node (node (node (lf 9814001136676590682123) (lf 107214061027363) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1564861) (lf 139646433230864) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1144024264971386952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9298276040562678857908) (lf 891802890870751254) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14899724430) (lf 94568939520044) (lf 14899724430) (lf 14899724430)) (node (lf 963880284776317062) (lf 9150539916047970631720) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 138000521592844) (lf 15638257831) (lf 15638257831)) (node (lf 141304224719085) (lf 1071971072335528016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96768366002340) (lf 112163273048140) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449747527) (lf 9372026947921477763116) (lf 7449747527) (lf 7449747527)) (node (lf 62129722466349) (lf 138005085290612) (lf 62129722466349) (lf 62129722466349)) (lf 3293463)) (node (node (lf 132503030849709) (lf 94564442800144) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 7896125296833490157620) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 108863462883336) (lf 132507192107217) (lf 132507192107217)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 3557187621) (lf 963869282075574288) (lf 3557187621) (lf 3557187621)) (node (lf 136353804878024) (lf 9298239976024551850036) (lf 136353804878024) (lf 136353804878024)) (node (lf 8892402629997261095088) (lf 96766418649100) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 94567463469188) (lf 6442999824) (lf 94567463469188) (lf 94567463469188)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1117009263874277460) (lf 1892547) (lf 1892547)) (node (lf 136905775440055) (lf 1071965570347876374) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 900827139937992756) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 783720899605282860) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 16845766676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9408965512754617893054) (lf 1153035867104346182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351104630041640972) (lf 1080981571400237142) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7584096337) (lf 9297978763947629002798) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 134153036538020) (lf 954873077803057168) (lf 134153036538020) (lf 134153036538020)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 68727329415253) (lf 8560172032700990390284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 900827139132686376) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 9297969753449839362088) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1117024657037197408) (lf 7852564549) (lf 7852564549)) (node (lf 66528440393833) (lf 7674737337554715590692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059377319) (lf 1144013272338382900) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 7527091331768779194412) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 138004547862550) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293443) (lf 1153056760375722092) (lf 3293443) (lf 3293443))) (node (node (lf 8707709974640019669132) (lf 1117024662070427760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422757064) (lf 8855401021365870575662) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574767) (lf 140754334629998) (lf 69826572574767) (lf 69826572574767)) (lf 3522875))) (node (node (node (lf 22541129293831) (lf 3391869) (lf 22541129293831) (lf 22541129293831)) (node (lf 450613) (lf 1080980466318344208) (lf 450613) (lf 450613)) (node (lf 16980353229) (lf 9298239977124063477814) (lf 16980353229) (lf 16980353229)) (node (lf 139104933028021) (lf 1153035863346249742) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832446984199) (lf 783720904101576748) (lf 47832446984199) (lf 47832446984199)) (node (lf 8412634141899923931268) (lf 9150485872852442087464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 138001997414408) (lf 7986815079) (lf 7986815079)) (node (lf 2056315) (lf 1153035864956862502) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 918844286085726280) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 9150539918246993887276) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1130531060959739942) (lf 15906726059) (lf 15906726059)) (lf 3375377)) (node (node (lf 131403519221927) (lf 963862685005709328) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879364) (lf 7822239241346715402292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144046262788374702) (lf 96768029392904) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3260743))) (node (node (node (lf 13624270987) (lf 94568939094032) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 1135043453861691408) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 954875277631717452) (lf 193520556818512) (lf 193520556818512)) (node (lf 69827109511255) (lf 891803990382395414) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9150548923247225389096) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130517865075179532) (lf 16577781959) (lf 16577781959)) (node (lf 9445872513900345000124) (lf 1108013063494090856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127555161366694) (lf 1135019269370642508) (lf 127555161366694) (lf 127555161366694)) (node (lf 7449698319) (lf 7379508373079091216430) (lf 7449698319) (lf 7449698319)) (node (lf 110016382146554406048989228) (lf 1130517868833275972) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440925)) (node (node (lf 131953275027628) (lf 1144008871808172048) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134471) (lf 9298077846437966217268) (lf 14430134471) (lf 14430134471)) (node (lf 132507192074417) (lf 891820483057057800) (lf 132507192074417) (lf 132507192074417)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p36486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0e37286ff0e0218b426684ac9d031d4c39dc00b0e761ce273bc6e70d261c6c21b86389c9f11f43868e4b9eba202a426c2ab07911e2626482da81e7132c0b8854a80bf12dc0864007817e012c026804f0092011c0798e991c9e3a3c73f81dd1ca23a6c02f8e9f1fa2001c3618788800f012c079804f008e013473f8e8f0092393c0ee8e511d36040c02f8e9f09fa054c05f8e991fa2001c26f87899d461c44752405f809603cc0278e8f017e3a64030805f0f123fe475247898d7a012c0278047009a39fc0248e4f03ba394474d86c51d423a9419386190e663a5c37686f71d3a0d242aa85e71099017e02580f3009e011c0268e7f1d1e012472781dd1ca23a6c26e80bf1d32001c02f8ea48edb0a9c38c405f8c320802003c04b01e6013c023804d1cfe3a3c0248e4f03ba394474d80bf1d32017c0308007000205bc73b84b70a46209439d8789021a06640ce81ff0c223a72079c0bf0096013402382bd01e63a0428182fd08263f923a0c7410ed9055e27d8e8681e70134746804b0092392c0ab80f30d7a013402580471fce3a0c7fa86c50d863a24745840709fe3fa20abc04d1d1a012c0248e4b01e6055a7fcc6190779055e0ab8ff5808e0af412d84ff080e0bf20abc04702ae018415e832105ee10546174fd18c0a177a746c0470a063a1e1908fe49d0b185c191854e9cfb101c17d4e51820613dc0b98152890f1a4424385229c9b0f941f484428f67085c14547b188b60dba3c7c20f04a91cde7f587b08e3f06640ff43c98dce1c7a1dcc8390f65055e12080bf00be0184025804d009e0124023800700021e3c1dc8e991c9e3a5c7478e7f03ba040c0ab814f0922126c26d850109ee05bc7518e9b1cee12dc3618523104a1cec3c4810d033206747fa8e9c87730904025804d0092011c1dc8e911d0239447e343b9857a0904025804d0092011c7268e7d1cf6392c699831b05ee3fcc7f2849109f613fc7438e8b07723a1439b80b701ea003c03f83c88e6f013402580471fce3a0c02f806103861b0c39b4e4d8096012402385031f8e3f447268e8c9fef0aec0808043004d0f2617083c908853fd61af86110b553fce1ae83b69fe3133c1b282da87730d7c30883b89fdf216c3b44fed90b220da424c74110913f4618d8fe49033135c02182de8e6f139400480070962179c2aa852310461cdc40c8837091e1a1c2e44fa790121f5a3c7cfd1048202fc025804d009e011c3c78e991f8e3a023c7cfd10482017c030804b009a013c0238fa71d1e39fc0818157029e140427e84f702de3a8c74f8e9b0f1e39da7d3c2411fa2017c030804b009a011c15e8fc71fce3a0c19082f71fca0edc20384db067e3a2c3618fa69fd7216c3c4478f8d861e3a7f4c62d0d6d3f9e1918fc589ea3f923c7c4dd096a001c0008fc50a460244416810d0e8b1d143c74fd1817e012c02680491fa239447484fd7857a0bda728ce5103ba3a027e8c05f00c2012c026804f008e3f441de8fd703f207dc0468a8a9fa3012c026804f00923f447f383211cfd3f9e0ee83211c9d3f46025804f1fa13f9615e82f89faf3a3c15e8fd69fc713ec28181ea9fab0af47ea4fe18462135431886749fbf04540134f6789a216aa377c6e10ddd1fbe7b387ee9fbb156c2ec4fdb83ba05f2726c1dd1c993f66373815709fa140438f4fd79d1e39ec7eac50305f1217e08181568e8f19143a3885f1ed93f4e0c581f503dd3f461908e8e9f9f062c0f74fcd857a0bf27e5cfad08f93f2615e850305f93f1e081850302ad3f1626e8fa68ed71dac06e4fc3991a1c8c64847eb90da1faa7e0c0dd1f7f1f547d9c8390ed52136004800109760b247d9857c906721344194fbd8c5a19b27ddc60d0c1e181c7794fb98dca1c027dbc85b0fa13ed628181549f6720cc42687d28ff721b43fd4fb18b660e2a7d7c77d10191d2e3a587ee8f3f21843cf4fad9ebe20327d5c7d710121e327d4c45f06e11c6637387189f4f002400084b50592148c7adc7d110b62092321c6430c7a15fc2478f5b105d3e962ad85a8907720ec2f74fa3831607aa7d0c18b0b46045c0dc455189221aca2a7c54f092215427cfc49d094617627cec491092617627cdc74d10cd3e6604185691f2521ae27c86b2907721ac436883a9f2f3dfc2ba88650bde20fe3a5883e9f2b0414083828a9f27062c0de4f598dc616f47ac4f918dca0a442d287029f1f145c2f84f6d8dc23db27c6c6e108b23e2e32386f29f131f143bec8610ef90d8e146818b03ea044c7c3836303711e6e39b879b03113e1e089828d036d3e1615f82c108853e0e22c8f4e9f03027408f81be9eff11642ba86f49efb083c7bdc18b051a0a2a7bcc45901d93dde7af87c49eeb0a340df8f73837a3dc608982009edf0a6414b8b909edb11643794f6b89a60b823e5c8590f21178604180c28bbf177c24d85e08e9f1d3c3e547a98e9e1ea27b4c7371032123a7b1cf630e193d9e42088709ecb07547b1c8710f4f21043d347a390da1e8a7b0c11902f920f62f786f5107a3d7e430885e9ebb21b44354f5b90b220627acc29b08de1c347abc2af1eab21ac43687c29ea70a647a8c2af011a1f24077874d8e9a1e0a7a7c08d01de3d36061877d10c21d827a5cf4b16ae023c4fd4f4b811a025c52a4f49873e3d1e233847c9e8b11340764f438b8217c2240c33906d111fe240842108fd) (ReplayFast.packedGroup 6 0x1324854831f0a8e07ec04f476b84a21dac760506d851a08f25f6c62d0d611f7e11583dd01b91f5625185dc8ed7378475f8e7917da011c83b832b083a104c20c8ebd216241dc15a804709ee3994065876b1d920fdc12587de8ed7399485a906d0faa3b1c41c822b07ba1daa85ace6520da3b1c25f83dd059541b6263862d0ce619b435b820f051e08d25f6ce791bc23afc836804720ee2fb4858ceaf21470584036901121592fb627b90531d8e3adc732823b0456428c36984151d920fdc5f6506d82b239e46f0804720ee01b43ab88090f2e42b48368eaea15b091c846425184a237827dac1031f69421603886290d2242b43cc50838d42096273ec2bb05c1189e24985dc891321643b842519d82422c73e86270912058412844899cf2189c73e9085009601b43ab88090f2e1224128ceaf1d6e13d4257817304a242a484144898912120c853c24702750d9e15d804106cd420e8588ec29cfb39f484190a6a16312ec75e50839cfa420c75b4e7d9d7e3adc83b86270912120c8588e7d1d5d42c6027806d0eae20243cb90b10275189e8458626a167182c101407181f601c23edc7db10b21d44027900aa163091c73c50a18aaa15fa849c0850015189e31390a70c4e056475b9083064a428a841c4f7020605640a990831d7d42260258e78a10b13d415e90888c4f189c8498ebe9ca307747284627809e189c76490851d5e39e483ac2b5049a416484690750fc1421675b8e7da106394240dc04f00d9189e73e8eb709e6421426282511d5e01343139077009a01b2313c7530eb21d5c42d87c11012206c3f187970c4d1f463e8885b0ea601b21b3c36705bd4256025806ca10b421473e509189924282844c0312129421683b90911d5e01347618eb700da1d5c842880904824222848d0911cfb3afc15e84f3064a39f2848c10309e641b4848500ba0ee01b241bc5c900da402c41b50af8d2612b2128c1730c161522127c24f04a20a2a856c7c110a142ae42d881b091d212637b873282ab040c0aa47d790921f5a854c4f5063e13242a650a782c23aba851d0a30a9d429603c80b6a1471854765501b81f60134038c4ed203501be2ad85aa800301bc0008070a1430c7c2a3509f856600c4165509d8ab61772844c7972119189e27780fb0272070c15a84f32112128c313848f0b8a3b142f985dca13718b437b866ca10313b48408ec8a13303ec09d813709d2070c76285fb0e22177a84bc1930515425675e831f05f1424e27a82bd064a0be2848c1531d6e420e84181dd211f3b141c18e52a11b03ec277813aa1171b6c765508781f6091c09d90870f21421627984ef01f60ad43a987590eae421442d87c1101217fc40d87e30f2e3b1484485550c4e123a844c2b501f613bc09d82f104820fc435b508589de03ec15a87530eb21d5c42d87c11012206c3f1879705e204e41f881c3210a1ada843c8590ea201ba842c4a30c4e177424785551d89420e0ef8e50a1031b3c765507f843a09b282ed05d0f3141f612386c504561ebc824507b801a007426983ed05c141e63a8806ca0ef00b4732507590121e5a839c43906d141c62588522a0df3ff4411506d82e63ada835c22b01b941a635985d50959419e53c85bd1501419626f816d0d2209b43139063843a19ca7eac05b1fa91f7e82c87df01cd3dae15d8f6aa0c3012c073800300d9417e1269048a0bb1f04416851ea0b70bfc18e8523096a3af23efd03f0fbd416627583f705e1415e81a804f20ab20ac036825b90121d5a12cc25904fe096a829c4c70db215327f4c0f91fd1414633682130b61412607d9048a09f03ec124816302764034292504d8bba178c392871aa09703ec0b08139202201b2824c4e300a204ea823c2bd05e9411607d80cb048e04ec821c0e720831e5481fc8390ee940f602c82f8847f046411dc23f04f208ea7dac05b1f6940ee20382f4a0730ca426485469c6f10d421782a70e3519de34d876c8ce338cc71885eb1c6d16c633b84950ce116b62d884930b5940de370845501223a5c2bd81a310ca1e8642087a0a06b13842915033830a0752818c4d7025940be03c809ea05b18b4337502b8546094a7b1c1d50dc63d8a814c7c11059043607c8035033a0432813c07901451ae637386e50e591ad635a849d0d71409677a8ef70bce3bca811c0b7031a01e40df47bf84ea1f343df502180f2028280fc3cb0c7140168028ef2a03b04140c68026a037092409d5019803612b280bc2b500aa0bc280ac20f0515404e08184fd09593b6e76d8e0b00aa37ba76dc04d009e3b6a808c7cb0ea1403e8078a270c8a2872807c6470c92298a806c7cb1045402e42c8750a0130c4c1838cdea00f089c69647f790ae1fda41ec6e11079401677c86bf1df5400e25686e90c66110a800c4f10a912156406847a8e931d2442a4fff88961bba164c2b30591388601a803d1c413ff642c87da9ff703e408646f18dc21bc27fac6e91fe93fe615984b5061a0b227fac62f08853fa611384b70072043a3d7c26d0f2221643d74ea58cd21bfa751c47301ed029e23a82ad0e390296052800f014d3a2e745847a9d43116c167836a9d3f1b9c23886ad0e353a7629f83b50c493a6e14c82ae9d33199432a84ac9d2f15ec37a4e8f88961194746c47d1d170abc40988150f913a26372845d0cba1c0a743c4550ae620f2380c45f0e01)) (q (ReplayFast.packedGroup 6 0x1b8c38647cd8d9242423c2c7cd0f091d963e687648fd3205440947c1902a1fa20c4c7c103111d0e3e087428eb31f043ac473f90121cfa3f0c8090fc11dde40487768fcf21043f347e590821f923b1c8410ec51eb642b87ac8eb721843ad473d90c21cf23cec86d0f3901de43680768fe720e4427475d90b61d721e3c859078d1cd642c8734891f208424747bb903e123a3dcc81d091d10b6403842c8f572014216479d8ffe10b23adc80108590f1e3f983c684eb1eec13a473d8f7209d2106c7ab041906263ce818880ef1d6c03b400b8e7a002a39ac73500151cfe39f800a8e871d0c0054ec589f6411a761c05521193afe15e903c9d7b04048184eb78dd2407a086c4bd0219388601c8e208e031b943804eaf82d23fa274fc2bb1fe11e2615d878881e713dc07946398dd218e20cbc105032d1c5e37387168e371b9c38d471d8dce1c720a9c10302a505460818150867b0afc19e412d820204b2095c1010255049e080812682530404094414f8206053a16ec2bb05b90b8e15d82e28acf1bac2b346ff8dca1bfa37ec6e50df91bee37286fa85f70af417d421b820e086a1eac2c107a9049608081248e071b9438142df85760b7a16dc2bb05b5394602b8e509cf30a9c74f40a78dce029a732c05b1f8d206615d88189ca7117c7c84de186c20b7a56cc28505020952128c027093e054a0e0c7310cba1cba09dc4e301f6094409d41bb837609ec0e048518bce147217bc2bd07e20bda424c4fb1fc920b62ad85a686cf133c1b3480384023dec10147bd85463df23c1c78304ea20543de47998f821e623f1c1630fc51ff627c90928f6b01f405b4779a01a14823b7c4711099121e0b1907c87eb10b43fe83fc87e7058c361807104a34034291400384a237840b68de12112000a073c05b1fc9000e6f08e65005a000c17f825106223af41858ebf090e39e406583f307e2101c76484df04961dbc07387790eee1f0440488510f6a1a443148ec709a63b2c36b906487e7000c17f82511bc20c2c75f8e6506223af473c88030576141c17d84db09fe140c76482591d5e05f41258831208a41dc1f983f508362b2c563844708f21fd61ef880d0fb721843fa44878576094436286c31d8e3b2483d840709fe0bea17ec03100d9000e6f0825100060bf41f884071d9239e4361824b210a137c24342cb85660b2a17ec2fd2112378217ec2fd2016378217ecde121120bf23abc0fb02750bf63ab88090f2e1d643e0882d00060af41288e790fb61f8c757805b0a060bf417d8ec909be416a3f1c0fb09c6429a17ec2fd00051f6e3ab88090f2e1d643e0882d057a094435e86c50d863b1c7648ecb09fe1f8c84c82411d8a412426e8eaf00b60bec18e8ebd096a14842f285e710923b0a3b8c28f0515000e75f87711d5e000c73c477589f24272001cde1009e428c12390ad00061e5441c877501c11dc66f0804f04a2138415a87db1cf21dc41288e531d921b0c1fb8aff083a2b62729c7711bc2013c75b8e530f821d648054e538a02040c12884e1105a41fc0a980571ca60e0c762909920e2149476185e52139426612886bd0d8a3b1c765862d21271c4435847719bc2013c12884e1056a1dc43edc3f10fb60bc2847c0b900d51dc66f0804f0ee2402a83fc1dd03be423a3f1c2510d7a1b1435b862d1d8d1dc66f08e7904a2141c0be804f056a1d643ab87c110121f8c41687b520b23b242808771206a12bc25984b51d8e3af4366862d07da1adc339824120fd1dc6128850702fa378402782b51cf21d643e087e320b23b2428086bd0d8a3b1c31686b704821dc2848c4cd21351dc66f0804f0ea221643b88e791cca422e06580e0890f20b44288486a10b1f043ac877920c14206016806c85fb13fc15e82fca0ef0af41288e7910060bec27f85031d920964361824b159d200e128805b20f63abc83e8ec685fb016c17e47fd8ffa215c401503b80b23f327e4c05b1f9140a67ad90349d831d6481485209c9f40a43ac42f9a022019a170c2bd05c10bd6028904484a33b04845825085c30bfc17c42519c9e3abc6f0804d1d820bd42638ec704a23b244188e6484a3094476082e109ea0af417f903a85eb37841708e791c9e3abc1238161009a03ec76084f5057a094417f854d0a8e05dc2ff8ec509d204ec3ca88390eea0bd41f880e8a087058402684ed0d824212727cec105c213d415e825105fe016c17c4e2788d2393a418c22b0d821daa3d7c85b10610b86170908b1d811e4625f83dd0c9d1dae0b082490f5e01c23b4c04f01961ce612683f720864232170cde11d7e42047578e791d8209441828ebd09920aec0b0907700aa03ec15a82ff215a1e4c3c8885b10b21ce43b487510ed6019c17080411cca389c065909290971e6432787c11095420676084f704a20bfc75b81730a9a132475e83051bc11ede43687b704e941ae3ba88390ea91dbe12583ed0ed63b1c3b786290d821f0442886908ed70f5c1f68e651d8e032c83542519d8209443b5805b1d5e01647298de11cf2011c006801d002e4244840824702c203ec27a813b0f221e5442c88390ea21dd4036906100620fc475e831f05e9424675781611cf2091c75b90b109da13a47648ec50bfe424475e803100da1d5c404879721323b2a848c4f5212142c60b082471d6e03ec27a9087027602e43c88e2710b21d4403680311d7a) (q (ReplayFast.packedGroup 6 0x433617c8f33096a3f9c3c690cca16f0dcc77143819e760e041c18e62a1373cec17c8f3309ba3f9c0d6816f025212bc26a85230d8a3cf2805ce190fa300b473a43819c320e040178ecf205e06b4781438180f20e0478b90dd1e520d8405043819c32013c7f387d105f23ccc25a8e19009e020c79d84dd1fce36d403687511ffa0bc41be838106ee402a17cc2f91e0520c60208830a0170b2c164844f07860d3c3f387aa9f2f3e5c78b4e9782e242da728c22920150ca626386d50a8d0be67f38f3b1c3243a47288e4900560ca40b98ee309d2437c74b8e630172073417c81389d2f0bfc8718f2300b23a5c1f8909b1ce9438e17f8e1906123a1479450df9e76438c19450cf89860b22805c4c1021d0ca6194900a9d0b185c1de432986523b3c74282ff1c323944724802b21d23f9c79d80bf00d61d4c7db8f9721ce3c5a7cbc4c31f2d0ca679d832909ea3c8c1bb8f29065a402a194c4cb06523ca430b854b06523a161968f2886530ca478b8e191ca239247f3838f1d090ca686784cb1ca239247f38f3b1c32437c1948f29017e2764873c31f06ee3c8a194c6170652152a86fd0cf1fce3cec27a84f71e463b8c1bb8f290652435a867c2ff201542e619c85669f67083c12b4e8586da02fc1a289da9ca3386486f8e51005200bc8678ece9ca33ecc86f861721d23f9c79d8e191ca23b8c2748e850ea201b417f90b91e4613d475f854b1cc6132c0e68ecf21ce04e2742cf3b09d23f9c8704e519f66437c30b90e91fce3cec70c84f71ca2398c875806d0eaa0ee41c18f2306463a147da80f30a961af41208ecf098e09b4876c2291e7943ae27b82ff2172153c079854b1e461af476784af098e3ed479e82410452043c39bc73704d943a670c804d00923b8c7288e628f171e2c06e50df9e7605cc77184e91c3201340ba8ecf1f66185c7f390df21cf3864017879704b6434e03682ff077942e670c90b9060a010478b4fb39fce3cec70c8f2921a605d40b98ecf1dc600bc27490e705fe0c3c78b8041099239f473a83d71d56032c11390cb01ba3ecc3ca50e79e76434c871c1731dc613a470c804d02ea3b3c0178fe721c51c7e38f810aa1cb070c43050d39e52434c7718e511cc63cec1c18f23064a402a869cf3b21a60dec73150d39e7613a470c804d1fce434c86b90dd1e460c7c78b803121c701b43a890e18f96437e8658eaaa1bb0ddc79d50d7825e3aac12c90d5848e2b0a869ce1905fe0c3c1848f171e4601042648e7d21ae01642068e96a1a3132478b501189d2013405e81cd00d6404409c500ba0163cfa7f3cf3b21a23c0c86a8f33001a38648698e511cc60e0c7f38f22a1ab05b470c50d19e7638648688e4921aa436486e8ecf05fe056470c8db702c23c0c77190b701e6016c30b8f2306123ca286ec1671c31435e70c90a91d0a3c5c1878f28a1ab386401590d71e4643547318049017201a43a9875d21b2386405c807321ba3b3c0ae8ee300b63f9e1bd8fe71e51437627a8e190056056426581290332026419f90dd1e2e0d1479483230a96185c78150dd863e0b7a86ace1921ba435479950dd80b2056470c81651dc63c0c0ee90db8a06054a86bce190706398c86b90d982da3cca86bce1921ab3c0c72890d382c23b8a868ce1921a2059c76750b99c320bfc1848305217143460ac8e1902da3c0c79990cf835a42fa866c03b044e043a865c051048e1d5a864c4d50255431e36d8f3ea18b083c1518256a18712447f250c1851a3e4a85fc4cb025142f63ec8745021d42ee25a8f16a1733ca478b84c9106140c62789030a16f13dc26590b582aa054c09587bd025142c626b812aa15b135c09450a7835a04a2851c6031e7d426e17a8eaa8f173ecc3c5509986c20efa849c1e1016d4246781908d83c24292844c2ff063a0c8478b8f290bd63df21b9c4e302ca04e21b6c36d08660dca3fec7110ff940a625a90291d95217e0f384fd10bd3a960f38ea49f173e2c7655087854a095a842c6bb20ff0f4c31a80d2a0fb194425642758f4209d283bc47b0eb6203283ac20f046941a634887f31051419610b8eb6a0b7064c256505986863fe282bc2a70515413e25885ed0a39412e27d8fcca09301443f150458f3a1dea821c4b30d8a148a765c0371d9540f625f82caa0171b6c80550318bf6151a80fc4f30d962fb2806c28504a5149e21e836a8a4b149c241852490db1b0c436500b8c2a153a7f8c39913c13fa61cc889c9fb31adc35882a51f8f11d407b4fa186760202005d03f00153e5e1a282c89f231b641f74f8b9eb63df27bfcf7d096a00ec4128fb705953df625a85209d970d147fc4ec98a761b4c36c863909591ff67cf87fc9d8f077c752c4fd02a50bee28182fa9d2f13d417d4e87889a11ea6f0c4f920d121b6271904e90c30134825485b8616415a42cc161210d215e3708e86909f1b847cb43f389c60fca3b5c04d0ed51ce602a87389083040c7ec48398dd6110a418c2bb1bc120861249042903f0134418481d80aa41d240ac2b520b1204e02a90ac80bf03e402f48098dc23a5a403c6e51d49044607c8110821703e4085410f81f2043a166c2b3059904f607d813c826f03ec09b42f1856a0bc209cc0fb02711c2637187088e1f1b8c387470b8dc61c2a383c6e30e0d20160fa8fa090031b847bf47ff8dc23e2a379c6e10de51bd637086f48e1b) (ReplayFast.packedGroup 6 0x81e103829d10b10c7e17c80491cc63f4402c90a51c92072470c81371dc6013407381c51d9e00bc752806b0ea63edc1c08323063e3e5c7944fd185f23f440244ea585f201247528fd183c23c0a752ce631d4a3ca484c82011e053a96024805905f2386405f90911c91398e0e48e19038a3b3c01782f9009204dc771804d01ce41e479182f9009204dc77184ef01ce438242cc73d0f4a07523eac4f10bf61b542a441c980920be470c82ff07023c8c18581c91e650e0602c884883930be42788e1906123f441c041c585f238640e281c905fe2124791830b06123ccc79484f10996152e2fe854a8393071417c81c91e4613ec424875d88263f32241c3dd2079071602480591e4638640e28f330616072617c8049026e3b8c2778eab1c320134073825921ae204c12388590f2e096c0368acb00620e8478b83271e51071617c8049026e3b8c02c8f231d56003407384cb0256087440982470f2a0ee413686bd02a24002073c04905f2056409b80e71dc504de02b8ea481cf058470c4099893a1f52039c03f0251012673a8e1901ce3b8c0b0802d1cc601247f98483026e3ca405e80670ea61d447f587cb02723c0c0e1809903fe0664039810b1d9d026685182f880e7386473a802d01ce3b8c0b08e63009202f403387530eba06640d68e4900e6026419f83451e2e20641bc831d1e4504de7f984831cea38640738ee302c200b473180491b6a04dc03688610ea207140e487cb0eae090c3db871f8f860aba085c227021504de7818e7521323fcc2578e1901ce3b8c0b0802d1cc60be417f90891e6613c485b854b0ea61d440ba8feb0f963b3c09b822703861c7a844c2ff095e12d425b84b31e2e3b3c85d8f3c9fe739d470c80e71dc605840168e63009242247949099211e3ccc866806700da02e41888e491fe63c5a866c0e71dc6423c7998e191cc601243a887cb0fc71f8c755508fa1123ca47818e75213238640738ee302c200b473190b70ea61d447f587cb211e070c09b50b79c320124869413781ce3b8c70c81611cc6012409b509985f2181478150899cea38640738ee302c200b4731804905f202f4033825b105642242f28f030bfe3ccc27183130a41422678190891e66386473a802d01ce3b8c0b08e63009202f403387510f961d4c7f5908f038604de09b82471d55423e10081ff02ea06647fd8ecea113386473a802d01ce3b8c0b08e63009202f4033825b10561d443e584e306261d5c13185229fe70c9c84c4fe789ae42da7e8c5fd1e513cfe318821a9e770ca479f40e781ce3c0a6dbc6c5005a216a313c4d700860b8a0a8c5fb1e7d039e17c8e1901ce05442ff90d8834f158c0cb415185f2077c27e862705f2077c27e815902a600340a881591c320be46db81671d9e04a409581ab034e083c14582a70bbd039e17c81df01ce3ccc0b985ff04010e0670c82ff060a43442a540e785f213f47318e191e760e0417f830b01ce3c8a1c0ce1900920e047248fd11d9e00bc0364fd19c3205bc0d6803f0252135c17e8f169e770be40ef84fd1cc636dc7608ecf02de054c0a8800d00b63c8c1bc8f290c0a3f442ee82a70926158c094812b03564052760c7531fd61e2e7578e748807128c249867285f30be47554381805601248474001800e000217cc4031c320e04724802b1fce012c0368ec11d9e386402584030702392479d82f91e6613747f3875304b63edc4158ff31e520ddc3c58ecb1e4612bc2598f171e7a010c84483ed1cf93fce12d882b1d823b3c86685e51fe543362018f3b05f23ccc26e8fe70a423df425784b31e2e3cf419390bb87da42de0218e7c9fe71d4c7db82f91e660ef47f9832721753fce2018e190702392401590b69d8338640258403070239240158f3b05f23ccc26e8fe7096e1e2c7948ec10a4217947f987531f6e42de1dd83bd067e0c9c1648f169fe73f9c2018e1907023924025802b00d93b06025802b20a91e2e01584dd017e17ac760806a88070be47998eab08063b3c25b8ff288073864755804b0702392417f82f91e660c4c794830b1e460c4478b878b00563f9c6db881906a20d741ff80671fae1d443e584029fe70e0472482ff05f23ccc70c83131e520c2c79183111e2e1e2c0158fe70096019c70c82f91e660c4478b830b1e460c4c79482ff070239240158fe71b6e1d4c3a88feb0f96043c2018ff3216e0ffc1a88fe50922126c16f800f067942de1ae83e905b6134c876440385f23ccc79d8e1900b601642014ff39c320be4799830b1e460bfc7eb44039dc6437473143ff88060ffc221478b9c3236dc05c8e6300b23f5c7f983b708060ffc1a8844287030be47998fe71c320e0417f831306160c447948f231e2e01041b090cd10320b7425784d31d9e0f5c79e802f1cea3aac11680cb0f16043a1c0cf031c320e040248e63009a3b8c023909b83ba42921c0c2f91e660e0476784b720163f9c70c806d0ea63fac08782271ce90e068058fe71c320e04731804900da0e04731909b1e050e0601f810120160e0479182bd05f23ccc7f38e1900f2016401380c921be01b43a887cb091242dc1f880e31d55437e70c804b1d5542de02c8e19016e3f340e18503216d426e70c8049007e0be47998f3b0ea2096c3e5882b21363b8c86ec1cd06e5433618d883087030e04020803f1e2e3b3c73a8fe71c32013c866825b2101)))) (q (q (ReplayFast.packedGroup 6 0xab41e4903922d9461623d8e4b9c961c2a0cdc2a30335460e23a82ad0e354606199844f085945fe1528252a2fb197c37e517b850a09e408981b89bb30a340898dd91d8145e622c80eea2ef42e485751758b4a1c028b9c08f01dd45c615585d30e3142be34b90aea2df0ab423a80a70e36173c857516d855a3f1a8b5c03f036a04b21b2c35706ca110a8b4c05b063a101c17d5167805e12dc42d4851896221428b2c50102a945462799150a2c7156c8b0c4fb0bb1457e37b87288ef3137c35f852282731de409c515d848e04ea7d5c65d0dfd0d7e1af85a68987130c7d54e6584ae39927d5c03d1f55406600e9018a2b705040f44fab85923eac7fd5159896a0b228abc6ad0811454e18d9152a2ab3f2c37a515386be20628a8c6d30a99453e01f914ea297010c8a547d78d5a09723c8c7d70f21453e26881b50251453627c85dca29706bc869513589a644d28a4c4190c4d451e25881650a41451628e8f5b1d95436e02d90daa287116437a51418f421f1a89fc78510d21bd289ec6a104ad44ee39086fe93df28f404b89eea273194431c5135864e44d289bc4f10bb144d61f682daa267128c2d7400180560002898c04f05e144be2ad9012a25b156c38e512b82ce01b2894c2491561081e103810c80d3013c05f8068a24f131c36c8546a24b101c12b51238a860cba403c45d051e201a890c09701dd447e09f817ea23b16242ca84aca2270e4c224809701de1224889511b8286141288cc6eb0ac2110a88bc4690dc611343ad511585760afc1b4511388920d3a888c5930b0e12b2887c6570cce12b2886c4690f16442e725847a9ec706140588f62a213127424886729ec70a842e38f62a20f16641b8510583f204fc815817f050a17ec0f55103889a43da3c5c29f0f15440622690f71f5e11ea87fc3a108ce43f622690f721f73ebc23e50f988fe030c3b2c765102d43de04680eea1eb0ab439850f3877a0db2707cf111c1e0c1478d406f8bee01ba878c30f061a385a877cf131c0e0c4c78a50ed80b21022875c4d5025907c634c84710e3507b60f8828103d920262248fcb101143a62cc8368a1cf0f0c3ce50e3827e0962617c5d321c12fc6356825697b730bc5f8826317b530be134825f185d2b6609f8ad903d54386155871ca1bf171c0ea4f559eaa1c2a7b2c5c71eca1c3a86cc7a3039d053e02b814e8a2f145c78050d7843e1eda869c4d102511cde0ea87370711434622a86f4a19b18cc1ea50c78d361c6a85dc5c103a942de09f81ea8f1711a43c550a588aa2022851c7250ba619da1a7c333069d426632f86fea123052c815508f8e7e1eea846c6a50d5642262cb858b09593c0e2368f02a0f318ec7b6506385361c2a78bc46f1e2d40f632686f2a07304dc12c500b822608d27f9c5bf0e193f4610782389f2f10e41b74f3d899e39f241dc14504a50d2e2de883a85f30be41a54f3b9eba1c32799c2151e530f340694f2382ba3b4a3fcc7850ff13c5e2de870c9e0719fc3854ee388b215a437a4ecf82263b0437b81b89d83044c11b4eab8c7608e2752c333071107262df883a835306a4145821b092a072273fc59b1f7139d63f48476907720ec3864e638f4e0742724c4f90d6138667fa86729bd7171c38647ef8e1a1fbc1c44ddb884e0f7a6ecc285037136d604181ba90bf11bc3d447e38c8a3db23eac3e708851f4623782e70d1a0f0c1fc47c18d1a1c2a3d4c29f0f171a043854771889e025c06d80f08e6f1ea43f845fd8e92218a244c7e70f010cae33c870a85f31f0443342e1867a110a0e4c4a30b4d071633c8256833704fc0f441278996049a0a8c151033601540298dd8833705446f580511bb50546025804d009e39fa073ce5104521cda02fc4c70fa90126024819b20160be40e490df00be13c40738e1900da1d4c7f58e511e7a3cec02f815105f1012617c804903920e04791805f1c320c2479485fd0779066e17c804903920e04791805f09e238640cd830506123c5c79485fd218e40e20cdc05f03363b3c17c804903920e0479181711dc6402c86f80e7038a1d443e582e08393017c19581c886e713bc09c431f8ce619b4107877085c3204c75541c980be066c2a185450a7a0bfc17c84f101ce012470c8f1700623c0c0f081751d9e130c2ee84a303921d4c7db8feb0596394408783d720c63cf20e4d0df0389017e0cd8e1900be3b3c170804d03910b86781805f1d9e0c7c7918f3305f213ec024805905c2386473a802d038a1d443e5819b02de1f8c771431f9c321f4418f41c983923b8a18fce191e660c2c0e287511d561f2c073804905f20c7c120832310263b8a191c05710bd0c7e70c8f33061607143a88eab0912422c73a41c982de3c0a0e2c0e700da386202fcf3301ce012405482f90b6638646da802f03923c8c027830b063e015c771806d096e00bc3a987511fd61f2c02f810f06e606140e2431f9e660724791831f1c923864073830b005e3b04000431f8092424417c41c98212066c02482f900b207247248079211a05ec0f380b683930be427d804900b20b8470c802f01ce0724103c78d04b600020e4c78b1e650006000806c838b138c0268373040e1d5a0cdc0e7009202a417c85b31c3236d409b8ee3009a0714767802f0392398c02c8ea500d61d4c3a88feb0f963f448528e49063e3ccc27184b700be0dcc3ab810f0336) (ReplayFast.packedGroup 6 0x491662a826116013dce7b9823a8e27465c3899244a4c732fc8de8b6ea4c31bd485784451f094976142827b20b546fe059802690af02d40a081f290870a1413d82388e27465c432884305fe215c19f841d0e66499c38984af05a249748c6926924c249b4101811b0a7a46fa92ec2d1095e0cfc17f92628e271c4c39985d50bae16cc42182ab0b5249743529269247649b6782857524d72d141318b6ea4d332fc1318c54a4cf1ccc8c1526189a213149305265842618e2931c4d5098e498601e820303be05f23c8c7910905497e14b82aea17b23dc47d84ac807b3aec7758f01219e00f40b490bca4bb1b9c23a925b24ba12b447d8f850aea0e8c222883ca4bb46f447b525b934e26ac25648578b66210c2d6925d0e66496c1d1885716aa15d441e8451082e31fa92ec3bb24b60e8c42b8f2b0aea2d5292dcc8d206e2db273bc2130ca639da922d245014d0c9e1b8832706dd496615586e7247d495e05480c4a4ab1bd4929d1e510d1210e42180a70e66493e92780a6a4a3198411d476f8d321dba927c6d123e549361088026a477078407b4843a476062c14682ab1086168c925c121037249260f08fc6908717542eb85b3108607d415586e70f7a4922421c2ab0dce492c2b487bd247e26ac4a783a30bde0a5c8f28842a497062c14682ab0dce06e4089918d249348fc923c8cf04c2253a922c41d0e65490e263823aa47748ec91ec1e12479490633086dca47f0a347bd8f95042612b291ec2ab1f8d48ee2ea85d70b660aac373923b0b4e1334090823aa477062c14681b9020204847bd8213095a48e64d589770746215a89fc459227e471291bc7e7069d48d622a857b0dea219c3a69120832f0a2c0cb8442a46726b44d8911ca46318ec11e51ef8d5647ba917c141016a07b2916c1eb244a07ba0cbc3390676065a82dcf9520b60a2a915c03f217d48a601f902ea44f02c45cc52238532488a912c05702a905ee089817aa4470a5c5cc5221a03212b401180b69f9f0aac7e744d984260a2a16ac2d50cd6136290fd17318fd487624a84910d6d486e8d7823ca4330a2c7ca818f0959485e8b98ae8a42b02c44895213831a02da908c6330959483e1dd8efc8eeb460c3ba80a6a41b0eec1d18efca41701f40cb5209a38a2db2902d183229a029a8ffc4f9031e17728f9c475055a0f228dcc5d7095921968cb8c19083a305c43291b923e62ccc8ff8b87239b473474d51ff84d6480c55d854323f707e40bf51f38ad216745fc84550dea21a43a792051d362e1a8dccc19182e305439991fb0ad247cc8dc8b86a3e7098c5f182a704d62aec497893323fe480c0fa919f098a3e8c8c1855b23df1a9425648659832465c20e8c1710ca48245c38e9b0f8a3d7c3f18c030efa47cc8f79209a40a2ccc81b8bf9076a47d4903c26b157548162e982ab03ee3e8c901c26b04c62f8c09f8aba90cb306420e8c17182a1ccc8fd8865170e3a6c3e28f5f2405219660a83a323fe141c9018865107e4802901c7e30832300a900c0a70b6617c28ffc26b04c62aec5f181f5223d46e68dc8e9a869f0e5c1a751fd831e42e28fdd1bd166547e634d903923ef1a6c87151f58ba6150c0fc861ea3e72fe41da82cf06da47c60419178a3df2e1c8f6ce9b0f8a47ae3be9172a3d30e8c2f751e78baa42e28ebc0a70b66475a8edc5d303ee18728e9c29923122e1a8cbccc91836465c20e8cc723b61df47af87e31946116c8e95037a14a40dc434826f23cb1d3c15751e3854a0a2a8f0c1fb0226477e8bd8234a3bb063c2b351b78f7a316a8cbccc9083a331c8cb91b723b71f148ed51d58a8646928dbc569236d465e66391d5232e476a853c03f214d476e74d826b04c62f345838c5b23b304fc107917ea3af02c40ea51978f8a1df47af87e319463db48b9863b19260ed41679196a3ab331c8ea86450832328a8eaccc308b246f47b68b7310ce21a4146874d0e9e03bc74d808304d62f3458381f51f2543462b990d0a3a745cc64951d1852e473e15791cd8f8a472e3be91c4a393046c0c04dd983f637628e3cb73238b116487b51c383f2457c30e51c18b6607428dfc2d109b146f640091bb88b23e6c87b51b98f8a46de7af9142a36b3a6c5e651b3895a46ac8d8c14d04a946be14281bea15718fc85551ad821206928d5c6950d3e12b2048c091034546a63d187c2a10f083c84351a583f646928d3c3310eb546960898180a3470a340fb81212343062c0dc515f8b9a174425641c985420722713c6e31c4d451e36b915e840f138c8a34035806a081a814c30720513e2e1868f8a9fe70a847f9518f83ee463a428c4dd10a11de6259877897e30a9c5f84f6388de3d8a883c45f220d3b061468ec0821700e408550dd809a43721e3c2b9078d083607f820c831303f40c4479b81fa1e6a8cfc1f5233d1f0614f87c0a2fb0a3c8be509b80ae426a867c03d219d0dce02a8372a07b114481e44838076120a40ac053102945ae268916aa15b010c85642fb80b60bea75ec0431d79467e15585d702863e8a8cec449074e11f2890c45722410d2e234839f06953aae7af8eab1ed9466e14786690471466609f902a8f8311b43e0519786d2465621e83eea327114c87b517388ae45ca8c8c46908f5463e0a185d11f454636152820f22fe45b412b81e70d361ccc053518b88ca3a1a8c4c5d3230f1c94053503988ea)) (q (ReplayFast.packedGroup 6 0x3e0e91182af0f8a1df495c92b3077a0e7490485c11d22091c464417ba32e05ea47cd2c1055d05ee23a82ad255e05ea1bac6b7042608d20bdc2ad08ea01dc47c927b0b66488c376821d0e0a00f40bd8bc7174a0ec415787c70ec620fc06285f100ca141c1ba8aa691f30ab423a86ed23e6029c42087330d9e0dd491180a7055e1f147af91f30dda1ccc15684750402491493090d124dd05ee03b817b1d3616cc91187c30f8a1e8c3be8f5f03aa060c47c4ef7822606fa47cc28d20f2233611d811304023b8c938417b855a11d403b86ed23e6029c42087330d9e1b240bd83750dda01dc10e8705007a0ef4100924507463bda0bdc23b022617049224077a5521bb410e8705007a16cc0bd8077041e45fc097916d01524b24464c2990fdb075c8d48e9a80ef488c0bd80770162473c58f46438f8a0aba03bc17b0dda0874382803d25924aa4156922302f6173c2e585b30bca190c8e587251cee01dc89f90bc80ef179491186432396198429a823b09a2046c0fe8625071e01dc7c18b4480ef098454988cd119201da321ce9b0f861f143d1877d1ebe47ac0eb81d5257203ec09a8185030e23e422c8f6d0c861bd20bdc28d256e4aa42e785cb0dda0874382803d0dce11d4156929f02f62e645d287ed21b21a6482650d984c62f223f6c39d12260ab414686e71f2a11d42e785cb0b662ef4173846b07161fb486c904d24a242ba86cc28d25263aaa0bdc2ad0dce488c2e785cb0b6605ec75182af051a3e543e187c50f461df40ea81830516084c91091f121b105ee911871f055a0a343738f9508ea49ec91185cf0b9616cc3d181d503060a2c109929302f6491c256925182424942949c2130b9e1adc8c186030bea4a4a954c6ed043a1c1401e92a925864b2e10791f322fe1aac352812f020645b493f80a9258a4b2658f8ba5258f11641ce8f4ea58b0a647508e9b0f861f1422c87a31ebe3aac8f581cf0de61bd413d8b550c7615a485c823b02364a2a961d19725514b0675587c4a57f1c9433b52b7841e2192954d2a9256d4af68e28b62a56f488c15787c50efa4adc95c52bba38a2c7a95cd1c516894ade053872504c6473295ac39d05ce0e1a959d1c516954ac691182ae8de308d411d917b0c761bc20bdc54103f605ea954c6e7055a029c39292a89bb315a43e28f5f1eda18ec6ec926ca55f02a407b52a9a4460abc3e28f5f2286488c2b492a8831315640c488350afd4ab6615839d1eda031431d80651bb22b2a954c28d2552060c145926d255707ec8bd52a9855e0a34953c7c50f861b8475582050f6d4a961079282a54708447bd51bf855a1b9c7bd821108ea029c8f987330d9215e407b85c5816a46fa2bcc11f04750dd6089817c8183042411a407781620a740c286e108b202347a791c50ef61e043d187b70ec61e840e781d50412082c06081a3033e13a409985c506ea15e40178077211d4a768ff9196a4ff45fc93f8152a32f083c1468865854e1b9c8bf828b22da06342cac057016d0b567cd8f6c807b21948cb803d0b2a0b5494e52a18f421e0294fc0a922d94a7620e91d525314a6e8e28b6ea533488c15787c50efa49ae8e2926aa3ab10748ea926da53249b4581529984d6098462b5297a2e630e294ad17317554a4e91182af0f8a4a463be828d24e94a3e8b9926ea51b047c8104fa59f4a12b2945d0bd095a06144895289872e030a86cc28d0b2e40de09081be9d430a6474d818521b21f0a16ac20f22fe0a9c12b86ab22da015c0a98543234a1a94081847517e2107405b8fcd003e008c03e807f00f20b548e68ea1206e4a2c1da911d06da42e4944528b88b23d4c5d54ea1963e3a6c3e28f5f23d61f8c5aa8b5b076a3a8216ac5430dce172c80991c9023617e430282d5065e0f54168846108854a2616891eea39b2f248e68b6ea50b19b411c51f5816e45b28e5cbc916de0a6489fc185239516562ca841d007a465c43285d3055647cc942926b250e474481b8c39076a44fc2b491f504d62b2a943d1d118ad4a160fb818b1f4614048ea922ca4db098c5655267850a07aa2cac41d007a465c2ca8864a3773e24157511f8a861c4e0fc911e8b2b16548dd85950e26083c3f1917f027e10641358af2a4670b3c1b64fa58a6e187a389d0370ba647cc35286ab041e26b44d88c8f24660ed48bf916d03ba078c30f91e70a6e47ba2cac5d323e61a9435591ff16de3e943898b550b2a0ed48fa826b15253e967d288670e9a45ca8ffc20f05561b9c7bd4f058ba6029a38ac56709591bc62b486f08e270aac37388f711f62d5485e911d24ba479a01ec865232e1c4c20e8733014e1ccc933871524460abc3e28f5f1e0a43448ff81ff007a49b28ffc28d24460abc3e28eab09f2084c20986b69e0b488c15787c51ebe32fc3f1841919391c5693387150e661b9c107928523fe07fc94388690e9e3a6c58f90370aea00f47825287a1a200f4782857516de3e963f1841916b500f617f85ad1f4a12bc26882d1098a00f28ffc20f051a47fc1455285978e3a6c3e2877d24124a0e1468eaaa503116c7c24841908249fe02b916ca4c31a6c1469223055e1f147af877d0dce3e5493a86e70ad2168c2c89260a4fb044c11d527b864603da93cd1bd163d49de5b68bc70532061474d91a903a149d69389273850a3aaa938d1f1037949be61c826115d1472e0ea91cb0f49) (q (ReplayFast.packedGroup 6 0x466a420c2ad08ea210201ac865006a3f1e9048c5a86eb023c7a64035a4da044c01a828d244601d40539183055a13e42db917524d23f0c64780770756023c3c08763018602a475183749f87098c8dd92968b6f31641318cc4830f061c2db81d49e8706fc37b823a806b488c15787c70ec61f143be873324da044c7e38077006a03bc229921f0cd208ea01ac2af0f8a1df48b9929500ea3f0c08981590f8e20fc3b183bb074602c42e08f43018a000c2f7851500693f1e14682ad1ca616943349171037e020c0778fc708a602a464e83a3018545c6142823490cb45c410791f110ca3c149308cc6a3ff1b9c3728cc890cb47c48b8820f10ca47fc372828f2336492c15380a7051645b42e5920aa3ff219403a9171041e4912432d1f122e2083c14688650dca166c37e8f830cae199c9134865851a01d44329170a3e345c410780750d7247c48ff92570e4649861359199160d495e8cc826b160947fe03a820f23fe49148cd872324972f345b98ca308a63d4a922ccc917962dc414c8185055e1f0c3d19239a2fe45b409780a9039d47fe03a820f051a47fc3918bcd05320abc3e2877d22e6324c72982350cae199c0899227a2fe0a9414582570a02063c80c8152a3ff0a34432c20f10ca33228b8c07522e247fc62c8c5b2443174c39180a6a3ff45c48ff8f052413098c66351ff80ea098c8f8ccc70e4633128efd21f22e6464c5aa51cf8b321c028b8d22300ea473c1318c5918b60a3c3918807055e31043e284530efa43dc94b91711689473e6638cc5051e1c8c15788070f8a327c3be919300ee2dbc8b8c59d0e0104c6582813117953e0e08981fb051a166c8ef4deb9eb23152195c46f1bd501de8b98c8e80eb01dc8b8820f00ea0a6c19540758dda45c403a8f8300ee473c8c691d1a37a330a8e7d18d16e545c603a8f8322e20a6c15787c50efa3d6490451719f064744376821d007a45c403a807716e623ec47b8b4505560a5c22c82af0f8a1df47af91eb22f23db437a8b55010618ec2b4823b0232473c2e28fc6a2e301d47c1917123a347448ead1bd18a945c65a2826115253e0e03b8f83053645c4107832b855e1f0c7ae82a3065545c603a91711f05473e1088f2901a6471e7f39177886210f41b8517188de0a6c15787c50efa1f0c7ae92b90f824af43d4841522e13e0e03b8f8323b201d48bb8c5b20f2471a8e5c5410c3946a61088f28a2ef01dc03a91770f021df43c287a10f8a21a4157826f052e2d147b6808d0c76067c8cbc109047545de8c4926aa2e34a1c5b75079852e46ea7c1c6ed043a00f403a80771f0641e463b8b07238e2dcc0328781011a1d8c1ce80c6a0f3174c95f916d01523e5c83c806522e21e043b1839d018945c6135929aa0f309ac63a4f9795264b1c56d4f839f0646249364dd9820e49320bdc1f7031605ea47cd0d922ed05ee15585d322e248b42808fa280eb05ec03b829b03863d6403a46f19eb22c02195c25708de0caa0bdc07702f61bc466186ed043a00f463b83b10e5e3e5c62d8297055e1f1447c81f51bb13e5e3de83bd1b4920f637a8f9b22f11bc60bd86ed043a00f403b86f1231a0a5c15586e703160a343768c551296253c6158459237e0ec47bd85b30bae1754109883d095a15a492546f180ee1b9c3de82af0f8a01dc37888f99ebe1df422c91790dea020c2b490c08de30abc37887c4919b10bc7cb46f19ebe41e4376807702f60aac3738f7b04261bc40fa821d007a494411d81ad035e23342d985d70baa48fc1de923905760db2466c6e7051a0aac7ca86ed248e46fa378c47505561ccc87091830bae078475186b682f71794376821d007a01dc0bd8c77051a070c03a8295052e316c107917f027e1ef47558b0708760e743b0806524ae03da0bdc0770ba607dc1558fa302061b9c951818b1f9e0a340e186f1052e47fc4a791f30b8a3dec280811f042642240dc407782f6233403b9279178d01de0bd80770dda3a6c3e2877d0f863d7414c872f119a07fc90491c70b7e472c38492b904963a52466c8f9053605ec15787c525060a6c15787c51ebe41e43be828d050a233247cc077179a3a6c3e28f5f0efa0a3447c84591d5645e437a8285010615a477b8f8282f701dc0bd919723520a6c15787c50efa4aec8e5c29b055e1f0c7ae820f054a45fc097810304ae19e4280870b0e12118c23685b301ee02a402b8ea102a62d8c35392c4a3532f3474d87c50efa471a8cbc5e500ee465c5e6829b00e9465e47c817aa2ef0a9412b91ab227f1bac0c7828aa1b30a340908661046d23e614c828d041e23e20bdc17b24460abc3e2877d257201dc8e39299055e1f143e18f5d0f821df48e2841516c505ee0bd92230de3179403a417b9d361f147af817b01520a3403b86f11f0641e411c827f1d46489c74d87c31eba43620c4c63b047505ee91185e502f601d61578459051a06643e292a70efa3d7c8bc91731eda1bd403a84b9031105ee74d87c70ec61f147af877d0f863d7403b91d50de205ec7c1841521b24a5c2ce92aca1b31f041308afc9f07316c6ecc261160d1bc614681fb02261bc20bdce9b0f8a3d7c22c8dd90de901de376821d0e0a00f403b817b1f06083c8bf92cb025e45b42d980a9217b49dc46492789f0711d415692af244601dc15787c50efa05ec0ff86ed043a1c1401e92091f0649e2826d17723e5) (ReplayFast.packedGroup 6 0x1f147ae877d0262083c8cc828f041e08d4151859908be1c0c33386570dca04a400a905b029a45fa098d27111f243dc0988b6e832f160403a803505360abc3e291df0b0200d403a828f08be473c2cc87030e4e195c7e1917b041e117c14786e50e0a45fc152814704ae1ac42008405032d45ee147859908be1c0c33491cf0e4e0a6c15787c50f3e1df43e1927124ae098c9304fc38b0201d401a829b0dc60abc3e187c50efa1e7c147845f239e1c9c8f8925704d649822c0c0750b02197c93e80750b02197c72980351f8641e632f828f1fa13f0e14d82af0f8a1df49474e5b8b361c9c8be48f988a6327c21084530e161a0462045859c7602e472d458180ea1b9447c87bd00ea0a3c47c820f046a044c11c86670cae1b9491344858b0a12142c048f980ea0a3c01a870524da044c11a88f90e620a6c147917520f23f0c62b50798536098c1578f8900ed23e62cd92aa82631a0409845b7841e1ef415186eb236506d62c490b880eb01d447c81b5006a0a6c2db4e77a326328247cc28d036a01d44db89b31cee083c47c4e7780ea39dc62c5045851a46bc11a4f75822607ec0dd4e7780ea06d401a829b055e1f0c7ae87c1082a32c267ec7c30f8a3d743be8f03232632c42078ca0836b00d403a8cc505360abc3e18f5d026219e4340908718b104c6237870a806b00d4098917b19fa06d4147865f1cee3f4462d4e778cbe06d45b98e770f8a497a73bc08d051e1df43cf926b235933f601a813122f606d403a91ff236e197c7298c9320f245ca0dac28f0cbe1c848be86ff085e117c87085d31eea197c14787210dfe117c21790e10ba60eec155871b0d3217542eb84451cee45f440385790b4206d492c925b131a26744bb83a30786023c8b9833308d633f4822517b826200d403a8cc9055645ec1078774a2f701d462c8297006a45ec2dbc64316e21df48c985b6a2f701d40988cc9136e26cc01a91ff231a3c148bd518d826201d44db89b3199200d48ff872522f7494415591bf225b175c2ea923e826300d403a8131041e44b48b7c65f051e08e2896ccc91d9f0a9c3bac69b04ad04c691180350262197c1478775179a3b3c5b98185011a0abc7a987c5088a1e7c381856903453b3e32f8e5322e2324a3bac131006a1c848be8ecf0ee93dd611d823909a209fc89685aa9d9f04c401a865f051e1c8437f8ecf244649ac3bd87a30e4245f42c385930cbe0a3c37f842f047608e4080827f04261c6c38e8697215e16cc9458913242a0752767c1311d9e00d20dac1b5014208dc010802304fe42bc38d4ecf8e4245f42c785a10cbe0a3c37f842f047608e4080811304fe1c6c92390ae8263488c01a807519922f2c0988ece9def198408d823a9d9f2dc40c2808d055e3d4c3e284530f3e32840cf8663232d04c603a8bcb18b2488c0988ecf01063bdc66080a7230616cc34c8cb101620e8c23580c30ebe1d843f5877d0712108c0774ef7826201d44db89b324a22192767d22300ea31640988075136e26cc9288ecf014e460c857818f0ab63dd2767c9b71366219605385cb22dd04c603a8725055e1f0c3e287c70f461df441f9173192204c404180ef08a616de20d8ca08263494466089b7136604c42b48591215e47cc2d991e8826333041468bcb016217040ea81d703063bdc098403580ea47fc4328035041e16dc1518ecf051e466c8bd87bd231a2dcc6618ca3011a464c3c0828b0f42060c0d185690aee1c04649518d841e0a3c7e3517b806a083c03a88650b6e3b3c14791ff0e623f1e151917f0516078c8b64ecfa31a33222dbc035041e219403a91ff0b6e466c7e3924b1d9e083c14782a7014e460c145856322993f1e03a91ff10ca00d42db8ecf051e45d47e38bcd23da324a8b8d1bb22e53f1e767828f041e45fc053916d201604da767c731054e083c147917f051645b403e85948b6f00d4107807523fe33245e582a705324914157828d0f860a2c3d18183247102467c28e82806b00d4432807523fe3b3c2db80911f8d03061559249014d0246934828f012245c48cd82ab0516060c8bd87c5055e0a5c5a29271011a1e043d080c1033d49e608c8234a2f71df43cf9271046a098c0848b6f011a067a048c091252e098c03b40918f021df43d087c5055e09bc14b8c39168a15dc0485171a4da117c8b8858d0b3e08441098285020e11d47c284ad0bae050c8f9917b09e63d828b8c45f22e249b293bc2ab0bae07ac906c50123e5482637b8238a3bf1df493591730f3e0a3c8ef8b550cd202348d6517b855611d47c284ad0b8a175c0f95171851e1c0c142823123ce0a3c1558f9508ea3e1488785d7028647cc279817c9f0f1e7c3be828f16da49bc046926b24113b3e43280351d9e3e1c146917524da49a40fa920c9f0f01d42db4ecf8e661cc40c5828d22e249b48cf8f871d9e45ec08382130b4a163c37b85a1095a15e401180a0a2e307d4936403590ca00d403a9171244616dc8dd880724e2098c5b79193193d49c65a29193188149be5b69193193949ae22f845d23bd45c63999223055e1f143be879f22e24a5422f9256a2e3488c15787c50efa1f0c399926104c62d148c990f7030a45c4620526196de464c87b8185193e45c62129170a4af0a3c58f808d23262ed4904c669235b1c0c11d8569235945c68b887b6a3e32a9c549818523261edc5799171840a))))) (q (q (q (ReplayFast.packedGroup 6 0x39da06ccf9701b242f28e9c1850532073c39e812f040a45fa16ac7252319036601a829308b2036416a8b33182e47143be8f530f8a2e1c09a82a903f2480c60d82630dce174c8e98be285ab036416a91cd84d2097c62b42d581b20b541568269239a441478251d3a4ce3f1a16ac2d5261e46d63e2813481b300d406c8b33238a1dec3be87a30f8a04d460d91890e4a474c5c3818523ad03668da8b45011a47143c087a125a24624911821f04be03640c28b98a5a346d49688b4584be2d12968d1c50efa1f1409a91d184be316a8dad1d10e4a46d2931c2150b8946d62a091b4a3ab08548cc51d18a8246348dad1d10f8a1c4c09a91b4a3a31df48e29304a17b42f47cb50d783c207fa85ed327217a09a493150bda64e42f486b43cd879a0f2c10d50d784be475203ec1e500f942f615290d708ea1a6c8b683c921c6096405485b3025e42f286bd1d1026a1f143be91c525a140e63bd87810f6e1e8410f478384aa04bc0e8421f84e6087c0cf40d98dc21e0c8e240d581aa03643a14fa58d3640e27cbcb0508b22a4c87b878510d21df43e2803515763e5c0fe8203026a2c1c8c493329f2f4c745828459152643dc3be87c50f021e843bd808d0dc200d455d8293026a2c1c7cb8aa70532061486b819e9f2f1164549916d01523d3c1c786e7119e232c7e38f97050a085c1cb83a324ee2ba4580911d23ce174c7d253338ffe2c0a998c03f099604aa997c09d01363ccc0135307a6364c1a996c26f033d4cae12c90830cf232c40ebc46d0e1d074e0eb826f03a54ca698d841b17694c9e01a8b33237a3052992c56906d94c1698d9304a4670ed49194e5582ce3952991c41907794c862ff80a6a63b00d498e931f95762b2e12f8acaa63b00d497d531b88a64c6606d80eca61f1df47af930ea62f4a7c061531588363262989c41b0e653e6622c877d1ebe3e62988d1731f364342987d1c51f1a2dba16acb73198e191c16a530d88b21dec42e8f99a2f23e6437a530b844a020c2b487b7030606f2984c41b15e54b4e9698cc0a60f106c65150b1808642c2982c41b16b54c0e3be8f5f1ef208ac7b653019bd6316a97fc4c70cdd4bf6041836ca5f709841338be2a5f3007c00c91f4a5ef106c33a46ef88b21bbc8bc52f5837a06e401f90c8a5e7008400980a0a5e310e41b552ef9e2e2db2976c6810d1a32ba975c29b1e2d4ba60f4855b25cf050c2ec51b98baa46e2972ccbf1eb2331a971c08d1c754b860f481ef24c2404a96fc3bb25b638c296ec3bb1c8e4b6e1d1839719194b660118015013d4b5e147866908ba1c0a96ac45b232a0dc2639c3a318e54b469688b729be7058c6f952d39eb23322921c4cb248547468e88b72a5a33d645b652cf8946126c35b4c73873a31ca966c3bd05ce3bb2965c4cd0b514b2628086b6a4f714a493d45898c3a188c2c483b6a58f041408181eaa58b08d495b8128a58713442d450978dd6425a73bc41b1ced136637484d8a58300fc11d513b83de07a427e81549b9b0a3c32f913a834f02340478b5480fb01f40d340bb8176373405c80bd1c614af622f87010b1a377a2a8c62d0aa219b295dcf59178d3fd611c92b71fea19b289ec2a522794ae64b98977004d01ce95b80730469431e15390c6a56f08d426a82388e6f0a8405885c708de0e5c199873690770a9441d51e3841e478a7b2c46f1ec94ace22f85990e054a8695081a2a46f48dc3c0413585360aba099c1350266423a957c2a106554ab60c2819e9cef471473b50df854202c486f50cf8686433a955c45b06d14aa614e82a118b54a9e28086b2a537083c5f84e819d0201b216ac2d523894a660978176a3ab47545a246ef8f0a1bba949d20b051537be0468b709bbb37740b48deea51f173c38c41b58b9606d2945c4751f094a1e3b18f22a46313c49185283872e3c8a93dc5010db949c60c581f5037149b67d1926989e205e2791c0b101853ab62ef850482bf057c75c8f231bf538ae1c780f70152030a0afc15f02ca05ac7564de982ba38aa3f7c46f0fdd209e41988269bbf1b948c180a708ea13e404846279bfa3b5c0ae8eba82bf377c0af8de885c70b8c3138041036d498624f84a50bb1496627e85daa4af0a3433385a10df9438676b81611bf91dbe3b784710e664382925cc570cfe312a769c3031c1120f622c883c8ddf21a437745858b0a37f272cc20f02a6140412b4e1d9da605b46f44dcd9b9a387405f8e58a493336c0b68d70817737346e380bb1bf1491e29684aca48b355c0b08cdaa47340042a4923189e60f226e7c8330afd372e6e581691b9d489e6d7816d19d9398609b916c9ba337440b68e60a42b152480084f30e3147fe27986b2a3e314542f851e987aa110a8efd09d2045101615084049d6b37cc0b38eb4880b171c20251bf810210e407b44058e1221c43d38404a36f083c12951af83720a2c3749088a35b1b5411d51a38dd212b28cbd13f095a46ac0a38254a25b0aac896518d8d36460a8bdc46d1fe53f0e1548f7a9f0f165c8d148f98552174c93b922c880b171c20245b7855e1f0c7ae832a8b0311541a386f4880b02c40eb4401841e43643de86e90b6d065e9188f6c82631f1474d40758d5a0f2201ac581006a0a6c03a8131055e1f147ac8f868263160401a8075032e04c414d82af23be1f12098c28f0536117c8e785990e061c9c33482af0f86) (ReplayFast.packedGroup 6 0x364195cbcd18363a6c3e2877d260d036601a80d9170e0a6c15787c50efa4ca206cc09103f600d49828299012207ec152832b01b21c7a195d30310de0caa098ccc1260604c2321c45d1f5509ce13982050f050c7e05b80f6833f085412b40d985421e8c7ae8cc101b216fc75180a9265604bc0e940d9998245ec6584091863e0364048803524062cca048c31f1526067c06c8b73006a2ccc0488b4505363d5c14d875f25dd02465b98035166602445a2437f8b321bea048c13f1eb22db40fc8090863f02341bf8035157637ac0cf80d9063e48843d48b00863f0c7c1bf8b0701b23c0c39386f086ff190c046831f033e036401a837f24421c848e68be3182a0a5c15787c70ec61ea61d1931686ff190c01a8c5b055e1f0c3e28f5d0efa43dc210837f239a2f8c60d87a9182d0dfe32180d9063e1c9c62d82af0f8a1df48c9841b06fe328a62dc2970536316a882c7810ec64c5a65fc71121c5190e18f819f0c861d7e15191048c87067c046831f01b200d43218d1d197e30541d1916d21c602a43568f4f0186302c211842108a61d7c60187eb256a10645f74cbf811a37ac98b83a3197d37ae3b087630efa1e7c3e380eb055e089c9964cbf84d232fa321c08d0c8649ac6618deb192549ae22f8731027e190c4de89b922fe438c13c86c90e0616342cf91aa8c870a6c23782af0f863d74831867921c50c7e18f803515762b2c06c831f006a2aec3218b011eb22c1c68e923784d22c0a321c31f006a2aec565831f006a2aec0cf80d924422c1c371829b0c86060c154808d08de3c0c91b8ae9242e115c19983970ef61e043ce8f4f0fce02a41a78ea30ad203dc57e842f07861bec32e8af29e072c1c14d8b03055e1f0c3e28f5d0efa3c0c8c98afd081e2bca91bc45f0b321bec8e78279119e232c83e865122be42e48d945d1a0fa42ba18fc19f063e174405292e303f248dc14b803524d62fe494bd1bb224149ae12f9237811a4a5c62a8c390f0215dc3f3926a9bd748dc89045d18ba2036418f819f1bd64c749725327a61e4b7a98ed2d908be166437d854120fa194430e85cd20264b4a96cc2bb057e4b648834deb81b20c7c0cf8deb25cb4b9401a930f84be098c60b52e5806a4b7e5f1826918ad37ae22f86e5006a41f46f58475014e460c7c285d70baa1a4c256892f04be252a6f5c03526020dfc47d45d1833e07e418f85d1018200d49728deb25bb332460d4deb826a1f0c3e28f5d0efa43dc21090630d0237aa2e8c19f063e03042e8507d88be41f22e8c0350ba249be62d88fb84be306a2e8c1f906ff106c14d91bb1eb249ba18fc19f011a0dfc47d92dd027e0364048d2d3054604fc372917f21c6041c13c8285042e066c0f580f50b9a1744048845d02fe14e42f9831f0df94b7605292de91f70dfc052808d033e07e496e437f833e23ec046837f1c754b4e2a0817e999309a466348fb833e07e406c803511f6030460d930f1a3a26f44dc813f25a523ee0cf81f9027e036401a870519924c148bf90e3020e09e447d930f84d24b92982cf5918294b4e8bf90e304f223ee34f88fa99933d644d5437f827e33240cd837f205d49ae61c8457069d48de22b8577246d190e0468642a0fb167c5adc65b0df501d6153807491f7117c38086ff0b1a167c83e4643a072190a0d3c4f50959067e06c8035033e2ccc58f829924d64b4c0d3845f0b320abc47b88fb0f861f147ae877d26362d6c9578b730e46029c37d85cf0b963a62969c299055e00d459987c50f8e1df43b1931b16b602c4061839d08322d2a935c19f163e00d459980d916da068c5b99203968a09a468e8b6e83470a6415787c31eba068a7cbc299055e1f0c3e28f5d0efa3fcc21080ee86ff00fc0bb41a385323c5a0cfc19f01b200d40d18b8706fe4a645e6437f806a2e1c14d826904be2f245cc841b176a464c393841b176a114c15286e30ef61e147ae8f9701523a8c07b8bbd08c60f0c3ce918106fe2eac38791cf0cf2474e13c82569f2f02343c0876301860e7420e8ba4834702340cf80d9006a06147cb8933125e0a647b18c1b0e46029c8eb85cf0b961e943be879f232649ac0d18c030ad23a6437d47a18cba1bea0cfd20303fe036401a87a11576305401a8b8723a62f8c1318c170e42029c2d980b1030a0a640468035033e07548c9926b0f4a300c3cf865d034615a437d51d3853245b4054819f21ee109415787c30f8a1e8c8e947a1a40603643d0929984d2097c5e48b991a3b1c848c647a183fe0a6468e419f830a02343bd87810f461d8c3d080c3033e068c2f481092532074a968c00d016d34760c2808d0c861e043d0819f044e3472321c08d0c85480e01a9203182a306c5c38299055e3d4c3e184211eba3fca954c2a51d45480e7cb92bb17993e5e0468185053209d4321d0f7084a4b4c3214275853246ea110c227044209d40cf4d1d9a3a40e273bc45d0ce537be9548b99053e2f32111c223033d33f60cd8cc9850a46625b8c279233103667cb803501b2306490190bd1bde2dc46648035183239dc9334cc9806a306485e8cc905364b446628cfd055d4b4614d854125a21c4c5e552d18dc600d460c818525a24b4e3cf821f0e794b460c287a521bd480e06c8b71006a30647cb92d32406499e1348cc4a40700d460c8e77217b097c62c4e778d3639dc157829921c62f2a73bc7c50efa)) (q (ReplayFast.packedGroup 6 0x7d403d872d055249ac14f9287022e1f447e98f9f1bc203dc23986f926012076154909723460a2a3e8c091022a00d406c81f500f61cb4154926b053e4a1c0c592bb0b8a3e8c8da886b0e730364154809103ea3e8c08b872d260205fc278854708261be69768f08853f0aa40fa813f1f463e740688115013a20b493840d1855207d409f8fa324c2062c0cd80b501661f4401380c90e7101ee06c82a9012207d40c5807b0dca0a2c7ca829f1f2606dc2cd858f022a1f4406882e39fa64b9c0f440d1806a0aa40c586e505163eac2d0858f0b3616947ca81f50166171419e83bb25b646d406884ad028614c47d1916309f21be43218f311dbe3a9c7938f1f05c620741818f128fa30aa40fa818b027e066c10a8fa324c2171214fc2a90dca3e540c5828b006a0a7c7d587d10e4e3e5a3e8c0350552062c14f81f50fa23f4c0f481431f36163c2ec4f9b83160aa4372828b1f361b5c8cbc70318e710bc07b47d1853e0aa40c586e5051607d401a87d11f463e7c10d8011204245d472986d502fd1f4605980350552062c372828b1f563e540fa8143257649c42d2858f0b420eec96d9021095a0cf47158003008218dc3e886f98df231ca3e8c6431e5e3c4c73983dd045b08b4601429f85521b947ca818b051607d409f819b042a3e8c8bd90210b8a45d4393926080f7024406c82a903ea062c01a9197250e01ec7c981b70202045414f918f0a82422437491b50516171431a86311fa617d436e429f812203640c581f51f260aa414f8769a5d23f4a14fc72f012203640c581f5036e3e4c01a920303160aa408081150b8a46d4397811703ea47342c88fa3243e12b203dc035012203648cb92870ed201ec074c10125e61674938407b83ea062c8cb82a9006a3e5c9718fd303d216cc2fa814124e2045c08a915f0dd246d414580270c6e026c03d8ea3083a106c230844308c603a460c8be318062fbc605930d0ff61f42074c32b0ef61e147ae88690e1a0a7c07452e3855207d40c580b3016a4b7408b81152576009c970cfa3236a457a96ec54103ea060295dc0b501660aa40c58117022a028401391b523993e5e2a082a9231e07d40c58f968ed30364154809103ea00d4397926b0ed24a1e499825f129d49ae6bd8f948ed31cbc06c809103ea1da4901c3bb25b63bf20d4c2a920420eec96d8011022a36940d492708ed31cbc06c82a9012207d40c58035100a1da47e981e91f3e44bc0a1927102e203dc23986bb24051da606c80910316027440282a90b8a46d48e6876898e703d4221476981b20aa404881f51f4602d43978035243e1cbc20a8fcd0d76480c2a283bd18e6384c7398edf1e623c7c3b48ea6a43f14c427c9203a5ee1b7239cc2a9212e0a2c2ec8d6909f213ec6e28d990e72351a8e6c18b0286079c2568591217146d637482190515465e15481f5031600d409f8fa30b66456c87b8f93036e156c08081171e0d456e49989b708de3c0e14d8f02a1ef07d40c5819b016a02cc154813f1f4645ec810880525a649847cf915b21ed45ee08a8176a2b7128425385d8a1ef009c10a91969f5712a4012821a9f3745d493886fd022a3cfc00f80a09f2f3e5c844916b235e18d431886dc9f2f15047cb82a903ea062c938861d022e04548af80a10dd2007c1458f3f0c6a1b727cbc2a903ea062c402859d1f26470c04e809b0dd20a2c10c85c522b6009a783d1ab21c539de19884429c5718c479f92e100224082646d2710dfa3ee408b86311ced03a662c903d1881039612c8257028a0a1499781bc81b303645538b45160d0016074800501c9036606c8035191a2e1c6f7c2691791323601a8b4525b91fb613493031989036601a80d90fda2e1c12f8b988fdb036401a926f01b237bc2db470b8efa4c6a098d31b1f3640f206cc091006a0a9406c82910e162f3460d82990fda324c047917302621e04661876303f6166c39385411f7218942178e2a8fdb0a442d28e8919461c561578f8926351c2e06c80910e161c5439392ba8e2b0a448ba92950efa46d2385c0d9054a024401a82990e161c9c6468ea3210602a4207812f0e2a30542df87ec8e2b0abc3e187c50f461df40e985bf26363272385c71501b2024414891750e16166c2a086251bd710741db470b8e16024238ac09101b207ec38a8415191b0a6401a8c8d182a302c7ab917a991b0a6415787c30f8a3d743be9173263637ac0e08e53191a45ec6424deb993a45ec64c4715812207ec385c29901b20a4401a91750c861a8460a8bf9011e3e5a350c2af0f8a1df4195d31b243d04c6047917307564a1c3c040d9806a0cac06c82a5012200d4098872f0a8237ac5a28bcb170e244c14d882716da1a8438585b308de1c32385c25904ae05140a38279050a085410b9089037a06e4013811700f61c52350c6790d421c2c2368bbc968b0a642db4827822a0602384c8270afd04c606c82a5012200d409885411bd61c245e58b8712260a6c20a8b45177a187423685b31e071c345b6d30310dd1c262a082991bd60a9401a8f030c3a16cc5b686791eae1c22781c59d19822d126f5c101020605e2660c023002a25dc050808f1c752db636e825904ae106c0a382170cea124c2f14b458b16165c8d586dd04ae106c10b8674826300d40988bcb170e1ea609a8783a6061f12098c035026216fc2ef8f06826304c460a40d9806a) (q (ReplayFast.packedGroup 6 0x85c99781bd0b4644ba2e6c6e7055a3e5423a8299055e1f143be931b0b9a117c68e8f8501ca1f422e6c299055e1f0c3d187c501b21a6c3f645bb89a2169a072ce530b4a45d433283cd01c9142e2dd82758a1217c2056c07b015a024401a8275170e142c321822d845a2fe42e691728c872e1c14c82af0f861e8c72981fb182a2e1c15686e722da02a43c1828b030642ea285c035170e0a6449982ad0dce3e5415787c30f8a1e8c3be917317f245d42d2916d0a16036460183cd08a6045c0778083037e0a140c6883b016d09d603d80ad012200d413a88350c864c9a350c07f0679190e91187210c861a8241ac09100f602b413a8035105b45d4390932684eb4a6468e882d04ea01de134807681b345b405480d88ddf0ab43738f950dde3ee2416c2991a3a11d4373845f1f0a0abc28587c50efa4c6c3e8c269193d1e0e79f801f803e006405b4515811e4a0a285d16d1ca616948ba82ad0dce3e5433283cd04b205140b79022879b1c448fe91ee81b347cc06c8258853b1e6441a42738d360f220e8c12f119102b604881fb00f61c1401a8273079a30644968931170e2f8c60a829d007a0abc5f787c50f8e0ec43be8f5f107e06a47bc91431eda021404585710ad6074439986d123e616cc2f8850b0836300c06b863f02661eec46480ad0e7d074601a8be3170e0a7415787c51ebe450c2b585710f8e20fc3e187a307621b84498892d014e16cc2f88515182e1f440c187b703a2082c1048132879b01ec139809103f600d43c18bcb18b20a7415787c30f8a1e8c3be931b22e63284648931308b60a7423a82ad0dce029c8c185b322da02a40ea818305160f3488c914c8f0709cc9118783055d1f468c18693055a1b9c14592f9043509ce03d82ad012207ec38280350fa230645c38c150dc20a6401e82af17de1f0c3e287c707621e8c3be8f5f107e06a48a180830ad22074399869b23e616cc13987b7030606fc0b78258903b029c8c685b323e2305a3e8c07b012207ec39c87330d3647cc8b68259028a051c0b791de8e7301ec8c687388f5b0b3c1de473984d22f2474d87ed0f891bc665f80e88ddf163c6ef435988b6110c1ac83ee8c6f15a40dd45cd8f021d8c94143d9879a110a117d2811319036609785b303a501ee04880d900f62c1c01a8c1b23a200d460d8cc9137226f45b881f5031603a487b81b71f26045c11742e38c6e0f4410d422f8ab63c1a03dc0d900f60b8c01a8abb246e1b9415480910522062c1458205006a2aec371846f0dde1734574921708ae023c19983970ef61e043bf879d0fce1eb41a7834d0ad23a240dc8af30212036c1ec822e8ddf07dc37845cd8522169497a8e5287a7166c97a86fc85c701ec5828035157648dc01a8abb036704c49844115842e0952074c1f5027e0a8c7d140d187a618e203dc0d9012207d40c580d100f60a4413c82a9006a1bbc08081b3022e04542e6872d0e7216cc8ad82e303364c3c23780e88e7307d47d181710c391736048807b0dde06c408a810101b207d40c5829104f20aa401a85cd1fa607a42d9814122b646fc07b8027086e034a2e6c09101b207d406885410b9a05fa14fc6d1053d173606c8035012201ec13c829103ea03443778101022a46642a081b1022e06cc0f3861f0e721f4420a85cc8fa317140698f29083a10c421e83b71cfa0dc239ccbe3129e31642e281311e523102377c0d900f61bbc39c47699bfa38ec05f8efc8e7300d437cc27923324c9a171c2e322bd1bbe06c809125ba03422e6c933136e26745b687c085c717141e980d2853f1b5c31c422d811e2fe20d4d179183103a65f18f0318b1034606c809100f60a4413c919901a200d412f930481a300d45f187a918b101ee06c82a9012207d40c5803500f603a47c981b70202045c08a80d1231e166c396829f250e422440e91b50c6a17147848ea325da492a068c09101b207d40748f9300f61cc406885a503ea480a068c09101b2062c0fa80e91f260aa43b48035012203640fa807b0e62062c07481b7022a04040689287022e0aa42e291b503523e8c6f087388353045c08081f5239a480a074c07b01b20aa4048818b006a03a4372828b1f2a06a42cd9271191a045c08a822d1f560b8c7e9915f0c62465a171c115022e0aa40fa818b105908b62cd82a903ea062c09f819b042a3e8c81085c50c02117c88a41a981b20aa4048818b01d21b94145807b03ea00d43989175191a163c2d0916b03520b8c15486e5051640841dd92db1c5601040018e731e261bfc79783dd08ba08b20d4c2a903ea04fc7d192690bb103a6041807b01b20aa404881f5031600d439681a9231e03a414f92870fa23f4c0f485cd0dde045c809881d0c6a1be496f46ef855200d40fa829f250e463c0c59271235e15a484486ef0c6a1be675186f88fa300d40fa80e9053e4a1c154818b0fa2045c08a882da5764b842e247d1806a07d4074829f250e062c154918f010649c48d785692112167431b863520421bbc8bd81810a863f5407a84090df11bbe5f18c5718b2191c377429f83ea062c154918f027e066c7d185b322b60a7c08b811524c6207214fc2a9231e07d40c59271235e085c84441a980f61cb406c82a9012207d40c5926b053e1f44938876924e200d40fa928705521cb4935818b0352201404e85910b8a46d48e6926d09591f4601a809101b2) (ReplayFast.packedGroup 6 0x12548994e1d850e084c8f44def8202040c0be4cc9820233226f1c3a514a9377e08c80449bbb083c15382529b97084406949dba242276a3eac6591d6d0fae1f587d49b6b0a3490c4cc9820605da660c77d224132fe266866c899f133c16d4115854e1a9408a4ca18fc6279a648c277046932368f783c898af1b9c107905697472e8c0b681631bb92e8e5d1815b02ce37725d1ceb102c2378a5b8c4dd0a412bce70e816102c637ea565c057236d269e3fd878290d73e54926828a906b1274248866c905b494c379481d852e2e72402c3af07522e8a3e8c2390c5a1eb695b92848f431fa423f478388ca0fe23bac4a9093e1ada3b7c4a9092e19ca1e6c2ad07991d9e22e87a08c6f1df47af91792286020c31b47398296096237cc4d50cdd190e2568015025906a697d931e8183007c116400b8016056406081a9014e0ab437c8e611dae05640ad81631d76190c78046f98352002c01a918d25f51bc600792d08c87132c90a45cd9f0a4844221453b9b9605b472a40c18352002c0ac80c1040114562d0865b0df90f6611482271cd10f363738f95257908be08c8176845b18d410d422188ba3ee20d9c663047103c681c822101e106a601a81b3183606a41338b06836700d40d993048413410409e41b384ce002a0d5c29b22e106a60ac800a812313fc801407b830a1cf201ec29122e9002e0058035157648dc005807b006a2aec01e872103662c1201ec00b035201ea005c1ab0016024403d803d041200d43789326841300d43908c1923ee42f201ec07b0356002c04886ed007a1ccc2e980e925c900f6048807b001606ac116871123121bb40fa8705006a438c1048c15007a2f8c1d183bd1df6092c7484209845a1c4420d813121c60822116d1890dda07d48cf87050ede48bc7e6822d0dda00d460a803d18160e8c9668bee845b04c4074841b0413097c62041ab812201ec00582090dce0aac11780a70baa460c0fa81ab233208b413c89b722ea33020d5c035012201ec005820903564b92116c1f5027e47bc08b817683571b9c155822f014e17548c1919f0316463434981ab045a12b2117cf95052226ca116c9b71f56082e148828a841301ec0058f05012207d438282090dda00d460a803d07460caa104c09100f6002c782813108ea07d43739203045e082c4d3898907460822105c09100f6002c3768035014e460c11686f9041508b60539183231a1a4c0d58643052e252c4a791b8835707d40d5420b8556062c373828b100a18d48dc4209a6463bf20d5c1170a760602005c00b154e0a6401a807b012206ac15787c50efa3d7c90b8209160a1c8491b8aba84132aec98d8af322f2450c7b68f8d010615a431d8b0325aa1c9416b82d9040204ac0dd41ab801601ec01a8abb246e06a601a8abb231a2b2a03bc07f0265002e005809100ee0a4413b827900f600d41058933125e2e1c60c8e9b0f8a1df47af91730352450c5fc80830ad206ac0fd87250376045c99383cd04ad06ae01a829118322e1c74d87c7107e1c1401e8bef125e24cc13d8733182a0ec41048841045a05fc0d5817c845b141c29d85f10b664132105c00b012201dc148827704f201ec01a820b0e4a4c9c8bf825702061c940fd9267045a1f1474d8dee845b11643be8f5f22e645e43ff91430106323c4d885690376045c1e6420b80f601dc005809105221ccc3c1820984ee09e43ba400b80f6024403b82910e0a00d41058209170e306414c803d001600d41ec822d264d0f6601a8bef182a0ec4195c3bd1df908b642092d2841701dc13b807b08ea1c742d9809105221c1401a81fb035608245c38c19182a0a6401e82af17de1f1c1d8883f0be22074283884102f9082603b809105221e0c048807705221ce2099c45b06e21eb41b740e5822e05e2056c539248d01de056807b012200d40728077045a2e1a03bc133253204cc14c82090e420abc3e2877d00ed082609986ef08ba0cac3c0876304be082428a8c38841309a43c08763231a1454647413382664a545d58bcb0efa1e143e288690412082c3929311178d082e8c692b084132f2c7c68bc882670a6415787c50fa21df48b98c9081cb01ec0568091006a0f64072882d006a03945f18b87053224c449686e7055a3e5460c86e10b9a0abc3e187c50f461df47af81a91ef23db48a18083010a022c31d84b90ad206f40dd8183050a06340c781170f6e082c10481330e4a305c3228c0301ba4b5479487671fee011c39a4133983224c449689330e663054857856b23e604cc8e045cd806a30645c38299055e1f0c3e287a30efa3d7c0d49143010615a40de818323ad039601a8b87053224cc37382ad1f2a17348ba85a5055e1f0c3e287a30efa039406c8c03079a114c08b87ed9b6a03ba2e6c299006a24cc37382ad1f2a306400582af0f861f143d1877d1ebe06a48a180830ad206ec08b83cd01b1002e01a8705183200f45f78241126224b415787c50efa37f474a8e6b0352018c03080cb2116021400543d98b9a488c03d8841015a024401a82af0f8a1df498d878308ea1b9c22f8f851ca60ab47ca817f2462097c6208e9906720f6489f47d18dc21f147af877d0f8645e47bc8f6d2616450a3c1d2230c870abc3e2825f260631622e6c07b015a02442e692990b9a244c5e58131176a190c34d8dee8c871b9c1568f9523e6096412b8145050a)))) (q (q (ReplayFast.packedGroup 6 0x13fc09d41c7809a1a7427f8dad1a8a41243cb825b05fa36240e382ff1fce0fb43f942fd86220bf234ec04d057a1bac37486e70202488c25684af09aa1a743f0813b1a8a3704362915c8fc31ba437387e08d3b1ba4373869d0fc304ec6d6469d8dd21b9c1888d890277101c35d40438a8a05d4143828304a6056437486e70086488c09d926724c6486435d921f07e22e440e5c30b062235f209dc1510dd21b9c3f081cb19c633646758cdd048e1acc25a86bd0275072e3f0869d03951f8637486e71a7a351469c8d37243e1aec35983f10d7a0bc483790348d3b091c34e88132092363a34ec6e90dce1e543cb903f04b6418403683f100621aec6c441cb8dd21b9c6af8d5b1ace356435984b500621af442d404382a215140ba82870506094c0ac86e709b6010c6af8cd91ab6359c18581cb0ea2096c7fe882b05e2410c1f88d650d9a1ad20e5c30b00da00b468d404382a215140ba8159008613e46d68ceb1a8a365c18590490f2e096c0e3c06d005a34ba021c4db02a215140ba82870506094c0ac86e70a0a071c1238cd51a7a34e46a0830b0706342c34e86b50396208c41587cb04b60dcc1bb85c11a761f8469b8043000233cc03c81ad06c2028a3f0c30b20a91a7669c830b0922136c37486e507e21a7417887dd0fc23edc41590431a8619b41f683d71a6e12d484f41c789b605d40ac87570f2e1f840e383f11a2e34e417a8d229a2f05641788b91061634f417a8d269723056466a82f519a5071e0ac84db0eae1f2c4118795077212440ba86eb0dca1b9c35a86bd248e071c0e181f503f216a45c88d1719c6339c6728f658962179c28f4b9189b605645c88ce320e233925c8c49109b621845c8826c838f1b9c35a815909b61d5c3e588230f2e096c3ca903f02ea071c0e54d1782b20c2c1369219043a3af25c8c21d005204b20e5ccd51a7a0c2c8218d470d92350a0e3c6e70d6a10743738b91038e339c6d4830b20c23d5461941c78dce1ad40e681c703963d9468b8c3297231b9c35a8b911a2f1b446d7830b19d91516143828304a6056421d843f02fe212c2a284db0a6214b427884f50812345c9268dc49a2f0a0c14382531ada0a2414181eb0dce345c6998d6304960fdc9298c530b7e313268bcd171a69494e5ce8b970cfe2e8268bc2490dce0fdc6298c4d05ea16f469549559b3225266c5830519d9151608082870506094c0bf84cb10961bac374843b087e488c25682bd0812255436c86db0a8a345c93192671b3225241828d371b0e0fdc410494999aa09241fb894892ab05fc21d843f057a1024143828304a6494c68b926312aa499e6758d97060a36224aac6e712a9498e66c8d5b060a3562929c2870506094c2a1924d1ad210ec21f82bd08121b9c6e28955849225744a4867f12a9493637286e70e51345e21d843f057a1024143828304a61b9c4a1896512da1a346b382471a89212e37486e709e61b4c35947f39a5e121c6e04691a43e1a446998d5b1a36359412583f704562f82348c6c304921a446a18d171a7212cc115862910963b0a348c6c320921e543f9869107ee36542438d228d23092437282f518a22f8434886411a59492e3618dc4a48f1b446cc522f89f635d2916c6d11b5d488e37586e902020aec26b84aca43f13842718d5aa433363c6c0830519c5485e25a84b31b0d48561d38573226548469088a7b0af6294a908c5770aea295a81ac4b5060640d2901c4e30a4547de365902c8a4f116c29383ee8273138c09c51af8536112c8d7512d888e4642646c57522651306373912c82230a8c6464039807213040885055806205b427090551ef93dee1468f7b227e177275aceb502c2056c6f351e99176097c45c51e7835a48aa80bc4ef202d477e8dd8f449eab0a6c2368f550269475e13b827923a30bec1294ded82b637b2759ceb3148a0e945294eb3875e0ea46344df19d6637940ad8df09d67059c0b08eb29c9711a47254a3d875a0ecc51e51cd800608a479751c1851a044c90d51bf88b211dc7d68f6ca36b20343be8f5f22f2450c0419324a35f4644734880d1ebe1b0437951a38aea49528cbc65f1ce946362f7883f102146162cc916a8ba31c843b391830b1a17428bac5990e461bea8b5c7270ecd459e2c690b88ccb167c3328702a2b7119423d4ee99dd20c441858ee490af0aa442b51478c1a451a8aac16b22cd145614885148433064c8f340d184320342764c5311d9144ce22591549e7711a479d847aa2330a6c14c8297174143de13b825684a3040c12850bd9dce37e41828eeca1770fb411c508ba4e606f200bc017001a027a835c50309593ba677483051ddd0a7e109829e9bf711a47464df59bf637d41818df69ceb0a3c38148739cea21ca725ce4b08f93cee79d880aa0af11a48314ed19bf23b4477d88211df14136234829b1d193f4e0808fd2a0830a340dc928d037940e614d8e26829f015c0a75003850a083c91647d584261f52781d0031bc63c0c7cd5003948e292c8868a2a9fef11347a74ff5810603ba7e9c10503713eae26885ae9f3729641d28a4a9f2f3df47ad91589b970f446e54e59a0d6038a0a7ce59029d3cfe40c82db09a608ea783cdf902c23b42781c3a5221a28b275bc4c7099608da6f1cde3148d3ac614d882c9cd70a3c88787029cd311a48c24e619c3a3fd272ac45f06d138761088e1c9c57) (ReplayFast.packedGroup 6 0x10ec15e8101086a1bac22084d7012233ac6b38cd905fe136c01590ad034e338c144827d0dce454c418825d037a20bc3d787f30f9620940b180090eae147c34088da99ab04040e68cdd09ae359c66c922309f6339c21d82bd086a1bac220809119d6069c67180fb05fe3f9c1eb922309b600ac858821d07da33a435f86290c9e21147b485550f3333948a58cda84bb488c27d8ce710320cfc01590ad0332135c0d38ce3051209f48a98831037a33943f990a0839b13b41888101039a359c1868cd90dd21bac15e84ad09f6339c21d8435088202446758ce100560a0c1438cd504ba093466d87f302c62b3430c8cec839b13b4186831105fe338409ec4d509a2124425a82b305060a1c75f90c3008e016c66a8cd919ca33a466884e30ed6339c2aa81cd027a33ac129813a827b03ec314824d091e1e6409e44ed834e13b467141a78202132c0d34c2d8c3236ba3b5c6eb0dce13ec61686050bb113b617f82f780561ba414186e50dce0a1c69e81c71abe094c0b0824715a604ec6d684ed05ee1dac35e86c10cfe36ac56484d5081e19b23b5c1610dca00ac5688acf0ed6106c10e8ac7219219346d5413b8dd21b9c09d41c79f6a449417d402b8056071c17f8fd520c11a463008d98838f1a4482e8d3b1a8600ac0b7817102b204042818d6709a213546b88d95038d41ae02582fc838f35dc69a86c50096071c2924d959ae61bac37385e50bce17646ba4d3b9a761a44015816f02023652830c69120bb00ac0b78d6ca04f00c482c4d9589ae3652756c4d11ae536566b68d678dd61ba415e906a9a8700ac0b78cda9a7317643008cec8d2300ac0b78cdb005605bc0b886911ae1216e37586e709fa178c2ec81e71a260de46cd86011b5d1a46015816f02b21bac37484e10616216c15d84d72446404c2808d392086350c36186911b81350e83885250bca350c1afc6eb0dca35cc1af8d6e9a8717ac6ba4d398056216c9118501061605bc4118ffd1af2205469a485b9a7200ac0b78d3b1aee12d4018804f02b21ba437284d505fa216c3a986bd1f6e19b41eb8d1a9a7700ac0b78d6a9a7300ac0b78d6b02b20c2c02781c71a7134ce37486e71a6534e627090429a6714043584d2389fe101c3584d1b896a0c4484f4d17896212cc6d98da122a63652685cf5b240530b6375828905061b9c27d838103d2178a3f0c5f90fc1069e37586e9057a069a414c03f035a409a410c6110fc11e563758441087610d46c48d7d057a0242348c4d70dd21b941f6866d0dae3712321c6c320ba406a18dd2230bca1f8418d8d5b1b22013425885e71b2613e46cb83f305fe3f9c1f68d23103e365218dd22309ae0aec3758441087610d4080809109f60c6c6de85e700910c6e91184fb063636c46b184b1009a0fcc17f8fe707da34ac40f8dba86370b0c2f385eb0772367418d8fe707da34a440f8db28a8b1b9437386bd0e5109b63739260838f20ac12d82fc825b42ec7f3404386920b22015c54502ea056437586e90202010c33c81c704da357c69e804d049213b480d87950f2e40fc12d86431b0200c403682ff24320c3c15e8d9b0d22087417b812d022e00ac256412da1d604b46d5849110420fc482342f7801a349c17b82f48d231b94373876b0d7a36bc30c872a8c8705640ba8d5f20361e5c12d8795207e092433c86e90dca135c911802b1d7a08743b586bd0d8236ac243c3ed0cd900ae0ba8d5f009a056437381fb035a07d4680802b0002019c17f80b91a263ab402c8fd707e20012136c5450086071c143828304a61b0c243826d0fc2190c6998d61049612c42f38c2d18ba0bfc1888d5908363f9a321c26d0fc21b0c26f81c702b2013480d87970f96096c4118f650ed6087432182fd1b05190e3f081591d7a06b4681800105fe0c4c1de8d9c84db1b0c26f81c702b217940fd826d0a4a147c1898311061612c41dc86431afe18646c546438d223af21dccd5d1ab2356c8a98d6084db1b0c411882910561f2c1dc825b203634cc025824b04da0bf410e8ebd1ab1121e0218545038e0a1c141825302b2121c0fd86431723358c3018d688c872e4436184df009a406c43687cb05fe0c4418588230a3e12bc3218691843a1daa321c6eb0dd204043488ebd0c8613ec6c2448797221f8468584b11a7e121c6b04d0b8d86137c28f88230f9630b480d8d0b1ac530b63618c2d19e701341f94c2d9a66092c62e841d18592e4636184df0bca1f845c88d611a66358c2588d0b0a46208c7fe881519e5342e1858cf39026356a5c8c5e50fc21b0c26f804d00e21f2c41184871a8234fc838830b102634e23f0c6eb0dca1f82243c04d00e21f2c411879704b61b0c26f876b043a121c1f9806d000241c42578029025a06bc0d68d02890f1b0c3b5821d009a01c43cb825b05fa0bfc1858691102636147f383ed1a56121c6dd48138dd61b9c8b046918cf210ec21f84091afa3f9c1eb83ed0d21071e0ba8ce319b2335427186c3038e204c3f98ce709f6337c1fb8b909027056482f87cb1046014436184e310da147c17f84b50966337467483ed1fcd1fce37586e50bca179c67287e1835e4b0a0e3c15920be1f2c41184e30dd61ba437381012446337425a90350a3e337c2f282bd095a134467285e70bb2339a021c54502ea0a1c141825302b21ba43738043038e04ec67541c78dd21b9c0e38d670277)) (q (ReplayFast.packedGroup 6 0x135417881b31a4d0fd60158343068a34a48a78cf085e31b643738ad515da2bc42058ae7203e19fc69741b38dd61b9427081b319e23e2c2f285ed0b4e34a20d9c02b214e347a095c04f06be34940d986e90dca04ac33686d71a6104ae0278d2505ca002401586eb0dd209f43728287020234b411c860902560054256832f06ee13c469541b3805609f421a86e5050e10fc26884d5256e34a469683ef06862b94577864d1569014e2e185bd11a242ac57a404f80a6013c275800905e206cc67684b309c2410c412882310563edc7fe83f483670bc40d9922687eb362c12d86df07e90bc60278053096613ac0d980090dbe122c35e86d11b120bc46759035104a208c4158fb71ffa096c1fa448b89661b9437387290bca186492484e10a4220ac12d88231ffa20947db86df1ad60fd466d42f182da33aa029c4eb036636b491684eb036636b46c0804f0dd20a0c37382870916124426886b10d66369c1f88d3d04a6338c029800900621fcc924806d0ea23ff417884e710b636a23f9c7f31b522056302864e8fe700c402984bf0012139c17887dd1f6e0b2419f83491a0217f60d680a4891713ac0d98dad009e360431d802b0dd61ba413e8435050e10fc080823907de349c095822b07ba005455b84ad19c614040b08d5e809f13ac0d9804f1b5636b424585fd1abe058467145fd8dca135437488188a9718642a5448b809e06cc6d586e509aa13ac6d686cd0916369c0158d81088210d46b890a71a020dc41a48aed15de1b1c2fe8f6c89171b9c8a38dae809f1b9c02784b50962122a027c4eb00121b7c3f98825104620ac7db8ffd04b6013c6c3881519d20fd62708031213e41ac89882c9078611ac199844f07e9013e2758009108a211c6908cdd009e42021b9c7cb0dd61ba437388bf15c612b428084f91ab236142e38372908f135400486e90dca211c33683d70596346c01d8cd2908f1b5c3668dc48fe7138400486e90dca1fcc26a88450a42148c2f286bd249a19b41eb8d8b1a6200ec16587d90eb233b402782fc908b13ac418c16d02c6336426a86e90dca33ac40cc6cd0cda103c69947f380121fcc40ac16d19d11fce29085230bca1af49268dc28c132b8456b864d156513ae30481b309d630b46b846098c1213ac00485e5102a1fcc67648158012186466d85e50fe7013c82a46099b1613ac30c8d6a89d718242754799883a49323b5cd5f0cf20a0c143825502c20924566464f8dd61b9c0ef92588a231444672450f896a12c428744eb89d606cc6d78dbf1b1635ec3278db90dce3e74004802b0f32429c684834922b21dac3e74799805600a401b81290f2b06b4684464f904235ea275c64f0c1213ac2f38d7b104236e2275c1b30c9e182401584eb0a8a489c58444eb8d7a193c30484eb0012362c25a851d10461dae7fe88151a8d1c260b68ce48c9f06cc6d786098dce1b94397454b8dae49322a2c6790a8a492a289c2870471135e6d388211ae106ce19681b2891b058480d41b38a26123401584cb09ae002414482830dce06cc07981eb248a2b8c56e85bf153d144e01584cb09ae35d4246c617091a0efa288c82119b506ce3098d7a825b14bc256400985fe04b40d988190012144412e89488a23144418483051afd1446670830119b9002617f81b3103200240968cdf1afa0c3c6c684ed84ba366226bc4f10a9512361af802b088210d441091e706e106ce096800905fe06cc7f3835f12aa097637286e704b90d7e0158441086a0dac8a7836884bb1b6c3098728836704b417f802b04fa0a1c0d9854f04ba4cc485d812d00560bfc0d9854f04ba453c0048441086a0da4309895484bb00ac220843504ba42b41b5860906e106ce096802b086a10fc0d990b11f2106ce13e828703650976144844104fa10d42ce836f0c2e06f2096c25d00120bfc015827d050e486409690b084bb002417f802b039642c47f3835f0397072c66f830319b907368048ce106163632004c00909da073417f831304ba0ee40b6824c87730c6c7f3802b21620d7e13e828721750c6e35e86e90dce1b0c6918d8882af1dac02d8156849b0af4172802b0dd6110421d84350202093485684d72162488c40c8fe70332359c048821d09b613ec19f83d707720c6c6de83ed1b7618a432788450f96417c6a0431ba446136c08084d71ace0b94246851f1eca179418d835e891b206419f802b215a066441288230f5e1f2c24685550bce15fa246c02b091a36748a58d6e891b10ec15e8101086a1bac22084d70122454c024905f1a7d0ee61dc8d630aaa179c3848f64849b00ac6bf848d1b0e09346ac8fb500b60bec120884907e2101c6c28d8909ba14443149068849b04bc271804d0ed6361428888230f961d5c120813b1a6e09346c445119eca143e6c188211ad5123615e82e500561bac220843b050610d4143810109aa359c048879504aa35641248acf0dae362a12ec1cd05ca0bfc37384b104ba35fc245d2171b06451c6c5425d9fce0fb468b4009839a069c17f802b19c6337485690b110323f9c0048513096212cc287851119ca33a42ce8663161100260e68cdd244613ec673843b057a040421a86eb0882135c0488ceb05fe3f9c1eb8819067e00ac858821d215a06640d38ce319aa122c246800919c217ac1f68ce90d7e193c42388330afe1e62004ccd5039a337491184fb19ce) (q (ReplayFast.packedGroup 6 0x13c6ce82cb1b3e155409684bb09960d7c004802b0dce005485f819905e2429c67f83490086260c3e985bd1b9d0bc60348750859701a402782cb0bf63692165c6eb09e21b9c2ec40698dd61b9c03482cb09e217642ff85fb1af50b2e034812d05960d0c1a282f100560dcc8a785f51a110dce1b9812d05960d0c6b9437380d204b416583430256013c1af86eb0dce06bc275848b1b4d0bc6027835f00561b9c1368da71a060dcc7ce90a6859701a417882cb1ae21b9c1bc81e10bbd0de61bc8d1285970bc4027835f05ca0024165806905e20fd4327804f06be09b409585ed091735840b28ce487eb0bc4034837387ea1bac14482830dce17642ef84fd03d10bc6034804f06be00ac1788373229e06bc680837907ea33ba1b9c06906e6180c6b8806906e6180c1fa83791a1d0fd601581371aae0fd4095437385e201a4095804f06be1bac373862509d636bc1bc8373105233d40b28cce86e734340b28cd085e31794034812b009e0bc424586251b5e1b9c375806909d604b40048ecb06e61f3c7fe84e089d7077c27e85e289c31af400486e90dce35a480b83f11c92492a245c3790056180c6b88d0f026e355c1fac16519b50bc603485f505e10dce27084b522890bc6027835f035e35ea034c06906ee04ac1788d750c2a36fa178cce702da36a2034c377009e04b41af82f11b5235d4265826d1b6212ec004802b214e341401b80430fb21d640348ce685e304b41bb804f06be09b46d8834305ca002428385ed05970cbc634426d8dd61b942dd41b3868a33da096c04f06be1bac372812d1b02132c0d98d830b4e181c6c541b3825a36040278d7f0dd61b9c0d985e50bd244dc6c241b3809e35fc1658569025a3604265804f1afe0d7c01586eb05121ba413e810109e212b400a8129036633e40de83470bfe25ea0d9c02b025a360426583f4835f1bac37284d1035e16ba096c12b02da3372095c04f02560d7c37586e5025a360c26885af035e35aa096c04f025635fc1af800900561bac37486e50dce04042b4812d1b02138425885ed0a42208c13688bf15c22b5456e857b068e2a2c67c81ad0c3e0bc41b990131b1206cc6ac42f1801200ac21a86e5087e135409083ef0c12361a136c12d009e0b9419741b39ffa1f2c15a80fb1d86405c344868d1ed22c4c2b68af0825b04ac027800900560404265812d1afe1bac37488bf095a13c4165412d8996013c0958d7f00561bac374810105e206cc09685e91b0a13c413684ac83670404015804f0256132c6bf835f03660d1c67c83f5a14e35aa178cd7f1b1617ec165c3771b0904b616588d3025a2c22165c53f0a56235425641b38d7a1bac37486e50dce231425687291b1504ae027835f056a002401586eb0dd21b943738101025600ec0d984bb05e2132c165834315aa2bbc46288c115e20b2425687cf09b614bc27884f30a562bb457585e90ad636f433d8f6885970bc426581b3097604ac01d804f06be0024015810107ea122c1eb82cb0fb21d6440d8ce089171ba437286d90cd90fd637586e9086a1b9421f83ef1b42122c1ee84eb15f2231c2b984ad0a562bd2178c1b3025600ec027835f001200ac21a86e5087e0bc426a83ef07ea13843f08da107ba2be457285731efd1f8682c8f5b0fe50fd66cd8dab06860f7457242f1836612ec095803b009e0d7c15a800900561bac37486e50dce04041fa82f11b360d0c57788c511822bc41648aeb0ad612b43e785e909b61f2c6d48f69202613e46af8dad0d0e3b0a178c3f50366013c1af802b05e20d0c2f68aea85e313840d984bb025600ec027835f056a002401586eb0dd21b9437381010ea2429c1788cff0bce0d240218d9f15de23144608af10f9e3edc2b584ad104a3da427c90350cf6368a3a8c04f1add0fd60d984bb0ad204ac01d804f001200ac37486e50bca0fd4270852105e23dfc41290a707ae0f747db862520b2368436b866c87eb06cc027835f05ca00240158d9b06860cbc56a42f18976138429088251f6e41640218cfe836704ac027835f00121bac37486e50366367426885a70bca0fd46cd84e11efe0f5c1ee8da10cda1b5c6d241b38256013c1af80090056206442287e103661d441ee8ad7118e211c1788da6908f00ac37586e90dca04048a784d11a0212b429585a6836700ac1a28ae507ba06cc6d547e1809e0d7c40c8845025600ac2708847068a3e2c57285eb07ba35dc6dd87e11b65211e095804f1032211428382e5001200ac3a883dd065e2b5a422c6e90dca135433686bd0dae1b646d790291b7200ac8a78d08903304ac027835f001200ac21a843f07de135440c8847108a212456a841715d921260158009108e21141c98adb082e2c0a423c40b15aa0e4c56d484580561b9c422884710920e4c57e48498dce19fc1c98b06908f2bc433f8ae6908b135437586e5108a16bc0d78d790dce407c6b848458dce369c80f804890330f5c37586e50dce13847bf85e50b4e36e436b872a8fe713842f68f7c8ea300ac6d9914f1a0d1ca629587288dbf1bac37283f50b4d13ae57788c515ca12b4322852f15d9122e3728ad715c2191456f86db1b49010e01b804287eb181c6d242f1899600ac68190a71ae506ce01588c50dd61ba414182870202132c25684f709e609546b28dc104922b12095c12b009e34941fa835f001200ac21a843f07de) (ReplayFast.packedGroup 6 0x1d5c048834719f2429c41484911a2243742f18d84812309040278037071e0d7c004802b0dce2b54578813b06363624576868d08222b9a034c04902da00240248053006e17b48138fb7104a081c1a1838f06be00ac5758f7d09ba2e42029c04f034e0af40248037071e0d7c00486eb0dd20404048812b1b06369c01883451a06014c6d884fb095a13546d980691ac205940268d731052345405e806b0ea63edc2418d2880d304ac02780531b6200ac02d8ec71ae5014e0958d83009e069c6d384b5056600dc1c7800900561b9437381010b6617ac26e813d1ac2359c26a8db3024a01a430f8f7d15ba2c3458588251f92102c02941258256360c01b804f027a358402d802b1f6a140c86d8091068a340c01f81ad024a3f3420390c4827b04ac01b80911b060d14681804f034e369c0248031071e0d7c0048165202234544148d728257024401b838f06be00ac8a781af036600dc1c7835f0279024601b838f06be055c02781a7006e0e3c1af812b009200c40278037071e0d7c00484b51ff21f647db8759104a0934048826d038e17945b84091849a0244024424d82da0122034c04f034e01240808d711ae605942688d671aad013e01b838f06be013c034824d1b2101a60278d7d00d2363c01b838f00920cbc1af800900560d0c0b68ad480d301240278d7d006200dc1c7835f001200ac08084cb00d2364425d834305921f4c41982f103320bdc6c982cb0bca400436d8d9885ef17a485042f1809e35f401b80691b220d0c0248031001212ec16487cf0f96132c01586eb0dd2040485f8015095a13cc27b8d97091a356a165c6eb0dd213c4256897b0bf63662034c04f034e00dc1c7835f04da181c6cc40498092013c0344049809e012466f424d835e35b2024c037071e0d7c0248ce5035e336a0e3c2bd006e0e3c1af86eb0dd2040426881af245e12b20abcd83027b06bc6b5412b9b4e06bc6b84049809215a415e8037071e0d7c004802b0dd61ba40808ce319ce33742f684fb068612b426a8ce90d8a04ac82788251f6e120c669412b99c6138c26f8cd919d6016c763924915d62bb43688624809300dc01585e919c6337426e8cdb0092333c7c5837b19a2058c66c81dd21b5012601b838f06be20a41bd8cd0806f013c01b804919c601a60d38cde809300dc034804f0092363c02784ec809300dc03481a706420bda01bc069009e012401b8d7d1b0a204c3008d8a806f01240348037009e337c37586e719ce13ec69c4037809201a4027812b1b2600dc027816d1b261a446cc800900561e6456e4037806200dc258804f00121bac37385e51ada20546ad921f009a0fcc6cb84f921ca176a09cc165009a04e2095c04900d200dc258832102ae0c84283800900560a0c143816d0256071c1298d411ac62b0c125869c8257140c27f8d6319e636f2024c069006e12c428380090bce13740248d6b19b64924290882b04b641ac69a404980d204ac26e80370bce12c4004802b0dca012409e8fb7064205b45708add0c320934018804322b215ec3ca8a8a849b0ee4126413d89ba179c2588009104a05b42904049806e12c40048049104a148428e86c50d8620c4674404999ba00dc258800900563edc0218ccf0092429a096c2071aad04ae01b804f1afa35b466f803109ba179c258800902da3df44128fb70086456467d833f0bf90126190813c806f013c01b8d91104235b201bc1a709ae0af437586e90dce040401b84fb095a176426886011b7100de004802b05060a1c01b88210a1e360c6d882b302560c840968db30596012420391d102750b2e3738ae3117a13743bc862910463da46dc85b50c322b72096c8210a9636e2095c8210e1100de080803702563ab46b3412b9aae05942884037806e35aa048d06b1a7d00de01b84b5057a00243758441087610d40808d751ae6137426885231efa02442f285451af100de004802b104a3edc6b9914f19ee00dc8ac833f04da18346bd406986be01a41b98d9c80d301a46bf804f1b1a069c6cd84b5001204ac6d086c50596367c09688508597013c6c681a71b3604ac6d086c500d235fc25a80090dd61b9c27d82cb05e217942ed8d6f035a077c67f8d5d1a16010a178c04f1b1a069c6cd82cb025636843628d7f001214944128fb709063492096c8251f6e010c178412b809e36340d38d9b057a35fc37584410dd210ec21a810109aa359c04884ad09b613ec6cf85e71b46357425a81630c863382034cd7f009e36340d38d9b096a0d7c004802b0dca04040958cff025a36741a480431f6e20940348da109aa0b2c6b38aef151a35742ba820719c101a66bf84b500863edc412834905661b144288d9f09f60de4165806886f31b941658aee825b1bac3728faa8257013c6c681a71b3600ac01f812909aa36843628491229e36746bf84b505660d7c00486e5059601a4570841d161d01a637486e71b4a01a46d184070da21ac2034c7790c52137c4118069151a22c42b68f6880d315bc2bd88c11ed1013e027812b00d204b41658d9a86e706bc6b742f186f233fa165c16d19c104b6027806906be132c36f84cb00d204b4027835f001200ac37586e9020236741658d9f09ce155417884ad09e613dc6d18d5d06e633fc9158379835a35ba1b9c0fb09760ad4373834900861f3c7fe8f69202e18a433e86851b421b6464b42f180d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25423f880d0efa45e40418f5f228615a415d8f6d0c764b543be8899238a23cc7af91430ad23db431d917901063de4044822b124d025600482ff076d010e20d897c800f0e3c004803908fe20343be8f791ebe3db41ed863f0c96035c8bc80330fc6450c40b874f10221f944058f5d008604c417f84590dc20ac4233879d06660cd419b8095077a179413a888910f244042bf882f0e6a001c174831684eb17947af91430ad23db431d877d22f2020c24b82b1002a033c06a9189047604a48ec82750afe21d448288e9105e418c3458f6884eb471409a88ae81ab229c88088fc819f07dc860409588b20e3c01c847f101a1df47bc8f5f1eda0f6c40586e108ce1e7419b8335066618fc32580d7026202544838877071e11fc4068f5f228615a43be917901063de4019800905fe0af41588025003a005401183bd110a1794880857f11c220bc7ba92910e6a3da445b82510c2e143476d4095871e00e423f88170e9e3a6a021c131071e06cc406847f04d9002600482ca807304c41364009856611647a380cf012a00e4159800905620afc15d880b101a204440b87a30fd61df47af81b30ec620fc7bc91791eda450c04180430c7612fc2b487cf0fb24b541b6837110f60ed421a898f113246f42b5808508ce23cc13a80d50c8218ac49391c1118e0b3405885c103a603140b285f0859b23cc370890f0f361ef43df8297128d035625f87911ed203542dc80af05de0e2a13ac98f10f60ac431e8f690b7209d2067c039019e203407dc77d1ebe45e41a49142819f0acc22c8f46812b0acc23f8039001220340d982cc811347041468eab118e083c1308946807300e420e800880730acc16582f905660b2c17880830072022415d800908b2119c23e880d1ebe450c3f182ce8113116415d897d068e0db201cc08f114e0acc165847f0566022404b809505760bc47898459101620347af8f6d22861f8c3ff863d068215b418d8f5f22863db425c877d1ef20acc17882cb00121164370835f057a0aec7858d7f094a127c24b82b10952119c3ce80cf0072000c0928ed901f60154277908e8073033c07c80390f0e1cd417683c686bf0af415d912286371bb439942f185e20acc16582f988b245e43be880d1e8d0bc615982cb05e20d7c004845901060c6c4538373112a0be4451861908ce11f44068379101222021bccf5f08b21ffc948888885f3116490a90d10ae610a417c4373857e0ed4099834511310c6e04182cb06be023c18d435f856611641a3c5692286219c3f48f4686370bc400486ed06360ed439943458c8a119c8df431b85660b2c18d80090dda1064230431b857e0aec1b8897d06361e84433431b85760b047b687e30c760fbc4b742f185760acc1658009065a11fc7038f15101a1df47af91791eda450c362801d0576008c45382f101720ed472e8eeb137e424c2f38f1885e3229c00a82bb004602844be808f1c810b2e004826d02620c6a159c00905660bc420e8345071e06bc4d8874705950d1612682f105960c6e20c898c85970bc420986ed092e12a41eb866d059626c217bc77f0fee0f82165c853101a0aec3228d8705950bc622c82f1049a0bda178c45905e20bde40682c885e30e3c15d877d1ebe45e48a180830ad20db416687e3083a25f2159c009038e0e3c15981af08b20b244068f5f22860aec3be917901060b3e2b4836d059b10644b741af931a25dc22d81ae8567071c00481b3101a214c20e83d708b21bb424b84a90cda0acc16489b085670e3c15981af086a104c165c64502620e3c22c82bd003a005415d82c91266267419785070d8e19e433f8683047626f44a78e97054e1e3a164c46708f50ace012801d002a008c95c918b082625c2136c8a1006a24ca126c77d1ebe16048bc420787260e7c4bd41c7868a0d0c41e41b38efa3d7c7bc83dd1ed900260048961036622448b9877d101a462c4b341b3801225840d984590dc225944b3847b101a1df47af8f7922f23db48a183410eb60f6c2078962801300240d9c46712cd002622c81c7071e00244b3847b237e06cc406845b0efa258c1ee8f788367116415d82c108f646fc406863b0efa3de41ee83ef12c500260e381b3071e116415d828704fa00246a6896708f646fc40682291d56247a0e3c4590576259c8da847a8367259c1c791bf0c7611fc406877d05763d7c8a1856922f2020c96a89630262247c40b874f11223a6c880890b11d60d8c3de88bf04c2250a0d7c2bf057644541b581a78ad2020c41e415787ba0b3209ec4f90bf2427209cc55b0abe07ba096c491093616aa095c04b005e44aa092c103095a406400a90b4817f0f74241822b1f8102467748df480d719a47e840698aea014e22586f4808712ec021404f82d23bca024c03513c100de4068f488057012420e8009009200dc01590b1088209f421d84350dca013c1678e60809f00248a4804984fa00247f383ed0056144c85840378012104c2078fe68013013c004805b0a061d747ea400980d235ac01b80530012012402781a700d235c42f690271f6e2094096406980a6013c0d38049006e00240348d811abe00c425d8343009a0b243ec8759012205840354091809e069c0248037071e0d7c05e80bf1a2620a4680406980a6012401b838f06be002401586eb0dce17b425880691ab2138c0b2804d040e04e441181c30f96) (ReplayFast.packedGroup 6 0xac0db40259306023c4574015807216cc00a8025089a40e2012c04307420e4c44a4015814210d40a98043130600542fd860302a60af415d8025065e25b2012c2bd05760e947798ee706063bb200ac0a102a6010c4c18393086a3bf423380a102a6010c4c1844908fa20343be8435004a007400a82bb004617e479584df059607dc0fd81ad11ba094475a443588ce02840a98043086a260c22684d7101a1df48b988ae89bf260c890890489af0e3c23e4435889a0e3c2d99038856711a438340098012265a021c0a10566010c3008434856702840a982b30b66135a23cce0708f2383226bc44d000e135a159c0a1071e010c15940a1857e0aec050838f0072137c289845f06d6020c23384a48a2700e40508007073e270a26fc039040e0282252c44d08f60fce406877d01dd06ce0d986c50d823ce20d9cf410d863cda050c0a124c200e423f880d0efa0ba4252845b08be06cc00383f2894b11fc406877d094a440c8908894894b23bc8b9888088f30c0c70b43e182c20bd21a4c3dd1ce502862529261092e005415d802307c2028423c85a700720eec1be80070e663c4c7238f2b069225fa23cc29124c2129424f85dd07c2008c00a80a108f216cc26f923d1f25137e01c85690a210f8626f84a5093e177493080390dce11341be800707c2119c745829712b21ef4134893a89bf137c9304479a4c200e422680071386119c23c880d0efa137c451917312f514468c6847e8a1f00ac0dc450d9e263c7c1818f2689db43c487744eb851e42620e5c1cb243113861dd84df88be0ba226ec007139d135e81c89ce897711347a444a98aee444a245d0fb26350f8e75983a714790df620e8153077a0ba4222916d01520f8c232844106fa081c22f82b286fb11e4406877d06be22440038f4f22e625ac475837d12c10d7e15e82bb06be383c181848386163802236c2971d1d110636d86d323050f8e8b680a902a610544cf889b073e119c20a82e9088a11e440680071e9e1df48b989a311ea25c41bec7210079054e0a9918906f90d7e15e82bb1e1603ec78d433785560cda0a9c35f02a6001c22682bf057625fc208880d0efa03bc04183e306e21674455910312010f8e00383e304d224ec0a9897f0822098c4ac880d0efa116c220899507e724048c988aa82a7001c1f1815306be098c1f94221998220320a9c44d07c6456c406877d01de45cc8908263010611b411088810b363dd4067888d093e00740a98ddc84431c8c110826911c90886148826d0b3608843b7446d800e22aa220c6e7093e0a3410787bd046a044c93f4435807a4b62214c471057a0b048ab4411889a0b221fac39308f90fce15e82c113462564238915687c70d7c1f0c007138d07c615681f0878f248c89088e4877316cc1c4437d803a008c8fa435f803a008c23a82ad24420c7a159c00705650d1e01590b485d31b9c945426d8522166c37e4095852239fa01cc03906bd010e22f8042807309b401c80950cba263420a899d078618ec174834706834c6c3fc83e2812b025401c83410e4e0ba41a380ed0ef61fec7ae87850772099c12f88cf129e150420a86dd133a19e434d83c3137a1b8c236870f085a0df41fc43b985320a6c489918913790dee041837986e218441b543738cf23eca1a0c34106bf26c4134826c868326ac1af89bd05d20d1c07683410ef50d7e00389b70e42002c450434788a602521a0cf5d25d50cde2e981ee8637166c8d042f988be3732178c20f1d9d0bbe15d82c10cd211741f742e984da036c4c6841b04d226c2167c73100150b2e78983491c8d0ace1d088aa84eb0a6c73441b3800e26520d7c605014d04364068f5f207902261d4847c80870afc15d90e88073001c4db4009a6322502003c00905fe127c24b82bd04ea001c1878301061a383470586db0a8e18546fb400784ea02240038043000e002422c82bd057600e404191790f0a21a407d8e0f021a0c1470986db059e26c2086c00905fe001c24f8497057a0aec78f86db0a8e185485e40fb86223b4a01cc039000e002415e81af01f61e1443491430692390c1828dc881f7001c16581ae8087056415d847f101a1df47af81b301f63de48bc8f6d228600cc04184bf0ad20db40ab896f0fb21d1408680030086248c08988ef238a2252021c647008509d615d800704ea3c4c15e8f0b00120bfc24f84971c020c2c78886db0a8e1854773427580120af415d827505663c34166c3131bfd0ace15e82bb04ea3c3c00482ff093e125c36d85470c2a3b9213ac00905760c247038009060e0c2415d8e0300120c2417f849705761b6c81883771c090226003800905660bfc24f8497057a0aec0448e011c263824181827481130bfc24f8497057a0b34180830d1c1a022470542cd85fe127c24b82bd0576381c6ff83070112380a159c00700120bfc24f8497057a0aec16682b3101a11fc187830906263c3c0448f0c8567002415d877d1ebe0acc8bc9143010615a41b688c500ca2252166c009119e019445042b380120bfc24f8497057a0aec12680fb1e263c2c18582759c1e022636d854c800f001c044898d05760b04159827512ee116c1f74275811209d44d88459059a0b3e3ff826c859b0224433874d059745cc45042b3811209d43768497095219bc10e826c8563083c146900a84eb001c044809588362632044c38f000e)) (q (ReplayFast.packedGroup 6 0x2b8c2a28ada821f43e44ec405b80560a1c13e823500b6011c37286e7021e04ac5f98bf50a8a2fba087c6d70d71016e02380711faa1b94373805b06ce073202dc04700e23f54283802b04fa1b943738287249206040e690090396016c36b823704b62afc56085451575016e02d8047005609f437286e7050e49340b9860d046e04ac55f8ac1150e2aec087846906c2202455a437d83f21cba017c02f21290dde015816902c6352215fc02b050e09f411b825b1561097612e82bf165a15cc59a42bf8af615d45fd425d97fe2ce42bb8c1e827733ac0158cd705060a1c66c825502b644a2038c071008e04ec30a82be827701c402386eb0dd21b941bb813b04ba1b6c92680ad0056352c12d8cdb1ade059c1be40ad800e3324056437d95660c3c1848d6b215235b21bbc02b04fa0a1c11b86d50851096e0158d4b045235da09dc6d525fd04ae015812b1aa608ac68c412b8452401a05ec4c50179043e0158d4b19ee06746b940e798fa2fd40988c70817b181c2d440719ae2001c0158d51008e1bac37482830dce0a1c6718167005e02f40be8d5f009a04ac08780e71b5a0954124807111762b4c3c98feb1ca236ac09d84ad09f636a412d8d9b0c3216f43b5425b861e360436b817282771b94568802b1aa200bc25784d3099a3fec6c08da7061e15d46cd86191599039e6af802b1aa200bc0b386e905061b9c14384ff1a7a094c12386b30d7a1b240738daa8257011c05e8d5f005605f46a88ce302ce0a0c1438d3d04a6435205ec00700563544671802f02ce1bac37486e50dce040c69e80bd02561d4c7db8feb06ce39446cd8dab04b6359c809813a84b700ac6a884d3099a36048678da6817b338c37286e7021e02f46c0830f06f902f60818d671a7a012c0158d51005e059c141828709a636ac728878d04b6019c1bb8d9b017a344c8b481dd1cc9043e37286e706ce043a1bec3671b350dde37286e706cf186439741738dd21b942698486829300ac25b84b31aa504ee6d483771b1d043e0e68d9b19c60c246c7405b80560a2413e81b706ce06b2023cced00b6043c0238daf029204ec01591551aa905260158d55008e36bc02d810f19da05247ea91551b3105260238dc51b5e00ac6aa8ced1ad212343c98feb1d5e34c2023c05b008e212c6e24047800e016c023802b1aaa33b40b3802f0dd60a1c21f81490db2370c72887870f9612346b4810309ee3b240aa4149892e016c087802b04fa0a1c214823717ce092c6a3410f8d7a043c2088dc50d8210a46e1410f8d7a00ac374827d0dca1b9c1438daf0d8a492c6e186b309220f1a02dc49f00b6366417d8283050e449202dc007093e040c37586e9021e36bc27b84ad00b605cc6bd410f805635546768167005e0c2c25b8d4702561d4c7f5837d021d011e1418287008e094c21d828300ae03da02dc02b1aaa33b40b3827d050e131c2648eb71b8625241148ab2808f00ac6aa8ced02ce1bac374843b087e011c02d8d991a8e0f5c6e2840904960fdc5648c29029225241859019099236ba1ebc05b1b3233b40158d550dd21b9c28086b30da61af48aa8dae808f011c6e283d7027704ec6cc43d79ad200ac6aa8ced02ce13bc1eb879709510f5e6b484ef008e37140158d5519da059c0178fa707ae370c72887870f9612a68658d4687af1b9437386cd0aa241ec20883d71b16346c6d74047805635546768167005e35a402380710f263fac7288dc30f2e096c6a3812b09be12a46cc44dfa0f62522254c43b0506016407b449f85060a1c129442980561ba413e86e5050e10a224bc02b1aaa1ba4372821d0452370c36c92fe885308d497f44118dd21b9c8ff43c7846a40b21bec02b1aaa089c698435f87423d1a177c3b31d190ba600381bd037201e47ef42c1850a09ec11a42bf8dca1b9c36d872a857b2c0c54b8aed09522c2215dc007022a46e2103c2590e221b44398403988ca0072011c7c90fd2462a00ec44d1d15002601e86d71ca5001e01c80090a4a001c0a9841b13950056226829b1d15001e003844d00121494164880b1eba00544e784df20ae09a415286791f6624ea00ac00905de103c00a826912550056372800908ba3e14231844d0a4a0b244058f5d0d7a157c00e4009802a008c004803902a7113406ad191102e1d3c09a4009807211344d28007139e0074208880d102e1df43a78008803b00e400e80259f5e462a011c0150072113415e82c1082a11cc20486790592202c4068f5d0efa415c00ec8af007203bc88182bf0049005601c8015093e125c0a980a705d20df4399845f040e007420984290a8e0efc1af894304c625a200ec03906fa00548b68153014e1ccc00e802309c202dc15d846701a90aee15e82bb065e107a06ac039089a0df4164880d0efa00548f9877502a6029c39982e908be127c24b854923b203a406a8269078d00262268009051e197c11c820f24be25722afc67f20c5152e39391ce8a8b0a6c23484dd88963a2a012c4dd004a2414398803c857f020c15f82bb02a6137488380248a5f0ecc23f4525807200540a980a705d20df422e87328a471b6c396451d8b8e3cea289cfaf2321143e2348ff2811311a404444df939e1e2c4ac44d782da05a46f344359f961ffa181c3051e3d0b360ce8ef485973c7c79683831cbd094615085c701621fba0d6c2890a1d028618382cc8087) (q (ReplayFast.packedGroup 6 0x400a325c46b256910a614886ee85130a2421444118e4a1042313c471109a16e42c044b588e2160438d44218e46473a18dc2990842108c1c491e50fe1082e372820a84cb0aac14541c981b6477a0aec29106350416372815d05223e5414a875d02ba0a44082810105520a943b78265074212d40df85690b4a189c32581c922e22432325d1711301189e8b88978839311a40e444b585521d74152826502ba0a44979845f0b4a19ec25a8def040109963b7875d02ba0a4408281010b3606fc7e981fb0c961c9c041872b0c4e242445a82651229189e95788710ec6189a3b7c94b006a097c497475d82ba0a44348415d8026008404f815c8c4f0e8479144b58e021c0c36a873082bb1e4c1d090ff02ba1134081801b020200848268903014e45b405b81e11992189a0aec6e5096a3e54147815d0e42040c083917f0edd05763bf815d053619be14b895a82bb1e840ae44b582ba0a5415687a082bb057425084ab0932129c92d8035125e3d644dc87210cdd05760ae85990e4e12d496b875d0e461d843c6c46905361e3225ac7270e461b940828107096a00d4147828b052a1e863b0879788d21e36226877b87423a3225ac75d0ec20a6c15787c50efa440c25a88f08ec343fc481475d925e19be13489ac82bb05743ae878d0f2637bc3b093170ef60ea41d7854312bd05763c6879302ba1a2c0838797233207e4154877b0cde26043ccc44d209919be224904d1206040c0828ff7015207cc2d990390cdd1e5e3cb88ed121a11347a94797875645c23c6c79302ba1b9410181fd055248847ca828f0f1a238c13388b28f1b1d743c688c304ce24823c6c1fd0552080c081810508920ea43c687970c0a07cc0548f4e8f2f040c0808dc91bd2000a3c6c78d053623623c9c035125e040c083825f22fe252a3b0c75d0ec21df43c989730f2b11340774793a3d61d823c8c26704c224720aeccc90dca04043ae8e1f1c4a057446588c307521e44147822711711e467ca8691052a1e3646588c311b211246fd468b851e1a2a3b7c76f12a6097c49b43ab85360a6448c437587560dd48b945f78bee18440f6477b87520ecc4bc4775889649523b6c46509b91936376821d08361932361c64d125e1b0c3bf891d052e0abc3e487e9081a462c49446c3926e1dfc3b6464d8ef619343ba892f127224dc22686df10ce46bc3f4893f22b6098c49486c312391dd63bd82690ee91dee08187790ef6264c49c931b0efa20348c589a104be420c4ab477b8ef61dfc48e8297055e1f243f4918b082a24a23bfc103020e45fa3bdc13102064c0c12f880d128a420c8c589848ef326cc497813113111dd64e28937026226423b7c2690edb098c48e476b82021d9622c818910591d76046808f11d91d6614c91a28ea748f48f94751820e0404836474d8d9a08ea3a3c3c306811d16146868a8e6b062422c8eb08e57256c13189c88e53040c0838101192246da384cfad22b51bae34488e68dbf112c37946c3854a040c08387d68d73117c8ba46b3889611ea34ec44b10591a4637382ad1f2912d698d919311c5091e12384b48d17041c08082348bd31c342f4847c8d13255c2ba89508c4f189c459415d820604047148dc702ba3892326c64d138a24e432489928c9b19344928645126d19f636782548c9b191c32689908cf716941488fd28ceb27347ac89c08cdf190c49f465d852e0a64484464f8c9e1974738830f1cd9197618283091cdd193e6ea8dd30602375a325c0130042027c01e92f28c87097c4ad431b83ee0c6a320c7311f7118ae2c3862b0e3a10bc21c8fb904f6159a315c27705023ee421985668c130f5c3b6456d8d5215b21cac3951d4917f62e983c88bdb0e641cf8a448ae748444f889f90ae627f22f5c1ef06c207a22f3c39f2265176e062876508f9176601a8a428ba307bc963848c8b8b0a6494b439d88d60e742ddc2e7071516e60c991668b6b0ebc23f45af898e3ef22d3c7650189160635486a300b515be04692a1220515b623887168683114c06d83408a4b13cc31a805a848f092c1238ed4896b3a4c1248e7a85fb002c44e41658dfe10bc38d8f9506ed013625a804d02ca0bf47279202893b126c107849d09220afa038c4f91f72156c038451f80b23f5a271c55b09f6016a270c36d1d7a000a26fc44708f50a1e14386e504fa00ac11a8674899318b436486b689831adc62b86b0800f001c2e84111800e044225bc0071b6912b60038e6a8953001c6ec449f800e21aa24bc0072371123600385c4890f001c260443f800e48fa21dc00720b510a6003925c8823001c4324401800e10021ebc00723dd0f1e003908c86ef001c8574361800e44ba189c00721110afe00391b28507001c8af425b800e470a0e6c0072355072e003911082f3001c88e4173800e443a0a4c0071bc104ee003901c8257001c74c4071800e3a0a02dc0070959009e0038026805f012c0658e59005d011e023805b0da21ae202dc05b00e2011c095813b1aae011c02d8071025604ec143828304aa35e4015850702f20ddc3618249159e1b5c15f413b8dca1b9c1b3813b1aba0c4c66c413b8d721b5c0a486bd06ee1b9437384e30e5e179428f88230f9604ec8248d4482771b9c372872f0bca138c0a4802b050e09f411b83770a0e190c0be813b19d208a466b412b80e2016c1bb850700561b94373817d15c2) (ReplayFast.packedGroup 6 0xd0449846cf856a26d436789af08ba37344988d1d04be2532367c2b5136a09a4131893100d625321e4c2a70d4a0f22321c3cf24c918ae005889e881b0a4435483d702021684090921a871b172c31542b5913e116437082b9056e0ad48f98385135e1a6434d899b0c8625321c2c03504d224c215ac035126216cc15a8269135d0ad61c68035126204c44c584590dc20ae415a82b70e4a26a41d1840d133611ac1c2438d806a24c415684750e361c742d9838d04d2266c34c89ae871b116437082b9056a0adc23587ab0e964a7c1c646c38e66002a038c71100e115b62e7856c8d7f17f439946918d321c948c1468b855a3a8a1c3c467070d1a2622587090ffd19f62e980e88ceb1cbc0054385870a1eaa337c339004d197632881488c931afc1fc464388d60a5c32143418c920d02326c20f22790e163a583848c874794216462783f6045c29c8180863702c414c83a108ce0c6c7464609a5523f622f4c28301ed17661c98a568b9b00d453a44e39c2e05847704455831609e410a81b90f4200fc00d430b86163c541828f2086170c441858f0e88471bd422a845119050946271842304a116fe7d791728b2b062c0fb814923964bd22c0c2a315b115ee2c68026896712cc3c9456f83ea066a276c1e700f21652271c2a10742171c71344b585323a32044c449011112b60c287368957115c7a744a78bb22fba250c7c90fd21f0c7ae829b08d2112c2f48774893b0ecc87e449989e61b3c2a3401380261f5a24bc0130969123600986268823004c30444018026138a1ebc0130b0101c60098070878f004c24e42e980260ba215dc0130575001e00980068223004c0884377802612b2189c0130b990afe00984968507004c246425b8026104211bc0130801073600983d68397004c1e3417980260dda0b9c0130625057e00982be8293004c141412b8026096a083c0130399041600981ca8207004c0bc4101802605ca05ec0130291016e009812a804f004c02d401b804e004e081810722fe040408280130206057c253801b046e0a3c255828d017a12646f8826104d6254c29f86ea893308dc255801302060414080815f02b2128424c91ad0a9908de00d82770026040c082810102be12ac083826b04ce1e4433e8936803704040838235020a006c0828267046e12ac39386c2846f12ac0098103020a04040af81590942126408385490d9e1b541338261046e096448e437f88be0dfa255c4ab020b004c664810485fb1a648f94105820a235c081810705fa13b414b917f11750bf646582fd11650416082887c89db004c08082af0c6e1f1225dc615264112ae08081031d690eae14c844d08ce3a2a112c2af0f921fa425d4021a1de13b479383111c25006e133826b126d004e1128013115a04d423787c90fd23a1c44e4013844a0084009801b03ee11641d5813505361f247a887e9101223da1d5c76113710896009801b05561a2c0fb810709421b9c24c84ab08760a4c3948021044a112c1d588e710fe0a5c2acc4670ef50eae3458013003607e40fb810709421b9c24c84ab055610ec7828725044a0bf487f826b11490bf687f887c844b227401a82928043004c00d81f90d16235c0108f050e4a09ac4e240218d16273434589b30026006c345829b03ee23fc15787c50efa440c454401b8d16008433a80210d16004c00d88a9044a07d446b81070dce0aac40182670d85089687f88fe8043006c009868b020e040401082032332089434882930eca09bc14b888b11ce1a242b742258202089436187650e6a19ba112c7a90c85008600981f50efe1d143b7401b8d160bf444e80350e66106c3bc40138d16006c009872f05fa0eac01088a9122e27344e085bf0766113471340218a8a0eac15787c90fd2202445640138036004c3458691051a1b0c01082fd13661934399402180261a44345828d0d86006c3bf80210e66113432e82af0f921fa4326835f1151008625384a10bba029a00dc225003600848fa42258d16089448c88ad139a3a6c3e487e9101226e2112c68b075615ec11287971365089609a87c51ebe1df43e18f5d0d16004c1d5857b0dc617940cc917122f23de47b69143010a18ec25c87510d8608943db85590afe20bc957879a8af72d1444140138d16004c01081ff0fe2205414c809f089a206492a85690af61a2c40a87f1089a1dac40cc8a91ea623fa40ac7f10d16220c3b589168fe31a2c48888f7113a00d47b189b905261a423b5c44b08ce0e84746829921fe237a2bdc44b10fe220c14c846724aa1dac746857b112e3fa43f888929027191c416480988960d7a3fcc3b319191dae15787c51ebe40f43b588868d1704143458103020e221c12f917f11151fce154820a8fe348cc44747ef822e49c23f0d17322062d6228cc45f0e050c6628c806506311f6608f84a88faf02d405991d5004d1f4e2a091fa8c17182c1b647cf89fa079c84e47bf8d2a085c12b47a183ee3e4a1aec4c7098a1bea1a8c2df1cfa0d741a883e50885013e0278002859b0b34718479382da36da0b1c05102c50a1e37482868abf11a42af41578076055a186c16d20d503ee18680fa8edf1e448f4462b8e4618aa292c1070a4917f615585fc80d70a3c035466588be19923aec4c723ed0a261408288835b09f40d6472b8b2247f215fc2a3057d058e0b1915c8ddf1b9c7e3467b84fe)))) (q (q (ReplayFast.packedGroup 6 0x18e45f041ad890e00541dd81ad22da47e43998815014d06b60d68c4c890f121c00a803518162ef4414881319662db495748138532116401a8c0b105a0abc40991710262495431d87c5195e321464c85690efa096c8bc82d701064b52414c487002a00d4605800b0e6604c498a476b85361daa3cbc2990f2d121e243801510521dd414c90ff163920a600a8775052a0a6c14c8297178a2e5c41482d5106520a68b686e7051a478c56592128bcf494412d4487802a121c3ba8299177e46f458e4487802a179c3998487105220cc14c883090672e141348bc09063112c23382ee905332d41348c0c8f3b2fdc1348c88890f112c14688290f3a1f143be8f5f22f21b7c37a80830c7615a42434829851a1b9c1569183014e13e426082851ef5179e2f3882305322e14098841b1765208e00a8775855e1a7641187c88bcf20a45df84a1178a179c14b82f1172d179e34e8775055e18ec2b485e70f8920a674d82990f8a1a743ba863b0ad2179a412c015014a206471d47bba19a110a39fc73f0f750fd62df83f490471fa4404463983160aa414684d924a20afc31c48218efa49d2340cb670d022d0a072c1fb01c9206e0b68df29033023c0468b52902b078477e47a9811e1ea23d9c29b052e314a374c6e90f65200e069801a8f730484013457f8afe20cc3dc47f1839a460a3ebc28d1ee50ad615a8e808e870ad43a147b9856a1ee23ddc2b50f75123e15a848e8f570ad47b4473f856a1cfa39dc2b50e7506b69888c36819f0aa42ce828d031607dc7c380cf09b206b404e8149254617423d4cf4d22f11e7674d813517891e6e0c581f705521b9c23a91890bfa174c93b828b1f4618d412786b68f2f0a5c5cb47938ec22c723c8c76117511dfe5df877988ce12d23b7d04d196d1dae14c8bc48ec3170418d4751a60620323a5c80d10111d16198838889831364260421ba27e03dc00f821a84a30e84128445582e6115239ac01107a91b561d691f08c7305e48f945e78efa45e4041828d090f4704100908a8853044c83a4015802a119c533435d85363d5c7f94015802a299a0cdc18b01d2066c2d980a90729070601e81c11ca504963f18fad09bd00562268015024a0d74390872314d629a47a488170e9e098c51882af053209ac1348a0b13be476450f435d889a29bc1ae8125002a11343938a6b08f6202c7ae878b20c609a45188679210e287a092c44d14da121c4fa81250dce10a453486391e920e7c50f880d102e44cc3be8f5f0e9e15a48bc8f6d010618ec8e089df1d36098436a8a0a8853049424389f514da0054226872514d610a452783f5072620342de877d1ebe282c8bc91431f1a020c2b480cf143d10a600a81250e4a29ac536844d0852121c4fa859d002a04943928a6b14da16f41cc8a410bce203426f841914b5179e3be8f5f22f21f8c041923314b5121e53681250bce00543928a6b246a293c22685c50853282c2e9847b08ea20343be8f5f22f23db48a187e304c6020c31d856914b628c410c92d505ae0442092ca6f0a8a29b200ac015024a29b401e8a4f0e6a29bc15680a70852460c22e8a5b0e8a29a48ce880d0efa4c6c50f9257090e13e4372909d229a3dec8be820f259d1d160928a6d002a1cd4537842908ba296c053918309f200f4527844d04da172c08083f5143e1c2e385880c8e6b11341ae8015024a29b401e82910b3609b439a8a0b03160aa40fb815d0f42082c26a803f204218c439bc14903dd1cd60928a6d002a00f4527839305421472092c015089a049453780a70b8a282c0c58f0514d23d241cf880d22661df42b49179010618e450f828d206e121a31cca69089a3d244068f5f02623e3452d841b14d5171614c84dc8b7b0a6428ec44d1d190496226904d024a293c226824d10a9145e1c985c720710496226812506bb29a4110c39f036316f481c4125824a46bc5354125802a167428e8a0b03ee06b4154818b089a3a745208399207211f42d9880d0e5618740f58f5f1f3218dc2a085290da614d47b68279051a06c485881250c7645dc31c401593ea0054537835d149e17141108a0b1e0a29a21aec01514de460c05389f50e6a29b422f83cd04f21cdc534874505320a5c5058a310baa1a6c0e6919914d60d744ef82030a2d1d164fa873514da0054537873714d211341cf8e8c8e6f0f341478a1f014e460c27c92210b32172c50587090532072452d47358e6a179e2f38a688e6b151453780a7089a174c50582991d15147622682a10a39179e2ba85e68e3b44847d783f48dd7200443387e908b23d2236ac7bd146112862508134844308848ce44ff85b24b5215cc72301290ade27f86d4856b1bac15a844d05720adc38e9076848f090442082468e53119c26f471d84e23a2a267c291007a0b6c26784d30df91c2622e805b0df51bae23382b48dab3f3402c916c8cef1a6c86384370c5638dc33b85cf0b9604145ad80268c57085c89c43858dca37348be828f0cbe10c421785930b0e05940bc827f0c721c5c2e78104856b0ad44dd8385135e1bac4ba862b08a611644c589b5230a3d644d4462b8c560ad44dd82b705721b8c36a46eb8c560adc15c82b513761b8c22b86d58f3a1b3e14d871e870b0e1444f462b856a11bc4dd42b5856a26d436789af0e4234748c1894d0d261a5c315810522fa097c49846cf8d9e262c15c889f006a) (ReplayFast.packedGroup 6 0x19417a476f8ede208c98d8c2304c62fa2411ce9b0fc640f45c5476f8ede329c1318c468edf1bcc74d876f176d207e2cd916a903730048f68b8e9033029c1c0868a8b7f1df47af85bf14c64c6c513481589a60f12401cf2f1dbe3cc4739881f1c251ffe32d80268fcf320c8f68bba8f671d2c381434d869a026c00d47a9873e0e4c529417382e6009c09090448f2f453484e818f03790996373818b04c916fe2df900f0de51e4e30c861315e5180e8f9860323051de68f9838122d91dd61008ed08ac3158435044ed850a13b40de476f8ffe19141318bde8ed7119c09246b9826e1e3a2cbc1bd0376048408f802702763a8c1e790ec892f0ab42c5859707ae125c357c5f523e518165418a810fc629922f4d10d235e28e22dfca25207a29822acceb50ab116462d18591004d0d361a6801a8b6f28641348a468b4f062c0fa81b68b2b27a44e989d9089a171c1cc90388ab327a42a289e6896f206c27144ab8cbe394a241c7ad0fa20f3c2044479841e1abc25b443f8b4e11fa216c6d704710f1670780fb09063c2a1cbcbd717761f8c5ec434f855217a2185c30b08f10d3609d8fa0860b384c7898f1f060a2f6a170cfd507023e8a163c2c708110ad623980b3056a0a0a163c67904e90ad61e882e084470ecc5fd42158b361e82105c2150415087e2548802818f062c0fb81b6815f391471e83dd1c4502ae2c68106806f088c01b8005002a02ac01a8c0b015e2ef421f859908be1c9c83e91cf0df609e4328825f0292312c2dc815e815f00d46058299016202bc5b18185011a031c65986e30b8e437c42c87a50f3e087a063c03518161c8c35c9183014e18b42e785cb004e41f421f40af85320a4421085b7196502ae1118037000a00546428397011e45cc3c087631e462ef40559221196502ae22b808f22e61e043f3834f0ad20e5c3b18f23177a0ccc1a68785006a302c4cc86e308de09a42168caf0e4e0c6c3b38b63193212ac16282c7078a031c13380af01560ad218dc7270522166c13685150ca2165211bc51502f1088e00a878d044600dc0028015046e1c8c91080a70b6643fc18d8b1c844700dc0028223002a0cdc14884210ed611342ac43379ca6057426a82910b321e8401f818b019e0aa4864820b231e18c40a4872b004d088e111878d002902267d78088844700dc002801504460cdc9108236866f005440c80a5000a0cdc39180a7104a0e843028e46866f322c3b5929716d5088e00280150522166c226822302ba07dc0c587a1007e408419b8792844700541d08223089a1de45d442238b7e11fa01bc037195a1dd401b8015000a00d4605876f001501ee3cf8299030a088c03d476f8e4210fe1348cae806f005401b843f074211343b7443f806e001400a83b3087e43fc3d9443f87660a443cb845f007a16943988e89232e1e64609844d0e3210fa3cbc3b3089a413422687938d3a322a38cc77d101a0d7a21fd31b193500de00a8719006e10fc87f8b64887f062c0028291089a0aac37280150efe0a2c1af880d0efa45cc64385a50f26394a01bc719000a005401b87970f2210fc297880d0efa440c1318b4304d209ac59891d915211e5e22683b31032441407747918e42029c8c1907d0f5100de38c844d03160014148801505561b943bf828b0f22169472987930efa00da3c9c631089a062c07780831f2606fc0fa84d5046242c4339841921e51e462268f49101a1df48b98c8904d2098c5fb91e3186d1dfe3908515014e1ea48c14719802a0e8438c844d0efd1c6600a871921fe1e4a38cc015000a1e5c38c8823102a1e42411c44d0b4a1d841af880d0efa03bc041826904d62e1455281132089205694f83748f2f00540028721007a1e4468e879722e1204e14d844d1ea11ece3cc8b6a8f531a4c15f479d8b8240ca3bacf5919651d2e2d0858f004d1c663b08bc0872b17041ca4713a33e174c15585410e4a476c38c869302e51a060a092d28c73150441346358d022daa243c24f0c6a4b22002c005090e005465890ff16d1121e0028cb1002a18e41d084868d3b16fc1af4639800a32c42268bc30532156400a4487889a413465e86e708ce3a3414b8c5123f21ef465c8269182108262b4917680a30b141a64005800a005401a8c0b04d204c498a8cae800b121c00a800500a208243ba829b046f43fc5b54209889607dc3ba829b06be20343be8f5f1f323de436f828d0456304a0d6c3a120990146002844b090e005402881ad1ea246f414d8cb6835b2d942508b6a80a3005422580510742208c826835f0f6632ec4068269254a304a028c44b002a0e84411904d06be1ecc40682372606304a002c487002a11d400291890ba617f40288775052e06b410483c90d56040c10c81cd087e14e413586388a7314e43894639a1fe2a4221fd0ff16cd082687f8b42835b112c40c80ef0efa1d2a028c4750bfa174c8c486e70552062c0fb879b03de49dc14680a900a206d434e82af052e10fc33e81ad04d2099c57f41ad981e09ac55c40518f3a0ea43d440058896121c00a800510460a5c1d0835f21fe20344088b6516863d7c41f91f90dbe1ccc5b386c52401001624381c3002a0e844118297035a18e43999183014e0adc8b681e703c23b5c7788e9500a213bc1048004887f313c90e8269087e2f8231cc3a1089647e4233835f226620342b482192606)) (q (ReplayFast.packedGroup 6 0x15e20b9c413076e104c02f8415018e113403082650cf209d40b98f9b14ca2a041a2826b15063e0c4f4417384ca101c20980611e7e017c20a80c7089a1a2c24b835525361a8c35486f120420e5c0b9849322a20dcc1d2c39907890dce7b78a3f148e0ca452442658826018402f8415018e113413290871e0611348268372872f0a348f0426580c2372c34591f30de240842e7826486e72a041318a3a86c728ac1d28a2c861b0e4c52c42b5851a08d4811827f1d45099624b82ad08e60a348f986030b96165a02fc0611b9611cc063844d0776017c1a787a9023e104c23f8f3f101a0114033c77d1fe9017e20a80c700c20fc420983e31e7e017c7098e731d4e3c4c02580310196038c81f8755061a019c79381590a9d017e209828d0e661cc487a868b2536039c42086f12042017c35186a9081a1d2c0c7913f208a08c43eb405f88e60fc48f984090862017c37b823b02261dd202fd0451cea044c02f8201078a2bcc4ec40c7881e031a09ec42709bd031e2268061051a0d7c406877d01de020c09e818b0552136413280cf1f0e07dc3d08215018e162c2f584610056047c15a4265874211341af88110ec6205c3a7880d0efa03bc041813d082a018414682a903161364132873106e60eec1b1803d055e413414b87ad041e2b4c1358c6286e70aa4239844d00c20a346d287bd25463a8c1a780a9023e169c00182af209a031414b816715a509960c5828d0d16099405480b501661f640db81e107a2029a09ec44d06be205c3a78e9b101a1df4077808322e6202c7ae8061082a04f420183730b3a0e5c3728e530cce195c15784e9052a11e21cbc44d06be205c3a78e9b101a3d7c1d0904d072d0dce5d884cf20ae0a941b94403892e4a6c274413d882a11341af88170e9e3a6c406877d22e63d7c1d0813d0e62100c01e8397098a08845e7834517a1100e5d88221175904f620a844d06be205c3a7880d0efa03bc041917300c24a6c09e84030b4a13a674d82af052e2e74822826b02262a72201c403099e098c3b08c3a88f311e47d944c5977213145dd44cf975e098c5c944c5a35e2eda09ec2ad0dce0a343999183014e1aa48a68797027a3dec249820120a24702201ce9b175d0f4639988110ec60a3406180831e850d5623982ad0e461c6c05392570b960f5a19bc45f06ed0ca6322882c85c70e7c51142dd8efa203426f4063857e1232030c413082a018403183990b6d0b1e1cc8a1880c7018c0308415081e11fc406877d2636081e1348a6080c7018420a844d144a11fc405880d1eba1df407782630106285c103829100c628a414d92af1e2e280410a8a2280c70a4495484731cf21c8c0314207889a103c2df415187da43ca030c40f074201840a8815d0522166c20a8473040e0b1c01e8e5308be0b7415292a9003e1bc47b583290c320b8c142813b00ae094a194c0a9060a0db216ec41502a2018410382dc860b020c87c42e3837206f426a83551c310b760ae847f102e1d3c16e42e187e611fa16ed119055d0b1e22687e6840f0a4439180e7084239e426783b70609057614882a9066e057410a88271d4506be30c81ae82a311fc40b874f101a3d7c3be8415089a018423982dd076e167410382e3055207dc75182e102a20b1c17a83290de61f8c32388288653309c98d8caa85eb309498d8ca882a311cc1e8815085c71054030844d08fe20343be8f5f102e1d3c16e83b7040e11fc40b874f101a3d7c226904d1d360e5a103c59d08e61a2c103876f031607dc2fe821911f2189c1eb42dd88fe205c3a7880d1ebe1df420a85b1089a018416e872d1e5e39cc115883085bb125c34582ad040e1dbc0c581f70ba623e47d1861f02e21fb2103c49708e61ab403a8bf104b2180c13c84ec83071c9c01e415182a202741a74151a38e06ea030c40f077a0e8420a83f100c2054439884cf1d4e3c4c7398e13019600ec02580e30ee640fc7f787550fbe0c347978f272212449a0a8c41500c20ef41d080e702a2133c73c830482a30ef41d0841500c21a2c073829108e6054472991090652081c13281830c622f6c40a8672840f100c88483a1077a1bc42ee8f6b00ea0f145ed4151877a0e8420a80610d16039c148847302a2062c132818317b60b8c20486a30d5208b43a5801105ba40841e281bf03ab132c2a3418380ea079c1034151877a0e8420a80610d16039c23f880d0efa202c3d180a9055a0a4423981990de20b74810806310822f6c0a883c50c9e153c9188547098a132c0ac84af000606fc71081831ff6089c3c38847104a1f2c131829903aa073c274875681cf101c3bc406380ea2fc410382850f9e04dc0df816f037901861d083bd07e21ccc22685b11e5e3a9c17a80e708fe202c4068f5d0efa39cc70988230456032c03180611052038c07786450ee6021449a873a81cf113482680e685eb0ef43998ea707e21a2c73c80a710320c8c78f8edf09de39cc70982f517b5120673e84808fe7062c3f941f18e4207c2423cb8b23da2ff2422ce531ed63952419ca3904c629fa418c5b1089a20a4418883301aa309a419d1af0c8a039c1d78f2e906330942a28c229053302460391af1809209e01f9020904b45cc5c0481ba63629823f3d04d089a1f9c40d882508fe11ec1d484270682325a412c80d0efa1f9c98d881a90473cbc739822b1846309c360905685eb) (q (ReplayFast.packedGroup 6 0x283c5e88b2108963d4414d829717a60bc45cd401d803a1a04348841b0e4a00145049183083a462c1e18679140a202c17389a68d031a0450946958cf2421c50146818a8a285200ec6810d220b540028465003a0a5c87f8b168d031a0435c800508ca1a548808b268d73112c32691190d2a3d44593469587420c42340cb2510262f64348841b05aa00145dc8b9f08ca0e8422385948cef044c3b2466f8046138a327c2990039008e0118e9a8c8707c47ac8b8e8c831c9c2ddc45f09d5122635586a5020612220cfc2a70d36067a244c36d0f620b5c33741698bf2183c05341678912059c0b48e1489133b340b68de485030a04806405180a21224327417988be1c9c2cc86fb0ca2473c13b907d071a05e494780268adb1c8c1c69183014e13e4384451f8ad21462246c16d1d71120e7318870884b0a3c8cb864087370e6c2dd43d785b20d421e4c4750b1a167c208811123060afc37b9064813302641e440eb86da0dbc16c833b003501ee3be80ef01d6109403d4063890616342cf806307ae195c321448388be39d410c83370cce175c246444f88be01c42dc81cc84ff09fc9038c16882316342cf81cc87a3167c19b4391850a084c2f543338e4615b424142c5871a1c8c2088e370d560f42139c2a704e509fe133923682cb059413f916e81ff11648d140fd81fa03fc3db411f823e006a106c2c51c81037623590e680a3113c199839100a10336066820d0e82037222bc51f208d03c60c286e308ae025c078464f88ae03ba323c00f092d168614885a10fdd147e28f86468417062c151820a82d7000c708816b1e49191e27d8fd503d911c615a8a0688231c8c1c68471092210421e8c6a5039a04141e844118b9e10420cbc2eb05da1cfa090c20f02420a340cb463994aa32048c98b56846f0e3404a826d0a2a08dc21786388bdb0a44323423d855a0a441078121227e08f42f686691545191e107913f0bd918e632887170b9e009a315c20f032d05ee39285d30e264afc0bd458fa24227ca0b2c28d0dce1c8432f917d0a2a163c0b246278e4609b41c69183014e13e408045ed841e0a9c2f641979ebe065a090c113051a0a9c107913f024207348f986b922d917b676081010d56051c3c745af832216ba021c28d0316010c7e145b7841e0a94146913f0b6d17a63938806833707d40cd45dd827e1f4a2e8c48703d5093612685d88b7f1a3473445b7a1b2041c7d9457785360a5c61f426f8aee09ba2cac2971d1909be94b826f0b2916c609f817c8b5f0a8c80a45a388d221cc3834597874e0ea45074595a242025c950458b950e429455f456fa2422d2228bc3a908050f86047809713fd0ec6224851686330ec418c403b80761f7a1c9c39307c115661d085ec8a8f0e843d442378e4208da276c1f90d0113a60fd8638842b0a4410a431b9cb60c6a271c059006d0e16390838489bf1a5431544cf8e4619da262c18b0add12fe36585ae878f0a8c1e34157897e055a0b2c72102c9125e15485d0817f00ec05f448b85320a6c50a44838e460e341478471020210c437e8593020a0f5c93240818102006a186c3a1061911c614781010dfd0f4614786670df90c46225904c824f049c022404d8622013203ac47100ea1ab41e844279ebe109a240c7931e0d11e68868a3888ab05ac75d44279dc62082206c439064d100e53e83a714b10f8e1c18f2085a70b4c19743e188ce3a921e8c1e704b10eb610b814d08a90dce57d910d158d0da62179072864705b46fc41d5864605fa0bbc17f03aa05da1aac17f02ee132c818413b82760ba21a6c00302ce37b20adc00302d2056c76e430384620a2a179c05702fd0b46168832e85c310bc21c8370856b0ecc1d48bac84cb113424540e58a8203920dcc0211c263c4c2a384f50605063e239834e82bb15e41a740c785a60112030c28d1f01017e14b829914050166030828d08e6372c02f840f00b2062c154834f09b2047c04e81bf0b4a168c20a826480b3017c063844d00c205740c7859d082a0e5c02c867904ea2a0413589e880b301840c7805f0b3a0e5c209841502ba103c23980c7089a0a340dc803d0b2a01642048483086210f413f8ea3029e15647f3917705c20da202cd0872232104c20a844d1faa016431d883520a6138c1b9882d0a3629fa02ccfd5047209fc75180591f8a12da0dcc0610826011c20a805f031e16740ae840f08e61134396845f1ca6195c33381b9081210f415a907b1caa3ea4170c38f01060b8215ac34d056a02dc7f383548373104c2ce83ff03720bcc19d80b706990d5604d8fa8869b372c1468ea3069a0a047c041b98b3a009c7f2872b001a1804240418f82ba017c20780c7089a063c33c8415082609d43988a65150229f4525803d075a0d14541418f80c2113420a84130e62421c01e85df0bda0ef47968ea71e62419c12585e914750576030805f081e11cc063828d253621040ae8691092e0d540b9841301ce0e5c24182850426063c1eb812124862e8c4f281b584c6275a0c7c28d23e6180c2e787b9037105ce0c781b482bb018494d88410d16017c20780c707e21054378841301ce17b41de81730d461aa42c8815d1d4e3b7c7398e131e3e13bc1f0417388e6460c2048733087a1694422415d8e661c44395833680bf103c0308dcb08e60a3420a805f02e6062c7c382a9069e057426c82658cda) (ReplayFast.packedGroup 6 0xb9c325842b0f05053e25c857e82430a3c0904099889a2f641108bd080df1af431a86831691017e22f85a5084900760c68fa0800b0eac00e80051716280402f8b1509c61194037829100b2053c5c784750dca11348c5880b101a1df48b980ef04c62e040418b7d08be394c2d2842117120264177827122da007c0a88b8307aa39dc06e4151883205420a7c29b055e0eac00e8005171628043e187c91eba1fa42af912d006e2e0c20585b516fd01be1d5801d000a2e2c5008b8d089646bc5c7805f162a138c232915b024a202c406881117061fac3fd877d1ebe1f9402986df0ad218ec8b680a922e603bc5c0808308324b545bf82c3075e0b9c32583150856192202fc3ab000a43fc5004005875600740378005089a0664156828f0dca2844233823d141e0e7c746805f041e45fc8f1916d029e05143da423d858a08f20ccca11089a285413a910d0d290486334880725661cc2002c3ab003a01bc5088a13235e28540cc8059000a462c4068121047b098c501419980de0eac00e8a111426112c4f58467246a1bac0928a07141e2824207800522b62034408877d1ebe1f9407780530dbe020c2b4863b24664b5450282c30d8a0e6414a406f8756007415a806f09c60c4419983a108fe09ac40687db0efa202c156844d22e603bc131808301160e14226862708ea0ab427184650332117c72985a50c7619a411e83c307be0b0c1b890f306620ce417f80dd0202130c13884db24620bc47cb8aa90226353a11ec23d17290cce1d88731074200f4199847e8763166c226918b101620347ae877d0abe03bc13580831eea2aba1c2cb930bda2a82199c80b101a3d743be855f22e62ec2188c06f09c61194226835f101620343be87db22e603bc5d7808308be394c2d2863b0cd22edc1e183df05860dc419880dd222e09c45eb82f10c4e2f3a17ed0fb22e501be14786e506220bf403790ff1642119c1788297162e09ac10791e3150a20ec3da916c80df0a3c391842100dd0bf61d082fc862343fc59142b58756007418882b509c60ccc23283850d66203413582631ebe1b7c31d80530ad21df4225812101de2a7404191c0870b0a341358263155a10a45cf42b5856a1a0423a86e721fe0e842338809101a1df48b9826b16322a141a28b1b1ebe1b7c31d80530ad2112c3be80ef01064b5416b841908b646a47468297162e083c8bf8145047e0d4407542b5a1fe0ad2188cbd507422024406877d06960c445eb8f5f0dbe18ec02985690efa112c09080ef173a020c13091c115550d2e8818b2286670a348c5880b101a3d742af826b04c62f645578ba1022618aa15acb25235e2c9a14ac2e7062907c65a28a64834319fc734406fa306029c15680a5051e0b141c68333243a173c260810124161bf40b4806f0175067e207860482df103c01b40699952464c5bc401d803a01a4271816f033e280472d84ab0b6e05942268a0700be280c50a85970529067e00e806902de067c2718465089a06843488a2283430074034816f033e1c9c0c1823714360ec4514419f9cb612ac2db8165089a138c232819f096a0d74201419f8532138c51a85bf14f905be03484e3003a19bc0b78465089a067c5c483b305e2413414b8b8f1a3a2df20cfc44d0e4e060c11b8b81171e144c8b9416f88ca396c25585b702ca0ad4226911905e244645cd829517a501a600e816f033e01a44f58a01051e197c1378a0708be14646e6856909160d2c50a406983423a6c3e187c91eba1fa42878a2903e201a20d0c44d0cbe0a3c14c82af0f861f1411d82391eba1df43cf81090426143c07781a10e42029c8c1917d0d2e156c2688026834327fc1f0818514b2147c0d0419f82de00741d98761033e2c54321803708ca43f20cfc3b30bca07fc0cf82fd889a413417e419f851e067a17ed0ff164d067e39083cd1dfa10741df416f803a067c0b78a0f140241e41c28415089a017c5018a150b7e00da14ac68d1c95067e00e816f033e43fc58a419f882a00dc0cf8b21048f0094881419fa0f20e14320841d100a4464232851c82df3a6c3e487e9082a01a68c58036803b0074123806909c611940b78a270b8a28020b7c46507660bf45c6844b09423a3c899847d171e0a5414b8569101a2df43be869b1f4a067c12b916d04b209e414280ef00ae020c174816f037d01a600e8247084e27b45138a0100d23ddc74d4427803a091c3b08b8d237a2c52123c5e5048e16dc2de869900be0abc3e2828d0eca3dc421346998896138c23285e5076644cc23e8569101a3d7c94886df040218ec93e45bd848e138c23285bd14261134348c39f096916f62db846505fa2e7c297c29705e10bf623285bc85e3113417742478a5e0894348844b05e2091c4f5805f2345091e29782f10bca07fc11286910766091c00284651d1e1fe414b8b16848f4a6c34c82fd048e16cc4278b168d23284c340d0ff1649089614c82248b7b0ecc2de452f8a5e1a042508b27237a2852340ca13164a204c5ec452f85320abc3e187c50f923d743be87e90a1e179c22591a30a5e27fa2f3cb7b22062a0a00ec3ab003a2e345008b890bce2c542718545171e0b5434045e7875600745c6844b171228042f38b8f0d220b54002868196fa0e8423645e785363d4200ec01d0b6e138c34085e717a22e6c14b876c8d0344643b68bd900730a6c01c401d803a))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac14285ea817700bc020804b0d6a02b4052822f03f20a3c372841f0176150c238422f83f20a3c37282a9076e150c26184710b0a31cc1bb40ad83f20a3c19992b307a216642cb865702920ed430985b908ae446c19b404b83f20a3c37282a908e63a8c6e5834f016a08fc93c822f0cae0a1423892a70286079c20980ad1f8a0414204843d0acd0106020803700960b940b5c30d08ca0e84226910b02d503e601b8465089a11ec405880d018a08c47ae877d075203e43e09103167d0b960208037005e11fc062824b100e4b5c30786070c1a076a125c80d0efa113482680f88463202c7ae846502d6102c52c416b8f82157c51b4121a2e630d207cc26b00d10316406877d10163d74287910300c9012e0208037005e0a3c15492b307a204842cc863b0cae05242dc8337018a0e3c025816702160b0c20f852b01f1059e1d0844d14c228bc8868a648217111c8c583c30fe903e61b4832f06da03dc28192291745012e025918a818b00bc2cc828f2566195c1e881490b720cdc26d812106660cfc02086b5006e179437682a90386107c03983b50a56031408580f7119a0da4853831d000605ac0b3853b01f212f42aa857d105e3fb43d583830b921a1478e404180821134209823104930e8478142318082104c0ad844d08fe20343be84671d1a09842bb829b0add076e1918ef2833b45442a684f71e0e18544014161815206740ee843f02c205b476e419d8c46187c1918fba82b712ac23f880d0efa019488189da80e7012c23f4041851e00bc95982a90dca3a8c239845f0b320f4432b81490b72009c020807303b20a2c11881dd06661854209810b02b32e8c25540738c3e13cc27b84f503d61024142843d00e60dba085c28f2566195c1e881490b72009c2cc83330dca0aa423f804b018a07740ec830302b5031630f84f70901012e406877d10163d74032910313ca27a43c589d6808300bc14792b30cae0ccc1c786190c26010433c92a715e6019423f880b101a3d743be910308ce418c4f44041805e0ccc3098619071e0a3c959865707a205242dc802709b618ec2cc845f05523a8c054840f08e60fc42f286e50dda11fc405880d0fd61df40208fb503c6102414582310096020c3ca40659512098c54b404b878211fc40687db10163d7419f91770586031423f880d0fb6012c0b380650c85031622683df14ca29843c58a2e80cb11fc4088763018a43e403291310fba1ebc242819d0919012e22683df06e5010628282e507fe0cc41c3402f8e6200bc01b80410096038e35a85470776038a025c28f08be1bfc32b83d10e02163401381430d6a1b94154804b00de156426084c31ec205f4118828b0322076c0ec809f0a0a03dc18e92f080df1ad47988edf049201ba025c65707a216340138143051e1b9415483bd0982130c0be823105160c840ed85048083080c3988649040600bc3988807051e1b94154845f0e021bfc32b804b0b8a010405980b501ea021c1ad835702160a2c24f82310089042e0f190e08083080c020404b8e620a3c22f86ff0cae1c0401780370d6a201c02580f5010e0d4c071cea71e62092c0374087851e1b9470e84430e6a4b12025c203005e010635a8037055210ac3988203052900be39883f108e6372c1a780290c8a056411f81190cce104c1de85591ce63a9c70980030196012c07c802f01c606e43b980411fd61cec7238087021519262a3920e8c8b080c398832b08261562195c41306550b4e1c782d30ab101be1e3867f00de28ea1e3cb4721fe28da0afc149041e0f1c0af8103051242e21e8c49109260f42321cdf702da3bba1e5c45b05b217b41f783cb02051906147880725ae48240968fdd0cf518d6856823a8c5746a414146278b5204ca20bc66305b24b0420b83bd0a4d17b616c92c125a9128633084a08b9f1c848be44a189420afc0534531828614c40bf44f19fc640ea21dc653046610ea22acf391e420fdc75441ed9e0211546fe41e983da07a427882888b8b0e7c1d089e28943198432986c9094116fe06880268a3b0aa407b851d08720c8418e836a88773f8421d45bd85520a14243851286ef18343008377032607ba2dac80d1ebe3ffc1d088328b2f0a3c2cc92b308be199c32b81490b72187c29683768aff2b8456f87e315ad156e8df8a488a7b12dc85f8eb48a673cc428fcea707ee3c7a28ec14100b91306299853d004d079615481e5014d10ae7e4842b03d907968c181e50bae1302289c28504260afc0f5450f93ae1f044f441018552425c08082388987050c299817e89570e847f889d889430afc8f9448f83ce4834912448b95f22bd43758a8e88e302d405982a9030211c40bf447982863d82238c1e30232127a034c06915010dce1b98af6885707a47cf8f9d09f60a2209cc139259510a60c88fa0884f0e7c53e90ff16ed109624a84910d750b7691a912105ba298a210c47914fd102e224871d13fd0f8685c8026879b040c1b643bf94ae29540928a4c838f1f8c43187f70c8a11241a28125038e376a0eac1d50c450ec62cb8470875f0f0c06b863f032e1d0c3c1868f091d0e167ab87c086670a3c8e7431188ca440459a415b8c3218540ad42238752088a10dc21b24090b1e8808b38856b0e8416342959d2a3bc41fb8f08847b0adc82591f284130b5c1a84199a2f2450c041820880df1194880806e831b) (ReplayFast.packedGroup 6 0x180424b90b90b7d0066142827b0859005e09c8047047642b486980910032005c170834e8123012c0238415083a04e411d81290922411c21290bf2482434c8568467005e113423d803700ba0aa4421809102160da491480f68273012c0238415005e0aa40068843258208ec8568123006e119c226847b00ba10747eb810b0272454414a82031d0a182a09cc6dd22ca12da085c72f0a4602441b6860f0bea44ec08583a50259042e1d0816081230e3c1b3913b0152042c048812d84c228aa085d0f90122031e130808d167902ee7af877d1eda027e82685e680bb20343be880b1eba143c8818a9b0f822a22023c04b00ba105401b802f018e105420e86d9008e027c05d814102f9027e3318661055208cc7f0843b0516425c298819103f2076404f83bd2596233407b40c7882a00dc00681190177107436b86d90d9a3f5c0c081f90ab20ef42994067988e1f04655405d805e012c2268415006e119c02e8661025218ec36b86d90d9a11ec033853d1f6a135c22a4067901a3d7c3be880b1eba143c88186df1531017602586610cc60a1c006841508ce00dc017844d0c760aa420e86d70db21b3423d8fd708aa02ec033804504663f8421d828b00ba01f40f1850480bb0aa402e80f680cf019c406405d887210bc02e8379052902ee16190ad0216135c406877d10163d742879103151d017610183bd02722332025c04b005e0aa405d823f02421ad4233806f235210643ea823b0c56046c096844d00ba064406381090ab211f202ec09f00360d3c0a0805d087205fc82381f90936189a096c17502e207a2037c6b50e5a00dc226846708f6202c7ae880d0efa04b40d9823b083e150c196817100de157c21341219b96063a063c4290106031a084c1f90e6d031e22683f2817702ec22d91a9005e012c23383ed0242106423f844d07e6020c6ef862b069e10a421c801b06e20dac0a085f7077902ee017804b0176119c2528083083e031c08480b3016a0a0c25480d3086210f43178cbf064d042615480f7085210dc217851d043d031e08c80c681770aa42398ea31b96103c0c78551106a04642098ebf081210c421e83cf0cda1334269924306e205f484d81808097042405d838f009600bc11d90ad028646a422d852707de4b0421b834e828742b423386b5006e1cb4226841f08f6202c4068f5d0efa04b40d9832524560db48598294821302ec025802f1b96063c226838f074208ec9608467215a0db423d8569101a3d7c0cf9143084102ee025802f0e5a04242078037081e1ad420c845b235218d405d80f307de10dc1a7800d0bda3f5c30882948213012c017872d089a042401b846708fa202c4068f5d0efa04b435a841f01e60cb40d9412d80d21f041e34109805e012c15484731d46372c0c780b50e5a104c23f823b101a42b4091877d1ebe042409690e1096e3a140ce8202825b3ed40aa84f70a0206cc1858409033231ea084c80d1ebe1df44058f5d00ca440c0cf89e510be275a025c02f009604242338121871e18ec1f6844d08f6203409085b48213012c1c7863b005e1cb42268835021200dc233816708f6042c40685b5058604863be85691fea0db2084c2a91d4601369128413009a12aa025c04b0cb219ac01791a9081e04240a4803708ce031435a845b0e5a10641f6847f01e604840068017069e04a421c82c106f2125a090c80d0efa1ad401b872d05523f5c14a8617096e077422680f708723fd41bc4109806e1cb405d40c5889a031423e40bb8d6a10641de80f2809700bc3968551009602ec01b80f3076a107a079c06f1e623ed428f40bb805e20d439682a91d460206912841300e6013682984b6809700bc3968203009601cc41a841f055243840aa9225002e04e407b842f0819012e017872d04060caa017c28f005e083c815814d02010106232844d08fa20343be804d015900be01780410096029404082a90e4e07e42a084eb083a10bc1db81d501ed020632f823f22de08441a7842f232e04b47ee8080810f1194226847d101620347ae877d02421f048b98c828103197c11f916f1dee0a1410885ab10ae0a0c2ae8080809700bc32f828f2566012c20e8558809700bc20d828f005e197c28c858d07a2117c95985bb008208fc20e83bd1e7a11fc406879f0ad208fc15486db085a08ec1428213042204240138283069e050c21c81f306d616cc8b180830a220f140d28b4c808300bc20a8037009611340208087061a0a6c20e8e690d1a0d8a043c44d006e119423e880b1eba021c28740ad8b1e2932043c65f010e1c9c8be916f0b0e164c10980270a5249ec25b408784060eec20e8f07047603cc0ed404187420102026c465089a11f4405880d1eba1df409087c104c22bea020c04b005e197c35e80410bd21c9c275917d22de10742c38e9f0b26084c1db80271e2614a493d8f271dbe0134709404188fe012c052802f082a080c1dd8641101a1df420e84571e7e1da436d83c50081012e017865f082a00dc14782a90b764acc22f83d122de14641018285042608441c884f101ea0a0c20b823b010e42b41a9841d0db6462c2ac83c5101a1df4020844d209a292a020c1db22062a2a017c02f0082012c01b86b508ca02b422680bb08f60e8411840bb805e010402586b5045e02b4226803708ca11f405d8230845f07e415492d70cd208fc3ea919b0b26)) (q (ReplayFast.packedGroup 6 0x2a40e1844d083e11ec17f832f10162034408838f076a1fec3be8763008e00842ed801105060d1c06480d3095e0f043c183fd05da0bac0708777207e20ac3aa852100da00040188e3e8023118435680370d4a1b9c38280110052048c1ea81cd0886154c198803a808f11941358639008e0b744fd4047811e030a01dc7eb089a119401085db07120e1c17684e7106d00864e882dd077d00660078017005e11d4154916d0032008401d823f0c5a1adc9188478807700bc90e916d016a02cc14184a90c5641fc3e886b7057e09ec93b80a703f21cca010c40f0242046411f8fbd097e3f6c8e44019801e005c017916d016a02a423a82a9091e006411d82c10c5a008411e921d0d6e3ef415f9277246246a41f68419014e080c5d18283008a18642558083078a043a010d16d091e00bc209840f0d52101c8298fbd1746134c01d804b077900660078017005e11d41548047243a006491c92311e0a12ec264884311f10066023803708ca003c8b680b5047a42b400b802f00323c1402684190042186422682c9102e1d3c02e82af052e0f1a02ec26b09560f141318ac28043003c8b6848f15e6113423d80211019013690e841f1f7a0cbc421804b835e23e200cc00f002e00bc023921d025200dc23292cf22da48a424787330b52079425b8019046611342f6847b091620343be8f5f00ca00ac8818ca0808f42b4007916d091e005c01782a90826048420786a30d52101c09182bf0512153405381eb0e66186401d826b04c20f1a01dc4ab08fe0f144068f5f0afd00be23a86bf2305005e00786e7051e488400b8041005e08d411d82c10426199c15f91f30b7a121c96782030a4a05f2017c00f051e010400b916d0dce00ec0174041841e1bba01dc28f016a02cc15481190c5612a424f841f02020764261402f801e005c01b9221051e45b405a80b308ea0aa42478203005e199c8c59239101a2bcc010c77d00ca0084015402f8dce0aa44218239093e048c289402ba2062792010d1030369005e910828f22da0aa494d8063081e104c09080a501ce3cfc022803b0246123c101854f0a26040435485d70a09003e0178017041e4664007841b089a40ac89e8fc908ce0aa43df90870cf21074366874d0da61b4423d90ad101620341858f5d0efa3d7c015802109a201040ee81df01ee186c217843901de0dec1db40418c3a18942d9838f05662d4487e8a4a804311340af8149076e186c13a85690846179a007c02f0e5a005c107902b029a421c33c919900423f4411d827d215a01042338fc90d6212542518129001e4b04023854922a21064196844d08f6202c4068f5d0efa3d7c025836d08c20cf418980f5009a17fc16590570619013639686210ed216cc1598604809715a437a90570bcd011e00b802f0e5a00841079199047640ac0a69087215a0104358849502524b04007863309463f247e8827d0552011c02583cb07de10641db8e2b085e189491d861a80973f2439686b1094612542338679089a107c23d832f101620341c783b51eba1df47af8461067a38ac18980f500ba374403481df0096013436283e31e6901a6396861d0b0a16cc2d1860480bb113413a8b110bce2bec0e38af0808f005c960802f0e5a083c8438679233200642d482d30bda11fc405880d1eba1df47af804704d6013682b80688097386c0b68f36808f1134245827516221f8c2f340418476083c815814d2332421c1548ea308260484353840703ce0774091854d004e0c2c2c4802b8ab20ef47898ea71ce63cbc06580be8043083c815814d2332421c3168bed0c12104c090840f080e079c0ee90531f7a133426981230c3a0c2c0f68559077a409456e401780560104010823f0242119c01b8017089a107420d847b076e3cfc77b8843101620347ae877d0096011c7978f131ce60f7404380ac808f119c23d880d1ebe1df4017837d0e5e148c969810b03ce187c2b486f5013d0106010823f024200dc00b802f05521cb435a806f01c608ec3ea862b1086046c084402b802e00bc0158415006e119c31d844d083a11ec405880d1eba012c05d402b805e1cb40108017089a029401d80370d6a119c071847b03f2202c7ae802b0a5a150c1db9047009614ca015c02f0e5a008400b80a5030200ac11984710b0a08c201dc40f0826048479f8dde8043008400b803b082a119c01b841b089a107423d83b71e7e210c405805d1eba012c020804d008e1b6c79783491e2501361548fd71f6a411c27d80b503e5012e18683a10f820d8a023c0a500820f1405780c70259008600b803b082a119c01b841b005e198431d844d083a1b5c36c847b076e0b6c010880d00ba3d7c36f8261186100ee01d802f0e5a005c22680a50476006402683b70096011c0918120809b11342098419006e119c07c847b04960312025c3b702b60924709819d02da3c9a00cc5ad003100ee017872d002e0aa401d80471d46103c41a804d0101011e01b86b502d603ca01dc38f076e11fc0398419049500662a383bb04063cac3b48572802f011c00b823f00961054233833f005e107420d844d1dee11ec73e8019012215641de8f2f1ce63a9c78980cb02ae3efc01d4091901a1df427681f90a8214c436e90850506006c7fa842880333bdc1be86d10e5e14c400c809102160a0c81780d10799042e15480f7021210dc14f40918c1a) (q (ReplayFast.packedGroup 6 0x48740568bda8077004402680bb007600dc008804d23e602ec0484019809a00040088019008e00ec1c7844d006e119420c82b508f620343be80ef0106122412f8080808f00640008073009a00448c191f3008e027c30185f50bf610641c7845b22da007c378902f01d60db402b82f31d7a056204fc03b0021011e20d802e803302fc026809f056e00040398293006e119415684750dce00448b684190836011c00f86f1205e032435586a50912040c0d7801904124b5200cc44d08ee203c3a4880d1ebe19e431d875d0df23db42ad818114fe00644f340c9a59e08b494940c785b20d3a05fc001009a00dc0398475013e0adc023802b0ba60a4c2268465055a1b9c0088477101a1df40778083017e122437781af018b0a142e840bf889a013401b846508ee20343be800100e611d404f82b7008e00ac008916d101603bc04187eb01521064782829308b61b9c967921d205a02bc2938ebd05b20f941a784431e520cc414284870a4a0e1c1a6817d05ce2762057c60d07ae4b52023c44d08ca004420c841b08ee0ef4399880d008e3c7c98182e71491027e039803708ca01348f985b323061134008916d083611dc054802f0e66202c37885f50c021fac81787450f6101ce0268011017600ec008804d000e113401b84650002027c23e88170e9e02bc0398004817716642b640afa4420adc003845b08ea1b9c20c83bd00ba02bc1e486ab0432395402d9194815f487405680ae80bb0b641f2836507da0d3c02e8518815f286412f8a2a815b06e424c83c4813f0134008918323e61c8c048d16d21ae021e20c807480e709a403940758ef20ef47768efb07ee3a42026c01102de01341d0844d08ca11f44058f5d0122000403a809f209a021a04fcb3b0abe2cda048c247009b013403a8091002209a41cc8419148d0246008800108320ad2026c799089a01340088001145202441cc841914950246232847d1016205c12f87eb0e9e28ec74d8267054a28544f481f9223e466409f8cfd14960a1405482e71f6207aa040c399145501360008075010201340378311102609a45ba404d81021194213804d21fa021e1348b788103113400080810442288c1348a7881032a04134804c80eb106c008406f87661e62036c3a105c5017613c8f2880530e7c50740118022001402e802900da1134031835e80db081c0024029882a004402e803708ca00a44f98b1b089a01a614c877a805343fc232864f1411004602e8011000200a420a806d21fe2cbc5af825f04d62d040348a8e80530174000803708ca00a40368247165e09a45af406d8002081c50e402980ba00448fc9189005201b45a0852f16b901b62268f51093a0a5c6214029a31211344f98a2f14be0a5c13780290f22293202ec05d088e01b4002841526361df43e2880d00de0d7c039ce9b142101be98d877d101a01ca036c05d00221a2c223841500da01bc38c931a80e704f41a0406f800201bc91090ff166e1dac59c406f81520e847fb844700022cd423382ef052e01d4594406d80da097c1348075146d01b6223800108ce11ec40b874f24be01d450b40698d5a438a031c80d102e1df43a78e9b04d20d2a02ec05d088e004423a86e7000200dc23283c3231620343be931b22e644040028b2d00c62cdc092826304d60b1c5948a872442117c8ea90e306224334177844304e2469a031c005000247e48c48b29166a0a5c177405d802a462c406877d00ba4c6c002405d802a462c40b874f101a1df41e18465088e004423a86e700024c6c07789ed012e286c92f8a1723f228940928a2708be0abc135827113aa1d6c8ea90e306621eea008c01100ba1e34031405d80ba00440008a1d082a081a02ec44d002200dc02e806900da204c1288b1a80db2d847a98bba80d3017400881f114110176232844d00220174031829b0ef5018e87f8b6080bb00440008a65143a097c1348a2f14c23d6452f85dd04ce2772008c1530002012c3be8010809b000451490ff1675012e98d8a2923262cea023c001008e0b8c7e54047944e288c40089ec80833a6c8a092ac800308740008004807710642ac402b8e4a30ba014d1a305de298a008c80d0e51003e0158a9680030004007802122da08ec8c48011249e1e442e785d51ecd008632984a08023003c0009189016a1054220924f083a00dc11e81e103ce15641de846515e605fc0088017078a46fc85681888033146c3634017953243fc4f3401193b244045454001801e45b405484750dce005c01780190d5a083c8cc902b03ce077405380010476004433583ed07d618ac0e68339014a0112008c63b0e6600dc232844d083e1f3425f847b0c3e2034408838f076a1df47af8763008e1bcc3f080208003005c007916d0032083c23a902b03ce029c39985e5005e1ab401b846523321aac05481c3000242fc9218607039a153410c82ff0832113423d880d10221df43b18011008e0e8412683be80231ab401b8465089a11ec405802107420042000c00f00320104119820f233242b400b916d2056079c053873303ba02d401786ad047a1aac00084190c560f2c22683b70592187c40685690efa3d7c37a802900620f1413583a11bc500c6524917318d900a625583c515c1000600c820f233242b4007916d2452005c23a902b03ce029c39985e5005e1ab401b8465016a08f412086ab0cf2) (ReplayFast.packedGroup 6 0x46271841b00e2462a007c44d043a005c001807709c6119400780690192000c27180110836297a034ca7b00d22f42007c00309c6119400b800f0022008c20d82251411003e226821d002e000c03b84e308ca106c03c83b31426003c5314079896a09945dc4077855a1c8468e82910efe460c34980be804b1a3c06f873e8047112c1d980d0803b007403c8076802f000c0128023002e02ec23a82690522169472986650caa0204065844d06be203440b877d0e9e03bc12f8e9b010631745e78f93089e1d4a065c025002e113423a80230176169414886651ca6195404082690742138c232847d05de202c40682970fd61df413380ef010604cc198833900b6032c069919f159d032e332916d039a02a41dc91f2810309a453c82251422086415f81110195005e012800304d2038401b844d004611748ad880d102e1df43a7825f002e3a6c10e826722e630f45d780f915d9005e07080370046117415c915b04be202c3f5846504d2295453c8a37010228440cd8016804b03cc001802308be09a42718e53057218ec01287471949009613484e3004a11942268023043a0bbc1d98299052e11f4406877d04ce4c6c5db8c4515ee03e60fa80e2804b009440d40f381c200dc134844d22b620343be881b263645cc64040eba2e62eb2071c18b24ee0a44156916d04161ba405a80e281cf020c0a840e38e961c0c17492f4818b168406240e180b2000a069c299103903463a8847c8197097c51b40238046000c02c8063006d03263a888088047000c02c803704d229fc0118bd5005e113433c835f101620343f587fb0efa4c6c653841922da31ec054818c813b3ca4141809d09fd0316074813f057503062718002817f11d410d40af820e46c2056c0c101ed02ae29b83b505a1028e1d085d8813f320c63784670732099204dc27921ed02461e180db05ee1dc2043c2b7230502061d384b480e711d405382730e6501c640687510efa4c6c12f8c4680cb098c5f240638ea2462a027c46b0735013619f85168077052c01d40478e4e08da022c005170d007604d801c80830a441e9403b83ee0eb2018c451065100b61d990fa80331c2c8c5401784ce2792008c10d2315003e14c81c8800f117c36886cd20fa02ac37d4003802201343738475000e45b420c800f0de20064002841b00060e8400b401987d20f9416f844309261a82001c0070022106420d804d076e000c0078005089a103c01b846508ee20343be8f5f22da00640168031056e00ec85e403180621b7c1348229174e2d3c7a58040805b11342328477101a1df440587eb076e02a423a86e7230647cc2d985fb070215840168e4d078900b62268465006210d41c98c6a801f004420d8419000e000400783a1056a005e1348de2801f001c001844d00020a4c026916d0166004420c841b08ea0064782802f081e00dc23283b70dce11dc406877d1ebe00b475e83e907ca110c19e92cf0aca1d7c127834d002e003c344858b156900b60038003089a0134008840f006e119423b880d1ebe1df4052916d083600bc15b841900323c142e983b7000200b401d861f008a3ccc3af8127050501161db8001217a2f6a01dc44d08ee20343be83b7000212ec1e28063260600c2016c44d0ad2181c37a83c5006100661db84750dce00042a385ad0e6600b479580a7016615cc12e90d70ac21da41f580a3007e4732001c04d22da001c23a86e700221174001838d0e4615b405391830b2613e42b08312800700640028007002210641db80010a8e07fc01d8ebd07da0f64001403b809a0044207800708320edc01b80a50a8e00640ff8087056e38c4002841b217a00ec4f7401980221174026840f083610648b680072442006402280a700e213e42ea81e704f21c242d5917f24390116008804d000e45b420c841b08ea103c00c92210a8e02cc052845d076e1b9c00087fd008a3af41f283ed0006110c19e8493259e157424c870304f246641019025009e0b3454a40458022103c20d87fd009a45b405a823d000e151c0528419076e000423f880d0efa011c7998283008a01cc032811d0996080c1e2902518f209ac56e4065800e0004032407380021344032c0ad00c609a46359173148d018e50c9103165500669108547076e460c8f985d70baa079c86b835500b63c1c2a790050579001e008840f00320e84003405d8d5e460a003c007000a0064008841b0077018c23f402d83fe0ef43998efc800f0004003829300320134008845b08ea1b9c8b68419083602d4017823d005a11fc406877d00763af416c82d707ca0d448178283088612247948339050a121c292817d1746005c8e28064807701340008011000e106c017916d016a006423f88110ec61064156823d005a174c05482930dce00ec039805d0002487481683050a4d01ce0b492fd018500ee02680010022001c20d802f22da02d400c841908ea0ab411e802d1e0a174c14986e7035e00ec02ec0c50ddd00ee0548001243a40b418280ae805b00bc0e183bd0e66029c78f8e131ce613e486b81e7005a1da40bb8edf205e153c277886105b21432003c0190742004402680bb0002001c00281ff017645b420c86f1077a40bc77e8e67044e08ac27086f71df1001e026803b056e004405d800708ea1b9c20c83bd00ba01cc1e486ab04320db4955805b087a0d62039c001008f)))) (q (q (ReplayFast.packedGroup 6 0x3ca496a8bf508ae0b0c16c82e7062e0a0c05c8e5680333d7c8a18f6d09721b843fd8009001e24f422680c108ca035c1ed863f01ba155c0cb804707f207145f540178032151406084650032112c00b8009000a003c5148c2107ea0ecc89982f1180211f42b48297101a2fac3be8f5f1e6645e47b680830c7604cc96a8439018d006600480190052008c06084650006113400b80090056088c23e8021101900a600c844d00120884511401981821194001844d002e00240078a29184200b400c402380de307a010c77d00060024015806f22e62fea00cc00f1452309c8b9802b1801005e0a98009001e28a449e8c09184211341d98017184e46f41a28b3b184a138c232918b078644cc8df880b101a20442b8856b0e5e18ec31f87fb0efa1f940778f790116021406b83dd032e0fe433c86dd0a0e107418a8bf4802f1134004800f184230245148003018211948c583c3101a1df43ed80171ca6169431d83df05860bc40778271010641dc1988fa8802f003c00480c1231620343be8a2922e63002008c221146900260a9800908360044060918b101a003c1349303199900460a980090022000c060918b101a1df4002844d01de020c10a800f0056097c61f917314750046004800500061134060918b101a1df40778083042a202c3f5800f005600448b982690836325a008c0c108ca000c002800f14b229f40cd826713d100260078009089a005c008846908f6202c4068f5d0efa030498d930300cd005e004844d002211a423d880d0efa4c6c002800305363cec3a882670b6603a457c40118012003c060801923161d446554009802e11a40088005001e000c01e844d08f620343be80ef010608540048730802f0304226846508f620343be8011000a000c148818b0b4a03bc04181bd03ea099c00b4011889a035400780c100421134232847b101a1df4008841d22e6027a00bc00f00322bea008c00f01821134232847b101a1df413482f4800b030400b802300721e3400183ab000a004440f80631425005e0118039075600140078a15002e03245ec40178756003c002801704d22f5a011c023005e00e423283ab000a003c001802b00520e8422680d1013100a61d58029141e11340d8402f875611342a3802f0362283a011c03908ca0eac002800f17a628540118003013211347a4802b101a47ac5d8403980720eac002800f00322eea017c44d08d20eac1d8847d101a1df414d82ef01d500ae00781c08043003c00c8a64802f207c001401184d22842007c011001e005c000828d00b21e6c00240178022003c00284750bfa19e42e9802b0006138c02c81f71f9e1e6c226846504f2005c37080210b3a00bc51289351012202c40687fb0efa3d7c0778f7900a61b7c04580850c7612e404e8c050786037406b863f07f20cd40cb402f8006138c2328005089a456c092880d1ebe1b7c131863b013a2f7c13580e9156d008600184e308ca008451283f517f9008600184e308ca098c0108bdd07ea285a010c00309c6119400280e9004209ac1fa8ab4804309ac4ea40178006003c0028011244211d40158c2304d6098c55f867d17d1004637380110556005c00092a3051a062c02c804f004200bc3738011002e000415592a3009e138c0c5828d02ca018426c918b00ca20343be806904c2098c5844069946a45cc61d402f8dce004400b800105564a8c027805903160a34017802188ea1364010402f8dce004400b800105564a8c02784e308ca062c146816509b20194030802f231501860c582ab08ea1b9c95185a500c20d3a017c547005e14bc406877d00d245cc61e4069901a1df41359173158900be226859513ae09ac51b4021805e00840ae402f8e6600bc053921d017901961468113233e1d2c938404f851a16bc10790752122047a00bc003001e013c2718017183e01b4032846d17c90196008800f009e138c2328017183e112c51183f517f601b423e880d1ebe014c2b482190efa45e4041807322da47e40f08733183a06ec3f8826b022e2af2027c00300ca003c00b844d09c61194008806d08fa20347af86df226615ac2b88811107e1df440587fb0fd601a47478297009e47e448d91791e8a022c042807108362f7a038c3c30c7e035c0cb87830cf21d4c20e8074809f003c0368733014e16cc2f886c522da02a40f081e71d2a013c0b18ed680d3138c23291330ad2003c03491f90b2a285a034c071144a09e4135826313aa466450b4065801e005c22684e308ca0044036847d102220fc406877d0386289c17880ef052e022c5f4807322da47e42d980a903c2079c3998c230be21b542ed8ed70a12218200bc00300d2117c0088791001e005c60e806504d6038c0fa8abc802f00440348791001e0a442d28071076611fc40887631ca61fcc31885a50f2245b405480170186039c33940718316138c512844d22b620343be80ef04d6020c4ea81f5037901a600780e1006e11940348bfb144611241fa40698022003c001877f00d201c4226869d17f901c603483b3001e000c23f880d102209ac131877d0ec601c48b98bdc80e345b405480c3011e031455a4069801e000c3bf8a2504d6098c4ea80c5142d011e23383c3075e0bb406f83fa802f394c2d28291031613542f081be80230014007c017001e0b540018017008e0042007c017001e47e410e800300ee) (q (ReplayFast.packedGroup 6 0x1a468e8000810f01ec034c069053646ec0868123010600e498d841b00dd020e004810c80f747e400040718012031403880010bba099c0584071824e47e400b406b80e2099c035826f013901ae038800904ce04840358001214606ac0514071801244843be87c5024200047d28135018501ae004812100023e940358267014612b405d406b818612b40224065811a025c081406185360a64030405d808a4c6c06f405b8132012613380ca806b45cc07680cf01b6038a018c59f0af5008e067825f01dd008613381248037006c1e280fb0141006e1e2801b061e0c04705401b9c060c24786401184de040a002c33b063d000e0fd80048003046c12080650006000410e8009058a020c040826b0dc211640248011022a0a6400d80c1030a1c7c74d8031105a1edc3e2863d0efa45e47bc80930199006e1cb81cb00b9000600180650236008c000801102720a648f6805b1d361f0c3e2801b0e46008405e8173006a09a4981810a806b00040fd8f5f018e031401a84590fc620b408b80c90c761b0436281cd20ca3bfc296802680431df404691c500f6031200dc065023639e401b800300460004008813923da016c3f5916d2306029c04380a90b66172c0e680ab073a0082001c0650006006c011805b011e45cc3c0876322da02a4944405b821209a4067401b8236000c0048083021a040c135826f025a0122001c11b00ca45b40548003210e47cc12c85b3025e079c46481388007046c032916d01521aac02d806b0822000c05980b50432073419b800123aa466400d8279023a146426385b0800701948b680a900b6000c04180dd00e2002414c8715018d000e032811b22da02a402d806b08221bb435680370d5609041348133004604e401c8299055e1f0c3e387a30fd620fc0014133854e2b2c19b828f18ae065405b406b8236005c04080830046039c3f1826b041e21a404c91990e9e3a6c08a405b8236019402d80170106008c135820f1bba02648cc812f253a045475080c080b7046c03286ab054e01ac011800100161c4409981cd00b6199472982792332094c09c812f05323a6c3e187a3039e061405ec0bd04d20342099c45d08ea104419c9167107209ec1f385188237046c099813d02350196032811b027604f600480828277019408d813384c6002408c4065826601940118123000204a45a2813880cb019413480c2827301c4134804482670024041826b0132018c8ec8b45022904b615880c082530a8c09f81f923320a0410b90b70a720522000c00104fd049e0008674824b0004253404980020122091c001059d002e000800a824300040d4411f8002316a08dc001264d04660008a32822b0004506411180022c7a087c001179504360008a708217000466241098002323a081c00114a10406000898681f300045cc40f380022f8a077c001187103ae0008c2a81d3000462c40e780022972071c00118fd03860008c4081bf00045da40dd8002327a06ac0011945034e000892c81a3000459940cf80022fe2065c001144103260008c02818f000460b40c580023062061c0011835030600089f6817f00045aa40bd80022dba05dc001154d02e60008a928163000458240a380022c1a04fc00115d102760008b00813300044f0408980022b6a041c00114e502060008a7480f300045d5407580022f1a038c001179101be0008c9c80db000462a40698002330a033c001192501960008cc680c7000453b406180022f3202fc00116e501660008c7680a70004633404f8002290a026c00117dd011e0008ba4808700045a540398002305201ac0010c6e3062019c0011466097c510402f820e0962016c1fb05220c6c00f813a80570004015868d11f500ae0008be30e8e3102014c00124dd008e0008a2104d229ca010c00117de09a463a40198ca21bdc8ee8026802f000436140118ba60aac0fc813f0b0204540f586ab0a720a22007c0010b9900260008034800b0514969400388d6170405883a30f3a0e542f781d31f1e17c40c3838b0a1612c42c18055053a1d5a000c00500060004146818b0182119415484d900123e1c0fb80cf02923e8c0f78057208202cc2b4859b089a003c041883d01de028c87d400f83160a3402187d9036d002600b8545002e0a6c0608385002e00440378003000200140c58059055200240078c5f00be30ec04480688023005c14d80c1070a005c001844d000200140c580590552002400840178182119400b8019002e003c0018001000a0084225818b00b20aa400480c108ca0a3463083b308fa2034408877d1ebe3e643f28f791eda07d4569826b18c6106c62483dd06321074619402180060004002818b00b20aa400480c108ca003c51d8019852e137200bc0c108ca003c2268019052e005c00c8297089a000c06084650002003c02f802105de325402682fc8043000c007800100be006414b844d018211942018e8c803311340018001000a062c02c82a900120304232800f18ca28ec630805f07660bf461f401795060bbc6654009851a16dc8f190871a6646da001c0190a8a006422681ad003211340608003002e00240028a2705360c6c0d08a248033113400b8005000607dc02c80c10012003c51482a907420d7c405880d10221df47af87e501de3d148b980830066021460082150b3a309c3d08f6d04f218ec00c8c092466) (ReplayFast.packedGroup 6 0x3e2401a4021800a005c00d80370152000c00781230e5e007412c8fc903ba001a00ec3750cf21b247aa80d500ce114c1d18e531e9e017a003c0030036005c20e86db0dae0e8c1de8ef31dda37e477c84b31ccd001600e8003002a001c002811f004d00162f280050186034c079829b004204d2013c5e5000e001400a8003003a00a4098813502020384010d171005d001e0038015003a009c01080c3168a0112013c0d5168a037a010c01d000e018438a4007802a007409480070186099c05140078006179401080070001008614d86e300e21164758813522e21f0c3e2846f1eba03f43be8f5f20c61c34314802c803b005423a82ad0dce179400780050dda0004392918904b6461c8c1884102420394013807d22d9004e20a8732801f000416a801d0d36000c00780211d361f0c3d180d8801f005c001801523f21a6c15391bd262245b48f98259015216cc27e87bf025e015c0198299001e044403c81310b22004c06f4033855e1f0c3e287a30efa074c20d805c803b0074001402f88de0a6c3e187c51eba1df47af90630e1a1a1c016c4e50b863db48a191c5029d009e14980688047106c079813101c10086038810e8033196c00c401d800e1c84005401b8016000a007c297053203cc03d8044801b110c03f80f6800f1794376800520f2001c2cd85990b0e164c152802f0f7e04140a3800c800f001c393801b0a2a007404a843323ba009c294861b04da003c0fd803d226a105420e802f05f60c2c010808880371c9c00e800f000e006c83e91cf04f209dc13d90b9004e041c0578255028e07f200dc0070e4e006c6f5861a80371c9c00e800f000e14d429485410036009a00ec65109be10c437d401b83fa0a8c0c9856708661bec7dc86cb23a5003e3939079000e188430e853f0a82006c00685290a6a001c393837f239e194413d83e0801b000c0068267001d006e393803d076d001e39386ed0bca007400284cf20f2001c29f85290a8217cc2ff87670046006c18d80410ac6178a011c0070e4e1b641bf401b80061e24052806d001a38b47188e350686099c04f40078dda179400287270036473c003809a80371c9c00e802d0c4a008c0fd81f90dda17940028415083a1d9c83c84cf0b6600ec32d82db1d8a006c019403b80c2105401b841d0ece1bec37e86dd085e111413c82770cf2475c8bf80f7025e02a4019801b058600ec01f81d3022100fe819804501be024403c403b8f4a1e9c3be887103ae012a019c061009a0164021805301e2011a011c6ed0bca00140168727003a189401981fd0046077c37e827922fd00ce37685e5000a1c9c13680950d9a10bc1528259026e03da016c6ed0bca00142fc85930b0e041c2cd8599003a1c9c36e865100060294036840106c238bc71c8e331c5238c402a830710d9007637685e5000a00743938deb239e09e413b86cd04ad007620e801c8047196c32e401d8e4e0dfc1db40158012000a009c01d016d004620d80d48007000400181190022004c00a803304c20264146802d022a008c040811324e2069c2d3402385520a340c584d90dca197c95185790506008c0c5828d022607d42d085eb24e100b600b81a300c500560088003023200cc13080990a824692009c119002605ec12d884101ca008a009c0130102046414b803304c219dc04c401382ca01da001c015002216dc0658003005a01241338099098a04fc8bd8012805b005c68e806308de013a001c015002216dc14882a50b361c9c7dc842f01ee016c27480030059005600885b701960054031803b00a207ec01f405188de16dc06580170092013e1ae8114809307d401fc267013100ee040801500c6004414d846f0b6e032c152813116da039c831870d1e6619e42d9825704b24bac086803b255e045201dc2850c8e00ea00ad1f905aa1a6c8b68073022a096405485b303a10046008803f0102005400b8d1d1eb2018a01fc015018200fc08a801708b21d6201fc0c1002a005c2ba845900221bd442e8f5d00f64bac03140118066046414b8015002e0304008806300573d6400b401181fe020417c8010802b005412d82d50232097c0658ef70047098404c401580c6008c01585dd013200fc00a805b210e19e47aa403f8c9a0122015c06302320a6c20a83850029008e0318115054203040c2846f0dc600ac08c92af10de1cf41228243004500ae03182a1030a1b8c01582050f6e1b3a015c2a5030a018c237917f04ae04bc33c80238b8e0a84241870e801f02e4035809e801b033c03580d0800b013c002800902410016007804f002e008c00085410e4e106c028837f0c7605e40c1854b04ee16ec2cc80650de23a8c01b800502fa04bc0154005801a3af401f800480cb1504393841b00a20dfc31d8179030616ec875817d025e105401b802b805600a420280f904be0112002cfa905c20012028c5990e4e150483e837f0ca204aa011c04f0012008c00080650836014412f80e080a3023c000806500a2107412f80ea80cb002420d80cf0192023c028841d0249003e00780c504be03a2027c081002e000439380331cb6201c2dd80c1083a039c79f8103014a0194106804e80db023c03280be80d302b4145404b8096035200bc017021900e63908000802f002400b806d04be00e200bc08700ea020c01c810d1d361f143be931b00de01a420d801680d3))) (q (ReplayFast.packedGroup 3 0x3dc21784390032177c00f8257013609641428fc9003a051c1008006803b007438185670ffd007600d86db0039007e0028003001e006c3688122803b000c00b80310e960eec0ff806d014a19c200cc2a5001a03dc231800500364aa401b8003002a003c09187bf0e5e006433c869f0d923d5406a80c307864c6c3be87850f8a0abc1338271014646048cc806704f200c428c40198036026c12c873921c63f240a68007087210bc1018ec700321eca006c0050006003c09184150152001400b8003001e048c15287bf00361cbc01b8021003e0f5407a800d003a0962006c0610dca00540018057016e0034222845f055e) (q (ReplayFast.packedGroup 2 0x3cc062829708b20abc41692550f861f142b8856b0ff61df47bc91790116021420d80c9078618fc06b846b032e0fec01283f8801f002c00687330012001c12f802301d100360058039002a001c0058731023e0abc3e2877d0056030c98d8010800f000420d80050006003c09182a50f7e006c397800d2552) (ReplayFast.packedGroup 0 0xc000800708360012003c00b002e00340098733006e001c004800f01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36486 : (runProg 6 (evenMask 217) (s36486,get4 s36486 0) p36486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h39 h64 h76 h79 h80 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4813 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u108 Z2218 108),Z5624,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2874,(R Z6840 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R Z244 u77 77),(R Z3992 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1490 93),(R Z4902 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5799,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3006,(R Z7324 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z5408 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6080,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3208,(R (R Z7677 u24 24) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4618,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u39 Z1994 39),Z5512,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2758,Z6548,Z2758,Z2758⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1310 28),(R (R Z4833 u72 72) u112 112),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 Z2297 45),Z5649,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2890,(R Z6907 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4032 u72 72) u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1568 29),Z5331,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z5845 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3035,(R Z7367 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z927,Z4434,Z927,Z927⟩,⟨(R u108 Z1849 108),Z5427,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,(R Z6196 u74 74),Z2651,Z2651⟩,⟨Z3291,(R Z7786 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R (R Z1117 u24 24) u30 30),Z4686,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u39 Z2039 39),Z5531,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2778,Z6620,Z2778,Z2778⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z4862 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z5688 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2953,(R Z7000 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4277,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5351,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5864 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u28 Z3056 28),Z7540,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z968,Z4468,Z968,Z968⟩,⟨Z1934,Z5447,Z1934,Z1934⟩,⟨Z2672,(R Z6280 u75 75),Z2672,Z2672⟩,⟨Z3326,(R Z7852 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1147,Z4714,Z1147,Z1147⟩,⟨Z2083,Z5574,Z2083,Z2083⟩,⟨(R u39 Z2797 39),Z6704,(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3613⟩⟩,⟨⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R u32 (R u28 Z1418 28) 32),(R Z4886 u72 72),(R u32 (R u28 Z1418 28) 32),(R u32 (R u28 Z1418 28) 32)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5704,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z2987,(R Z7162 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4316,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1762,Z5380,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z6000 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7622 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u28 Z997 28),Z4556,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1963,Z5493,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3393⟩,⟨⟨Z1184,(R (R Z4794 u72 72) u112 112),Z1184,Z1184⟩,⟨(R Z2158 u44 44),Z5592,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2838 u103 103),(R Z6798 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1266 29),(R Z4819 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2241 u75 75),Z5637,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2878,(R Z6848 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z256 14),(R Z4000 u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1497 93),Z5315,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z5804,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3015,(R Z7329 u75 75),Z3015,Z3015⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨Z1825,Z5412,Z1825,Z1825⟩,⟨Z2633,(R Z6100 u64 64),Z2633,Z2633⟩,⟨(R Z3233 u64 64),(R (R Z7687 u24 24) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1065,(R Z4654 u112 112),Z1065,Z1065⟩,⟨(R u39 Z2001 39),Z5517,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2763,Z6564,Z2763,Z2763⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨(R u28 Z1322 28),(R Z4837 u72 72),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u49 Z2895 49),(R Z6959 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4042 u72 72),Z300,Z300⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5336,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2518 113),Z5851,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3042,(R (R Z7387 u64 64) u75 75),Z3042,Z3042⟩⟩,⟨⟨Z932,Z4446,Z932,Z932⟩,⟨Z1856,Z5431,Z1856,Z1856⟩,⟨Z2659,(R Z6216 u74 74),Z2659,Z2659⟩,⟨(R Z3311 u112 112),Z7810,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1131,(R Z4695 u112 112),Z1131,Z1131⟩,⟨Z2045,Z5553,Z2045,Z2045⟩,⟨Z2782,Z6660,Z2782,Z2782⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1369 28),(R Z4866 u72 72),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2331 45),Z5692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2962,Z7029,Z2962,Z2962⟩⟩,⟨⟨Z406,(R Z4293 u112 112),Z406,Z406⟩,⟨Z1735,Z5357,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z5868 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3079,Z7544,Z3079,Z3079⟩⟩,⟨⟨Z972,Z4492,Z972,Z972⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨Z2676,Z6352,Z2676,Z2676⟩,Z3333⟩,⟨⟨Z1165,Z4726,Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R Z5578 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2809,(R Z6723 u68 68),Z2809,Z2809⟩,Z3618⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u32 (R u28 Z1426 28) 32),(R Z4890 u72 72),(R u32 (R u28 Z1426 28) 32),(R u32 (R u28 Z1426 28) 32)⟩,⟨(R u45 Z2385 45),Z5757,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2991,(R (R Z7235 u24 24) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4324,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u39 Z1772 39),(R Z5385 u112 112),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2588 49),(R Z6020 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7646 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 Z1004 28),Z4580,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩,Z3413⟩,⟨⟨Z1195,(R Z4798 u72 72),Z1195,Z1195⟩,⟨(R u108 Z2173 108),Z5596,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2843,(R (R Z6806 u24 24) u68 68),Z2843,Z2843⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),(R Z4823 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2276 108),Z5641,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2882,(R Z6859 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z263,(R Z4012 u72 72),Z263,Z263⟩,⟨(R u93 Z1535 93),Z5321,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z5809 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3023,(R (R Z7335 u24 24) u75 75),Z3023,Z3023⟩⟩,⟨⟨Z908,(R Z4402 u112 112),Z908,Z908⟩,⟨Z1834,Z5416,Z1834,Z1834⟩,⟨Z2642,Z6132,Z2642,Z2642⟩,⟨Z3242,Z7742,Z3242,Z3242⟩⟩,⟨⟨(R u93 Z1082 93),Z4662,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2031 39),Z5522,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2770,Z6584,Z2770,Z2770⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,(R Z4843 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z5670,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2928 113),(R Z6974 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4253,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1659,Z5340,Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R Z5855 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3046,Z7495,Z3046,Z3046⟩⟩,⟨⟨Z941,(R Z4451 u112 112),Z941,Z941⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨Z2663,(R (R Z6232 u64 64) u74 74),Z2663,Z2663⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7817 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1138,(R Z4700 u112 112),Z1138,Z1138⟩,⟨Z2049,Z5558,Z2049,Z2049⟩,⟨Z2786,Z6676,Z2786,Z2786⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3857,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1404,(R (R Z4871 u72 72) u112 112),Z1404,Z1404⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2973,(R Z7060 u75 75),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z452 65),Z4297,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1750,Z5361,Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R Z5960 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u108 Z3084 108),(R Z7570 u24 24),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z984,Z4498,Z984,Z984⟩,⟨Z1951,Z5472,Z1951,Z1951⟩,⟨Z2680,Z6380,Z2680,Z2680⟩,Z3351⟩,⟨⟨(R Z1170 u24 24),(R Z4784 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),Z5582,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R (R Z6747 u64 64) u68 68),Z2820,Z2820⟩,Z3633⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3884,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z4894 u72 72) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z5773,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2995,(R Z7257 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4342,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6036 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7659 u24 24) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1019,Z4600,Z1019,Z1019⟩,⟨Z1975,(R Z5501 u112 112),Z1975,Z1975⟩,⟨Z2745,(R Z6472 u24 24),Z2745,Z2745⟩,Z3422⟩,⟨⟨Z1199,(R Z4804 u72 72),Z1199,Z1199⟩,⟨Z2189,Z5614,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6813 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1299 93),(R Z4828 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5645 u112 112),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2886,(R Z6876 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z270,(R Z4024 u72 72),Z270,Z270⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5325,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2510 113),(R Z5838 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3031,(R Z7362 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z923,Z4418,Z923,Z923⟩,⟨(R Z1844 u44 44),Z5422,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2647,(R Z6180 u74 74),Z2647,Z2647⟩,⟨Z3259,(R Z7765 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z1095,(R Z4673 u112 112),Z1095,Z1095⟩,⟨(R u39 Z2035 39),(R Z5527 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2774,(R Z6600 u64 64),Z2774,Z2774⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4847 u72 72),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2319 109),(R Z5675 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2942,(R Z6980 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z354,Z4262,Z354,Z354⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5346,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z5860,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3050,(R Z7506 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z959,Z4462,Z959,Z959⟩,⟨(R u109 Z1905 109),Z5441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2667,(R Z6260 u75 75),Z2667,Z2667⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1143,(R Z4706 u112 112),Z1143,Z1143⟩,⟨(R (R Z2079 u72 72) u103 103),Z5570,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2793 39),(R Z6688 u64 64),(R u39 Z2793 39),(R u39 Z2793 39)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4875 u72 72),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5700 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2982,(R Z7110 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z476 14),Z4310,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨Z2574,(R Z5980 u68 68),Z2574,Z2574⟩,⟨(R u108 Z3092 108),Z7589,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨(R u49 Z2688 49),Z6412,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3359⟩,⟨⟨Z1177,(R Z4789 u72 72),Z1177,Z1177⟩,⟨Z2144,Z5586,Z2144,Z2144⟩,⟨(R Z2834 u103 103),(R (R Z6766 u68 68) u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3922,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),(R Z4898 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5783,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z2999,(R Z7312 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4351 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),Z5401,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6064,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3198,(R Z7664 u24 24),Z3198,Z3198⟩⟩,⟨⟨(R Z1037 u92 92),Z4606,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u39 Z1984 39),Z5507,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2752,(R Z6488 u24 24),Z2752,Z2752⟩,Z3430⟩,⟨⟨Z1234,(R Z4809 u72 72),Z1234,Z1234⟩,⟨(R Z2210 u44 44),(R Z5620 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2870,(R (R Z6821 u24 24) u68 68),Z2870,Z2870⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4814 u72 72),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u108 Z2220 108),(R Z5633 u112 112),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2875,(R Z6842 u68 68),Z2875,Z2875⟩⟩,⟨⟨Z247,(R Z3994 u72 72),Z247,Z247⟩,⟨(R u93 Z1492 93),(R Z4903 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z5801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3009,(R Z7326 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R Z5409 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3209,(R Z7680 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨(R u39 Z1996 39),Z5514,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2759,Z6552,Z2759,Z2759⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1315,(R Z4834 u72 72),Z1315,Z1315⟩,⟨(R u45 Z2299 45),Z5650,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2891,(R Z6909 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R Z296 u72 72),(R Z4036 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1590 93),Z5333,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z5846 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3037,(R Z7368 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z929,Z4436,Z929,Z929⟩,⟨Z1850,Z5428,Z1850,Z1850⟩,⟨Z2652,(R Z6200 u74 74),Z2652,Z2652⟩,⟨Z3292,Z7789,Z3292,Z3292⟩⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z4688,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u39 Z2040 39),Z5542,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2779,Z6624,Z2779,Z2779⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1362 28),(R (R Z4863 u72 72) u112 112),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5689,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2957,Z7001,Z2957,Z2957⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4278,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1712,Z5353,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z5865 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u28 Z3061 28),Z7541,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z969,Z4476,Z969,Z969⟩,⟨Z1936,Z5448,Z1936,Z1936⟩,⟨Z2673,(R Z6284 u75 75),Z2673,Z2673⟩,Z3327⟩,⟨⟨Z1148,Z4716,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z5575,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2801 39),(R Z6708 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3614⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,⟨(R u32 (R u28 Z1420 28) 32),(R Z4887 u72 72),(R u32 (R u28 Z1420 28) 32),(R u32 (R u28 Z1420 28) 32)⟩,⟨Z2382,Z5706,Z2382,Z2382⟩,⟨Z2988,Z7165,Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4318,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1763,Z5381,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z6008 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7625,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u28 Z998 28),Z4564,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1966,(R Z5494 u112 112),Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3395⟩,⟨⟨Z1186,(R Z4795 u72 72),Z1186,Z1186⟩,⟨(R Z2159 u44 44),(R Z5593 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2839 u103 103),(R Z6800 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1267 29),(R Z4820 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2270 108),(R Z5638 u112 112),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2879,(R Z6850 u68 68),Z2879,Z2879⟩⟩,⟨⟨(R u14 Z258 14),(R Z4002 u72 72),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5317,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2500 49),Z5806,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3017,(R Z7330 u75 75),Z3017,Z3017⟩⟩,⟨⟨Z904,Z4384,Z904,Z904⟩,⟨Z1828,Z5413,Z1828,Z1828⟩,⟨Z2634,(R Z6108 u75 75),Z2634,Z2634⟩,⟨(R Z3234 u64 64),Z7733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4655 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2002 39),Z5518,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2764,(R Z6568 u64 64),Z2764,Z2764⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1323 28),(R Z4839 u72 72),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2306 45),(R Z5667 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u49 Z2902 49),Z6963,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4044 u72 72),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u93 Z1594 93),Z5337,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z5852,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3043,(R Z7390 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z933,Z4448,Z933,Z933⟩,⟨(R u108 Z1858 108),Z5433,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2660,(R Z6220 u74 74),Z2660,Z2660⟩,⟨(R Z3312 u96 96),(R Z7811 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1132,(R Z4696 u112 112),Z1132,Z1132⟩,⟨Z2046,(R Z5554 u112 112),Z2046,Z2046⟩,⟨Z2783,Z6664,Z2783,Z2783⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 Z1370 28),(R Z4867 u72 72),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2332 45),(R Z5693 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2963,(R Z7055 u75 75),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z408 1),(R Z4294 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1736,(R Z5358 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5871,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3080,(R Z7545 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z979,(R Z4494 u112 112),Z979,Z979⟩,⟨Z1945,(R Z5468 u112 112),Z1945,Z1945⟩,⟨Z2677,(R Z6356 u24 24),Z2677,Z2677⟩,Z3335⟩,⟨⟨Z1166,Z4728,Z1166,Z1166⟩,⟨(R u109 Z2115 109),(R Z5579 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,(R Z6734 u68 68),Z2815,Z2815⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R u32 (R u28 Z1431 28) 32),(R Z4891 u72 72),(R u32 (R u28 Z1431 28) 32),(R u32 (R u28 Z1431 28) 32)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5758,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z2992,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4332,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u39 Z1782 39),Z5386,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2589 49),(R Z6024 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7651 u24 24) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1005,Z4584,Z1005,Z1005⟩,⟨Z1972,Z5498,Z1972,Z1972⟩,⟨Z2736,(R Z6456 u24 24),Z2736,Z2736⟩,Z3417⟩,⟨⟨Z1196,(R Z4799 u72 72),Z1196,Z1196⟩,⟨(R u108 Z2174 108),Z5597,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2846,(R Z6809 u68 68),Z2846,Z2846⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1287 93),(R Z4824 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5642,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2883,(R (R Z6862 u64 64) u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u14 Z264 14),(R Z4014 u72 72),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5322 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2507 113),(R Z5810 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3026,(R (R Z7341 u24 24) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z920,(R Z4404 u112 112),Z920,Z920⟩,⟨Z1837,Z5417,Z1837,Z1837⟩,⟨Z2644,Z6148,Z2644,Z2644⟩,⟨Z3254,(R Z7747 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1083 93),Z4666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2032 39),Z5523,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2771,Z6588,Z2771,Z2771⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1351,(R (R Z4844 u72 72) u112 112),Z1351,Z1351⟩,⟨(R u109 Z2315 109),Z5671,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2933 113),(R Z6976 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5342,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5856 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3047,Z7496,Z3047,Z3047⟩⟩,⟨⟨Z953,(R Z4452 u112 112),Z953,Z953⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5438 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2664,(R Z6244 u75 75),Z2664,Z2664⟩,⟨(R (R Z3316 u96 96) u112 112),Z7835,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1139,(R Z4702 u112 112),Z1139,Z1139⟩,⟨Z2050,Z5566,Z2050,Z2050⟩,⟨Z2787,Z6680,Z2787,Z2787⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4872 u72 72),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5697,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2976,Z7087,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),Z4300,(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨Z1751,Z5362,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u108 Z3086 108),(R Z7572 u24 24),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z985,Z4502,Z985,Z985⟩,⟨Z1953,Z5475,Z1953,Z1953⟩,⟨Z2681,Z6392,Z2681,Z2681⟩,Z3352⟩,⟨⟨(R Z1171 u24 24),(R Z4785 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2128 109),Z5583,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,(R (R Z6754 u68 68) u74 74),Z2822,Z2822⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),(R (R Z4895 u72 72) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5779 u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z2996,(R (R Z7271 u64 64) u74 74),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4344,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1811,(R Z5398 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z6040 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7661 u24 24),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1022,(R Z4602 u112 112),Z1022,Z1022⟩,⟨Z1976,(R Z5502 u112 112),Z1976,Z1976⟩,⟨Z2748,(R Z6476 u24 24),Z2748,Z2748⟩,Z3424⟩,⟨⟨Z1200,(R Z4806 u72 72),Z1200,Z1200⟩,⟨Z2205,Z5615,Z2205,Z2205⟩,⟨Z2867,(R (R Z6817 u64 64) u68 68),Z2867,Z2867⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,(R Z4829 u72 72),Z1304,Z1304⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5646 u112 112),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2887,(R (R Z6882 u64 64) u68 68),Z2887,Z2887⟩⟩,⟨⟨Z283,(R Z4028 u72 72),Z283,Z283⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5326,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2511 113),Z5842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3032,(R Z7364 u75 75),Z3032,Z3032⟩⟩,⟨⟨Z924,Z4421,Z924,Z924⟩,⟨Z1845,Z5424,Z1845,Z1845⟩,⟨Z2648,(R Z6184 u74 74),Z2648,Z2648⟩,⟨Z3260,Z7770,Z3260,Z3260⟩⟩,⟨⟨Z1101,(R Z4675 u112 112),Z1101,Z1101⟩,⟨(R u39 Z2036 39),Z5528,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2775,Z6608,Z2775,Z2775⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4848 u72 72),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2320 109),Z5676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2946,(R (R Z6981 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4266,Z357,Z357⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z5861,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3051,(R (R Z7511 u24 24) u64 64),Z3051,Z3051⟩⟩,⟨⟨Z960,Z4464,Z960,Z960⟩,⟨(R u109 Z1906 109),Z5442,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,(R Z6264 u75 75),Z2669,Z2669⟩,⟨Z3320,Z7844,Z3320,Z3320⟩⟩,⟨⟨Z1144,(R Z4707 u112 112),Z1144,Z1144⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5571,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2794,Z6692,Z2794,Z2794⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4883 u72 72),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2360 109),(R Z5701 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2983,(R (R Z7117 u24 24) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z478 14),Z4311,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1759,(R Z5377 u112 112),Z1759,Z1759⟩,⟨Z2575,(R (R Z5984 u24 24) u68 68),Z2575,Z2575⟩,⟨(R u108 Z3095 108),Z7599,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u28 Z991 28),Z4510,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1960,(R Z5489 u112 112),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3361⟩,⟨⟨Z1178,(R Z4790 u72 72),Z1178,Z1178⟩,⟨Z2146,Z5588,Z2146,Z2146⟩,⟨Z2835,(R (R Z6770 u68 68) u75 75),Z2835,Z2835⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3946,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1486 93),(R Z4899 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5786,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3000,(R (R Z7320 u24 24) u75 75),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4352 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6068,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3205,(R Z7665 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z1038 u68 68),Z4608,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u39 Z1987 39),Z5508,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2754,(R (R Z6492 u24 24) u64 64),Z2754,Z2754⟩,Z3451⟩,⟨⟨Z1240,(R Z4810 u72 72),Z1240,Z1240⟩,⟨(R Z2211 u44 44),Z5621,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2871,(R (R Z6823 u24 24) u68 68),Z2871,Z2871⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1254,(R Z4816 u72 72),Z1254,Z1254⟩,⟨(R u108 Z2221 108),Z5635,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2876,(R Z6844 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R u14 Z249 14),(R Z3996 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1493 93),Z5313,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),(R Z5802 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3011,(R Z7327 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z5410 u112 112),Z1822,Z1822⟩,⟨Z2626,Z6088,Z2626,Z2626⟩,⟨Z3211,(R (R Z7681 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1044 29),Z4650,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1998 39),Z5515,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2760,Z6556,Z2760,Z2760⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,(R Z4835 u72 72),Z1317,Z1317⟩,⟨(R u45 Z2300 45),Z5651,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2892,(R Z6947 u24 24),Z2892,Z2892⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4038 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5334,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),Z5847,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3038,(R (R Z7369 u64 64) u75 75),Z3038,Z3038⟩⟩,⟨⟨Z930,Z4442,Z930,Z930⟩,⟨(R u108 Z1852 108),Z5429,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2653,(R Z6204 u74 74),Z2653,Z2653⟩,⟨Z3295,Z7804,Z3295,Z3295⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z4692,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2041,(R Z5546 u112 112),Z2041,Z2041⟩,⟨Z2780,(R Z6628 u64 64),Z2780,Z2780⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3842,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u28 Z1364 28),(R Z4864 u72 72),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2329,Z5690,Z2329,Z2329⟩,⟨Z2958,Z7013,Z2958,Z2958⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4280,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1723,Z5354,Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R Z5866 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u28 Z3067 28),Z7542,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z970,Z4486,Z970,Z970⟩,⟨Z1937,(R Z5449 u112 112),Z1937,Z1937⟩,⟨Z2674,(R Z6288 u75 75),Z2674,Z2674⟩,Z3328⟩,⟨⟨Z1160,Z4722,Z1160,Z1160⟩,⟨(R u45 Z2090 45),Z5576,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2803 39),(R Z6712 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3615⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R u28 Z1422 28),(R Z4888 u72 72),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2383 45),Z5707,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2989,(R Z7207 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z4320,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6012 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7643 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,Z4568,Z999,Z999⟩,⟨Z1967,Z5495,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6440,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3399⟩,⟨⟨Z1190,(R Z4796 u72 72),Z1190,Z1190⟩,⟨(R u108 Z2164 108),Z5594,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2840,(R Z6801 u68 68),Z2840,Z2840⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1278,(R (R Z4821 u72 72) u112 112),Z1278,Z1278⟩,⟨(R u108 Z2271 108),Z5639,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2880,(R (R Z6855 u64 64) u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u14 Z261 14),(R Z4004 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1531 93),Z5318,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R Z5807 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3018,(R (R Z7333 u24 24) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z906,Z4386,Z906,Z906⟩,⟨Z1830,Z5414,Z1830,Z1830⟩,⟨Z2638,Z6120,Z2638,Z2638⟩,⟨(R Z3235 u64 64),Z7735,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4656 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2003 39),Z5519,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2768,Z6572,Z2768,Z2768⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R Z4840 u72 72),Z1327,Z1327⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5668,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u113 Z2921 113),(R Z6972 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z306,(R Z4046 u72 72),Z306,Z306⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5338,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2521 113),(R Z5853 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3044,(R Z7489 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z934,(R Z4449 u112 112),Z934,Z934⟩,⟨(R u108 Z1861 108),Z5434,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2661,(R Z6224 u74 74),Z2661,Z2661⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7814 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1133,(R Z4698 u112 112),Z1133,Z1133⟩,⟨Z2047,Z5555,Z2047,Z2047⟩,⟨Z2784,Z6668,Z2784,Z2784⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R Z4869 u72 72),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5694,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2965,(R Z7058 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4295 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1737,Z5359,Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z5872,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u108 Z3081 108),Z7552,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z980,(R Z4495 u112 112),Z980,Z980⟩,⟨Z1946,Z5469,Z1946,Z1946⟩,⟨Z2678,Z6364,Z2678,Z2678⟩,Z3337⟩,⟨⟨Z1167,Z4730,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z5580 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,(R (R Z6736 u24 24) u68 68),Z2817,Z2817⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z4892 u72 72),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u45 Z2394 45),Z5759,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2993,(R Z7248 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4334,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u39 Z1783 39),Z5387,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2590 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3158,(R Z7652 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u28 Z1009 28),Z4588,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1973,(R Z5499 u112 112),Z1973,Z1973⟩,⟨Z2742,(R Z6460 u24 24),Z2742,Z2742⟩,Z3418⟩,⟨⟨Z1197,(R Z4800 u72 72),Z1197,Z1197⟩,⟨(R u108 Z2176 108),Z5611,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2852,(R Z6810 u68 68),Z2852,Z2852⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1292 93),(R Z4825 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5643 u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2884,(R Z6869 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R u14 Z265 14),(R Z4016 u72 72),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1553,Z5323,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z5813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3029,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3029,Z3029⟩⟩,⟨⟨Z921,Z4410,Z921,Z921⟩,⟨(R Z1839 u44 44),Z5418,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2645,Z6152,Z2645,Z2645⟩,⟨Z3255,(R Z7758 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u93 Z1088 93),Z4668,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2033 39),Z5525,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2772,Z6592,Z2772,Z2772⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4845 u72 72),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u113 Z2934 113),(R Z6977 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4258,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5343,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z5857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3048,(R Z7500 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z954,Z4457,Z954,Z954⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5439,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2665,(R (R Z6248 u24 24) u75 75),Z2665,Z2665⟩,⟨Z3317,(R Z7839 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1140,(R Z4703 u112 112),Z1140,Z1140⟩,⟨Z2068,(R Z5567 u112 112),Z2068,Z2068⟩,⟨Z2789,Z6683,Z2789,Z2789⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1408 u92 92),(R Z4873 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2337 45),(R Z5698 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2978,Z7089,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z465 14),Z4304,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1752,Z5373,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3089,(R Z7576 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z986,Z4504,Z986,Z986⟩,⟨Z1954,(R Z5476 u112 112),Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z6400 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3355⟩,⟨⟨(R Z1172 u24 24),(R Z4786 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z5584,Z2133,Z2133⟩,⟨Z2828,(R (R Z6755 u68 68) u74 74),Z2828,Z2828⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3914,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R Z4896 u72 72) u112 112),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5780 u112 112),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z2997,(R Z7285 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4348,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1812 u103 103),Z5399,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6052,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7662 u24 24),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1028,(R Z4603 u112 112),Z1028,Z1028⟩,⟨(R u39 Z1980 39),Z5503,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2749,(R Z6480 u24 24),Z2749,Z2749⟩,Z3427⟩,⟨⟨Z1228,(R Z4807 u72 72),Z1228,Z1228⟩,⟨Z2208,Z5616,Z2208,Z2208⟩,⟨Z2868,(R (R Z6819 u24 24) u68 68),Z2868,Z2868⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,(R Z4831 u72 72),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5647,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2888,(R Z6889 u24 24),Z2888,Z2888⟩⟩,⟨⟨Z292,(R (R Z4030 u72 72) u112 112),Z292,Z292⟩,⟨(R u29 Z1564 29),Z5328,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z5843 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3033,(R Z7365 u75 75),Z3033,Z3033⟩⟩,⟨⟨Z925,Z4422,Z925,Z925⟩,⟨(R u108 Z1846 108),Z5425,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,(R (R Z6187 u24 24) u74 74),Z2649,Z2649⟩,⟨Z3261,Z7774,Z3261,Z3261⟩⟩,⟨⟨Z1114,(R Z4676 u112 112),Z1114,Z1114⟩,⟨(R u39 Z2037 39),Z5529,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2776,Z6612,Z2776,Z2776⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1358 u74 74),(R Z4859 u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2322 109),Z5677,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2947,Z6993,Z2947,Z2947⟩⟩,⟨⟨Z360,Z4273,Z360,Z360⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5348,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z5862,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3052,Z7523,Z3052,Z3052⟩⟩,⟨⟨Z962,Z4465,Z962,Z962⟩,⟨(R Z1920 u103 103),Z5444,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2670,(R Z6272 u75 75),Z2670,Z2670⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩,⟨⟨Z1145,(R Z4708 u112 112),Z1145,Z1145⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5572 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u39 Z2795 39),Z6696,(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3873,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1412 u75 75),(R (R Z4884 u72 72) u112 112),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2361 109),Z5702,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2984,(R Z7136 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4312,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1760,Z5378,Z1760,Z1760⟩,⟨(R u49 Z2576 49),(R Z5992 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3100 u92 92),Z7606,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z992,Z4512,Z992,Z992⟩,⟨Z1961,Z5490,Z1961,Z1961⟩,⟨(R u113 Z2713 113),Z6420,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3373⟩,⟨⟨Z1180,(R Z4792 u72 72),Z1180,Z1180⟩,⟨Z2156,Z5589,Z2156,Z2156⟩,⟨(R Z2836 u103 103),(R Z6793 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3986 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R Z4900 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5788,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3002,(R Z7322 u75 75),Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4360,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),(R Z5403 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6071,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3206,(R (R Z7666 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4612,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u39 Z1989 39),Z5509,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2755,Z6536,Z2755,Z2755⟩,Z3452⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R Z4811 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2212 u44 44),Z5622,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2872,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2872,Z2872⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3741,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1255 29),(R Z4817 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2223 108),Z5636,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2877,(R (R Z6847 u64 64) u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z255 14),(R Z3998 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1495 93),Z5314,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z5803,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3012,(R Z7328 u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4372,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,(R Z5411 u112 112),Z1824,Z1824⟩,⟨Z2628,Z6092,Z2628,Z2628⟩,⟨(R Z3232 u64 64),(R (R Z7684 u24 24) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4653 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1999 39),(R Z5516 u112 112),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2762,Z6560,Z2762,Z2762⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1321 28),(R Z4836 u72 72),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2302 45),Z5652,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2893,Z6951,Z2893,Z2893⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4040 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1592 93),(R Z5335 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z5850,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3041,(R (R Z7376 u64 64) u75 75),Z3041,Z3041⟩⟩,⟨⟨Z931,Z4444,Z931,Z931⟩,⟨(R u108 Z1855 108),Z5430,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2654,(R Z6212 u74 74),Z2654,Z2654⟩,⟨Z3301,(R Z7807 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z1122,(R Z4694 u112 112),Z1122,Z1122⟩,⟨Z2044,Z5548,Z2044,Z2044⟩,⟨Z2781,Z6656,Z2781,Z2781⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3845,Z88,Z88⟩,⟨(R u28 Z1368 28),(R Z4865 u72 72),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2330 45),Z5691,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2959,(R Z7015 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4288,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1730,Z5356,Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z5867 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7543,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z971,Z4488,Z971,Z971⟩,⟨Z1940,Z5451,Z1940,Z1940⟩,⟨Z2675,(R (R Z6292 u64 64) u75 75),Z2675,Z2675⟩,Z3331⟩,⟨⟨Z1161,Z4724,Z1161,Z1161⟩,⟨Z2107,(R Z5577 u112 112),Z2107,Z2107⟩,⟨(R u39 Z2807 39),(R (R Z6719 u24 24) u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3617⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u32 (R u28 Z1424 28) 32),(R (R Z4889 u72 72) u112 112),(R u32 (R u28 Z1424 28) 32),(R u32 (R u28 Z1424 28) 32)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5756 u112 112),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z2990,(R (R Z7230 u24 24) u74 74),Z2990,Z2990⟩⟩,⟨⟨(R Z536 u12 12),Z4322,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u39 Z1770 39),Z5384,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),(R Z6016 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7644 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4572 u112 112),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1969,Z5496,Z1969,Z1969⟩,⟨Z2731,Z6444,Z2731,Z2731⟩,Z3412⟩,⟨⟨Z1193,(R Z4797 u72 72),Z1193,Z1193⟩,⟨(R u108 Z2165 108),Z5595,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2841,(R (R Z6805 u64 64) u68 68),Z2841,Z2841⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1281 93),(R Z4822 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5640,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2881,(R Z6857 u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u14 Z262 14),(R Z4010 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1533 93),Z5320,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R Z5808 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3019,(R (R Z7334 u24 24) u75 75),Z3019,Z3019⟩⟩,⟨⟨Z907,Z4396,Z907,Z907⟩,⟨Z1831,Z5415,Z1831,Z1831⟩,⟨Z2640,(R Z6124 u24 24),Z2640,Z2640⟩,⟨Z3237,(R Z7740 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1077 93),Z4660,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z5520,Z2030,Z2030⟩,⟨Z2769,Z6580,Z2769,Z2769⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1332 u30 30),(R Z4842 u72 72),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2313 109),Z5669,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2927 113),(R Z6973 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4048 u72 72),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),Z5339,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨Z2522,(R Z5854 u112 112),Z2522,Z2522⟩,⟨Z3045,Z7493,Z3045,Z3045⟩⟩,⟨⟨Z936,(R Z4450 u112 112),Z936,Z936⟩,⟨(R Z1867 u68 68),Z5436,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2662,(R Z6228 u74 74),Z2662,Z2662⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7816 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1134,(R Z4699 u112 112),Z1134,Z1134⟩,⟨Z2048,Z5556,Z2048,Z2048⟩,⟨Z2785,(R Z6672 u64 64),Z2785,Z2785⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z4870 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2334 45),Z5695,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2970,(R Z7059 u75 75),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z415 1),(R Z4296 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1749,Z5360,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5956 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3083,Z7559,Z3083,Z3083⟩⟩,⟨⟨Z983,(R Z4496 u112 112),Z983,Z983⟩,⟨Z1948,Z5470,Z1948,Z1948⟩,⟨Z2679,Z6379,Z2679,Z2679⟩,Z3339⟩,⟨⟨(R Z1169 u24 24),Z4732,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),Z5581,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,(R Z6742 u68 68),Z2818,Z2818⟩,Z3632⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3882,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1474 29),(R Z4893 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5760,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2994,(R Z7249 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4336,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u39 Z1784 39),Z5388,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2591 49),Z6032,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3179 u64 64),(R Z7654 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1016,Z4596,Z1016,Z1016⟩,⟨Z1974,(R Z5500 u112 112),Z1974,Z1974⟩,⟨Z2743,(R Z6464 u24 24),Z2743,Z2743⟩,Z3420⟩,⟨⟨Z1198,(R Z4803 u72 72),Z1198,Z1198⟩,⟨(R Z2187 u74 74),(R Z5612 u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6812 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1293 93),(R Z4826 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2282 108),(R Z5644 u112 112),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2885,(R (R Z6873 u64 64) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u14 Z267 14),(R Z4022 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5324,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2509 113),Z5815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3030,(R Z7353 u75 75),Z3030,Z3030⟩⟩,⟨⟨Z922,Z4414,Z922,Z922⟩,⟨(R Z1840 u44 44),Z5419,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2646,(R (R Z6172 u74 74) u75 75),Z2646,Z2646⟩,⟨Z3258,Z7761,Z3258,Z3258⟩⟩,⟨⟨Z1091,Z4672,Z1091,Z1091⟩,⟨(R u39 Z2034 39),Z5526,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2773,Z6596,Z2773,Z2773⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1355 u92 92),(R Z4846 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2939 113),(R Z6978 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4260,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5345,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z5859,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3049,(R Z7504 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z957,Z4458,Z957,Z957⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5440,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2666,(R Z6256 u75 75),Z2666,Z2666⟩,⟨Z3318,(R Z7841 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1142,(R Z4704 u112 112),Z1142,Z1142⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5569,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2791,Z6684,Z2791,Z2791⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4874 u72 72),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5699 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2979,(R Z7109 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z466 14),Z4306,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1755,Z5375,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z5976 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u108 Z3090 108),(R (R Z7577 u24 24) u64 64),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z988,Z4506,Z988,Z988⟩,⟨Z1956,Z5478,Z1956,Z1956⟩,⟨(R u49 Z2687 49),(R Z6404 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3357⟩,⟨⟨(R Z1173 u24 24),(R Z4787 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,Z5585,Z2136,Z2136⟩,⟨Z2831,(R (R Z6756 u68 68) u74 74),Z2831,Z2831⟩,Z3639⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3918,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1484 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5782 u112 112),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z2998,(R Z7311 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u79 (R (R Z776 u75 75) u77 77) 79),(R Z4350 u112 112),(R u79 (R (R Z776 u75 75) u77 77) 79),(R u79 (R (R Z776 u75 75) u77 77) 79)⟩,⟨(R Z1813 u103 103),Z5400,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6056 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3195,(R Z7663 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4604 u112 112),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u39 Z1983 39),Z5505,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2750,(R Z6484 u24 24),Z2750,Z2750⟩,Z3428⟩,⟨⟨Z1231,(R (R Z4808 u72 72) u112 112),Z1231,Z1231⟩,⟨Z2209,Z5619,Z2209,Z2209⟩,⟨Z2869,(R (R Z6820 u24 24) u68 68),Z2869,Z2869⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1309 28),(R Z4832 u72 72),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R (R u108 Z2289 108) u112 112),Z5648,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z2889,(R (R Z6905 u24 24) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4031 u72 72) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1566 29),Z5330,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z5844 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3034,(R Z7366 u75 75),Z3034,Z3034⟩⟩,⟨⟨Z926,Z4432,Z926,Z926⟩,⟨Z1847,(R Z5426 u112 112),Z1847,Z1847⟩,⟨Z2650,(R (R Z6188 u24 24) u74 74),Z2650,Z2650⟩,⟨Z3263,(R Z7775 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z1116 u24 24) u30 30),Z4680,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u39 Z2038 39),Z5530,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2777,Z6616,Z2777,Z2777⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4861 u72 72),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2323 109),Z5679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2952,Z6995,Z2952,Z2952⟩⟩,⟨⟨Z366,Z4276,Z366,Z366⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5863 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3054,Z7531,Z3054,Z3054⟩⟩,⟨⟨Z967,Z4466,Z967,Z967⟩,⟨Z1924,Z5445,Z1924,Z1924⟩,⟨Z2671,(R Z6276 u75 75),Z2671,Z2671⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1146,Z4712,Z1146,Z1146⟩,⟨(R (R Z2082 u72 72) u112 112),Z5573,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2796,(R Z6700 u64 64),Z2796,Z2796⟩,Z3596⟩⟩,⟨⟨⟨Z147,Z3874,Z147,Z147⟩,⟨(R u32 (R u28 Z1414 28) 32),(R Z4885 u72 72),(R u32 (R u28 Z1414 28) 32),(R u32 (R u28 Z1414 28) 32)⟩,⟨(R u109 Z2363 109),Z5703,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2985,(R Z7151 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z532,Z4314,Z532,Z532⟩,⟨Z1761,Z5379,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z5996 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3105,(R Z7611 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z993,Z4554,Z993,Z993⟩,⟨Z1962,Z5491,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3392⟩,⟨⟨Z1181,(R Z4793 u72 72),Z1181,Z1181⟩,⟨(R Z2157 u44 44),Z5591,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2837 u103 103),(R (R Z6794 u24 24) u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3990 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),(R Z4901 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5797 u112 112),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3005,(R Z7323 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5405,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6072,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3207,(R Z7676 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4616,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u39 Z1993 39),Z5511,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2757,Z6540,Z2757,Z2757⟩,Z3454⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z4812 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u108 Z2217 108),Z5623,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2873,(R Z6839 u68 68),Z2873,Z2873⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36486 ok36486)
