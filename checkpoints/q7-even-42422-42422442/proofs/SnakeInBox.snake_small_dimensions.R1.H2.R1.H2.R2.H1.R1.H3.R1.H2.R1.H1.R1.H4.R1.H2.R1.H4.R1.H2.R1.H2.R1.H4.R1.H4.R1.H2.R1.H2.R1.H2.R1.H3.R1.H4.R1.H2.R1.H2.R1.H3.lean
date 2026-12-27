import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s35166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 7674593222366639472676) (lf 57349)) (node (lf 999886538786652302) (lf 963869282075697204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1153011673150554139) (lf 2056403) (lf 2056403))) (node (node (lf 10268778629) (lf 3375405) (lf 9445831940813982957616) (lf 10268778629)) (node (lf 11879637129) (lf 7379400274593406222360) (lf 11879637129) (lf 11879637129)) (node (lf 869299194305118384) (lf 7822284278442500816950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1153029265336860699) (lf 1990819) (lf 1990819))) (node (node (lf 663561) (lf 3309923) (lf 663561) (lf 663561)) (node (lf 61026184060971) (lf 1080981568514342936) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 138005084799003) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 7674674271766769500168) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1130504671069667342) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 7231862345302922264590) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1335435) (lf 141303419248833) (lf 8560172045895129923620) (lf 1335435)) (node (lf 6509797401) (lf 918839882200670272) (lf 6509797401) (lf 6509797401)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1153012772662198299) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167489029) (lf 3506487) (lf 9445669822222513602628) (lf 5167489029)) (node (lf 1044936280432230564) (lf 7084324427007554584600) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 1080987068085829686) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1130537662458789992) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 7527046286976412385308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 1130504670667014152) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538450182190) (lf 9445804897225986129928) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1677910037) (lf 1144000075715338268) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 7527136360068471586846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 747682760227078164) (lf 134705007206549) (lf 134705007206549)) (node (lf 13798732086116386390070) (lf 8781532962685419290638) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 7231916401692590342182) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 1008916278633300040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864795044384964764) (lf 1080976072432517166) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967038111) (lf 1130534360165761072) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 9076861061328427384936) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 1892567) (lf 8265105220901695832128) (lf 1892567) (lf 1892567)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 7379517370382741323804) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 698136016963354636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410057) (lf 1008893184392585246) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 1144046257351671838) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650839) (lf 1130538756333289492) (lf 16577650839) (lf 16577650839)) (node (lf 16577896681) (lf 8707655917696434176020) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9076626843361478115376) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 131955623100483) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 1130534360702631992) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 122893) (lf 3408215) (lf 122893) (lf 122893)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 9371900864724097204300) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 6789077433839769534472) (lf 16175145189) (lf 16175145189))) (node (node (lf 47830836371463) (lf 819738699561877528) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638579237) (lf 7896125283639350624284) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 1062934733606715404) (lf 6510223437) (lf 6510223437)) (node (lf 141303419117745) (lf 8560226075896518934540) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 131952939393068) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 1080963977670213676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054011318296) (lf 1153059503383511062) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2056435) (lf 9445471638550141501462) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548869) (lf 8658083905) (lf 7231916400593078714404) (lf 548869)) (node (lf 2080612377) (lf 131953475477556) (lf 2080612377) (lf 2080612377)) (node (lf 2056381) (lf 1080981569856520236) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130500274633703462) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803497552822404) (lf 3522861) (lf 9445615772429915291704) (lf 900803497552822404)) (node (lf 15637733513) (lf 8264843990133075312664) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231119024) (lf 9371810780636921724982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 1062963871671484496) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 61026049810471) (lf 6420178592157042720796) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 698136016694919176) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 819744752848519196) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 1130517865209397262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13724904574675183108148) (lf 9076536752677232869390) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3285391) (lf 8560226089090658467876) (lf 872488965)) (node (lf 532505) (lf 963875884313002048) (lf 532505) (lf 532505)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 828759098861748272) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3309881) (lf 9076861041537218084932) (lf 42334217805837)) (node (lf 1044936280432214152) (lf 7895981166252251250712) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 7896107289032050409536) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3277175) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959233624260750) (lf 6641611578635998052380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130517864806744072) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194347) (lf 7231763265011608305676) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759301641) (lf 810737553727979550) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 1080969474288910366) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 1130504671472320532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783987) (lf 9076861011850404134926) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 9445525690541763067942) (lf 13221601413)) (node (lf 11611185285) (lf 1144024264971190339) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 8265105211006091182126) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1130538758212337712) (lf 1843297) (lf 1843297))) (node (node (lf 3154239499) (lf 3408201) (lf 3154239499) (lf 3154239499)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 9371954901322555981888) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 7527136358968959959068) (lf 16174817457) (lf 16174817457)) (node (lf 1827025) (lf 1130493675819008012) (lf 1827025) (lf 1827025)) (node (lf 132507192107241) (lf 6789194529629104635916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 1144001175226966046) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405158271937331224) (lf 7895990184446622285868) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167513) (lf 1130494776001740822) (lf 5839167513) (lf 5839167513)) (node (lf 16577798329) (lf 9445561709443177447444) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 8707746005082144538672) (lf 10134610055)) (node (lf 12282355879) (lf 131955757965398) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 1153059505665212472) (lf 827427) (lf 827427))) (node (node (lf 3288457225) (lf 3277145) (lf 3288457225) (lf 3288457225)) (node (lf 103915728511117) (lf 7822320290746845429784) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012041) (lf 9371954907919625748556) (lf 15638012041) (lf 15638012041)) (node (lf 16175145161) (lf 6493992579054663139336) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517438318590189256710) (lf 900803493190197272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987412517) (lf 1080980469271134236) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 1107970729880502284) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107209818288) (lf 9445777877827245113356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103914386137229) (lf 819750794189783086) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 7896071249239915102252) (lf 12416622745) (lf 12416622745)) (node (lf 614427) (lf 1130504672546062372) (lf 614427) (lf 614427)) (node (lf 1711438234930348092) (lf 9076590800270807924758) (lf 1711438234930348092) (lf 1711438234930348092))))) (node (node (node (node (lf 1106053) (lf 17249067233) (lf 8781442902787499622436) (lf 1106053)) (node (lf 253977) (lf 900819985864613942) (lf 253977) (lf 253977)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 1130517866820010022) (lf 761941) (lf 761941))) (node (node (lf 11476770955) (lf 3244337) (lf 9076861034940148318264) (lf 11476770955)) (node (lf 12416491657) (lf 7084261376612771282968) (lf 12416491657) (lf 12416491657)) (node (lf 680003) (lf 8265042165009354391606) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130537660848177232) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 7822131141761518780444) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 1130485978969063432) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 8707800026287440527368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900690) (lf 900805692213452828) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 1071941932995690510) (lf 7852433429) (lf 7852433429)) (node (lf 16443547829) (lf 7231916388498450808846) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 9076734923155465437220) (lf 1409392645)) (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 499757) (lf 8265006131814288850990) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 936845484885409819) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3506491) (lf 9003056057440805912656) (lf 95118293049477)) (node (lf 7181033515) (lf 6641611576436974796824) (lf 7181033515) (lf 7181033515)) (node (lf 954875284611965060) (lf 7822338327135587500096) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477615) (lf 7895990175650529263644) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 1130533257969762312) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 5534689831825006821388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825410069) (lf 864777994370547742) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 8265060166213724373022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7674521155976508391444) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 8707908129171172032550) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1008918473160097859) (lf 15369281669) (lf 15369281669)) (node (lf 8523341879) (lf 1144046258425413678) (lf 8523341879) (lf 8523341879)) (node (lf 1056865) (lf 1130511270958104632) (lf 1056865) (lf 1056865))) (node (node (lf 10671480971) (lf 3490125) (lf 10671480971) (lf 10671480971)) (node (lf 90671650296583557193433100) (lf 7379517368183718068248) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899512329) (lf 8265096218100487585864) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 8707502788712033533960) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 109962102112323) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1080969474154692636) (lf 12282405043) (lf 12282405043)) (node (lf 1663119) (lf 1130500272888872972) (lf 1663119) (lf 1663119)) (node (lf 141303419363505) (lf 9445525676248111906828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 7527082324569524437036) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1130511268676403222) (lf 6510256201) (lf 6510256201)) (node (lf 17248886969) (lf 8707908119275567382548) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1237127) (lf 3309861) (lf 9445615768031868780592) (lf 1237127)) (node (lf 100617059360903) (lf 131956428505155) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 1080980470881746996) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581))) (node (node (lf 5436219407) (lf 3391835) (lf 5436219407) (lf 5436219407)) (node (lf 6936768500368374268044) (lf 7896125281440327368728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 1144046260975550548) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 9445471630853560107016) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301523) (lf 963853888912908312) (lf 87421443301523) (lf 87421443301523)) (node (lf 64325255864341) (lf 9371954881531346681884) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 698139315632504846) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 6493920524759159963662) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873428) (lf 131953073610798) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515673) (lf 7527172396562072010796) (lf 1515673) (lf 1515673)) (node (lf 1810635) (lf 1130517866685792292) (lf 1810635) (lf 1810635)) (node (lf 70927023792239) (lf 9445615753738217619478) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 7674674287159932289060) (lf 1138823)) (node (lf 794655) (lf 131953609695286) (lf 794655) (lf 794655)) (node (lf 1400987) (lf 1080962878292787246) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 1071947981182058534) (lf 761885) (lf 761885))) (node (node (lf 7453250302387237781643) (lf 3522869) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 15637881009) (lf 7895918115857467949080) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943860034904130) (lf 8265096208204882935862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1153059507275825232) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 1130494775062216712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9445777875628221857800) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 65424633258023) (lf 7379517371482252951582) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1153006726288506894) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260759) (lf 7231952417295469838350) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 9076843009546522525732) (lf 4630683653)) (node (lf 1400995) (lf 1144019866924638272) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 8265042160611307880494) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1130531061630828592) (lf 17114603743) (lf 17114603743))) (node (node (lf 774704907278172292) (lf 3408193) (lf 9445795929609149972560) (lf 774704907278172292)) (node (lf 11745452171) (lf 7822203197156533583896) (lf 11745452171) (lf 11745452171)) (node (lf 1761481) (lf 9371864829330008408128) (lf 1761481) (lf 1761481)) (node (lf 7986864231) (lf 1153055655428358260) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 7527082315773431414812) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 1130537656016338952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 9002677717688710758412) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825410069) (lf 918821190502998046) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 8265105202209998159902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 1130533258775068692) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 7674584206371291693076) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 7674674293757002055728) (lf 2617319431)) (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 1080963978207084596) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1044936275599491099) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11745222791) (lf 3375445) (lf 11745222791) (lf 11745222791)) (node (lf 90673421238059478307602444) (lf 7379562404179991855128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 1080987069293789256) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266056) (lf 6789068426640514777096) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 30238650343447) (lf 711652308504789016) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308953267) (lf 8265042150715703230492) (lf 16308953267) (lf 16308953267)) (node (lf 1958031) (lf 1130511268005314572) (lf 1958031) (lf 1958031)) (node (lf 141303419347153) (lf 7674728317161321299980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 253979) (lf 954857684640227372) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634376) (lf 1130534358420930582) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 135256306679992) (lf 6493992586751244533782) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9740205143286557491204) (lf 3227943) (lf 8707908134668730171440) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 139654083887171) (lf 12416508069) (lf 12416508069)) (node (lf 96718788228421268288241712) (lf 9371954894725486215220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351))) (node (node (lf 401421) (lf 3318163) (lf 401421) (lf 401421)) (node (lf 8707709974640019669132) (lf 8265096191712208519192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1144046261780856928) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 100615985504407) (lf 131951596429336) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 7822194193255813709854) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898653896) (lf 747682759824424974) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880275) (lf 9445408583757311688718) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563215) (lf 864790088998453300) (lf 2080563215) (lf 2080563215)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 9076861016248450646038) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 90117)) (node (lf 999903581552459926) (lf 1008905283517022260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 1080980470344876076) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1153011674963247140) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3391789) (lf 9445840948013237714992) (lf 110511187370117)) (node (lf 15637815463) (lf 7526974227183351070744) (lf 15637815463) (lf 15637815463)) (node (lf 9445602264933595545776) (lf 7896071254737473241142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1089999768121016482) (lf 1153059506470518852) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 5436219401) (lf 3342691) (lf 5436219401) (lf 5436219401)) (node (lf 26941189316623) (lf 1080987066072563736) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 138005219033115) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 8707691939896383438856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 774704902311346204) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 7084333437505344225310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 882790748645785614) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 7674584203072756809742) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1335443) (lf 1157564758318907584) (lf 8781532974780047196196) (lf 1335443)) (node (lf 532509) (lf 954868685058244672) (lf 532509) (lf 532509)) (node (lf 4362575925) (lf 7896026214343152943150) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1153012774474874918) (lf 14832803997) (lf 14832803997))) (node (node (lf 3020136461) (lf 3178809) (lf 8707908145663846449220) (lf 3020136461)) (node (lf 1044931881714614408) (lf 7379472332187444281368) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465157) (lf 3162487) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781442908838841073806) (lf 7895981168451274506268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 882790748243132424) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627318318) (lf 9445831918823750402056) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1677910025) (lf 774708756708950046) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386258998) (lf 9445615749340171108366) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 8560081975002093977638) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 1008916274136809539) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 8265096203806836424750) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1098975076504469552) (lf 2089183) (lf 2089183))) (node (node (lf 918828892453707908) (lf 3227973) (lf 9445831971600308535400) (lf 918828892453707908)) (node (lf 26941055131685) (lf 7379508360984463310872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761415) (lf 1080981571198697536) (lf 1761415) (lf 1761415)) (node (lf 1908967) (lf 5534653800828964536328) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 3359103) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460909) (lf 8264961085922410414108) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 698139315498287116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 9445471633052583362572) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 131952335372318) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 6641611587432091074604) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951382) (lf 1153006726691160084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896633) (lf 9445525680646158417940) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 9445561724836340236336) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1144030862041055299) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 1080969475765305396) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130537659237564472) (lf 843877) (lf 843877))) (node (node (lf 3288457229) (lf 3490135) (lf 3288457229) (lf 3288457229)) (node (lf 103915728511141) (lf 1080969473886257176) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 8265105227498765598796) (lf 13490495625) (lf 13490495625)) (node (lf 1908965) (lf 7674521149379438624776) (lf 1908965) (lf 1908965))) (node (node (lf 47832447049751) (lf 864780748853870616) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579221) (lf 8265060165114212745244) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 1130533258238197772) (lf 6510223433) (lf 6510223433)) (node (lf 9445818464107210014928) (lf 8707800028486463782924) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286173) (lf 131952938606636) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 7379562415175108132908) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1130494776941264932) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 6494001593950499291158) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155655) (lf 70927023611969) (lf 7674638258362913259556) (lf 155655)) (node (lf 253981) (lf 1144013269854871604) (lf 253981) (lf 253981)) (node (lf 1564851) (lf 1080987067414741036) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3359023) (lf 8707800052675719594040) (lf 1138699)) (node (lf 12416589989) (lf 1080949682676662296) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620096901296) (lf 7527172402059630149686) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 1130533262801600592) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 3260777) (lf 1543675923) (lf 1543675923)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 1130481580922486792) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 8707745983091911983112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 864780749122306076) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1130531059349127182) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 9445471634152094990350) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 794649) (lf 963875879145463872) (lf 794649) (lf 794649)) (node (lf 4094074909) (lf 7379562416274619760686) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130504673351368752) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049483) (lf 3359035) (lf 9445804930211334963268) (lf 95118293049483)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 8265042170506912530496) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3309943) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 6715398554930970476572) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1044920334828765192) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 8559928838321111941132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1677910025) (lf 810734798842003486) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 9371810767442782191646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 882786895388696596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 9445831922122285285390) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 9445561719338782097446) (lf 11074183301)) (node (lf 15369347237) (lf 954875276826345539) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 1080981569990737966) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 1153018270220419099) (lf 794719) (lf 794719))) (node (node (lf 3154370575) (lf 3375437) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416805) (lf 1080962876816392216) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 1144046259633373248) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023655) (lf 8707493781512778776584) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080969475564880044) (lf 7822284264148849655836) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1958097) (lf 747682759690207244) (lf 1958097) (lf 1958097)) (node (lf 141303419363565) (lf 7231916387398939181068) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828746454143238280) (lf 783720904101576748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405158271937314840) (lf 8264925065921484406828) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510272585) (lf 792718756635082774) (lf 6510272585) (lf 6510272585)) (node (lf 17248985321) (lf 7674728321559367811092) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 8781532981377116962864) (lf 11208351879)) (node (lf 11745419399) (lf 131955757334595) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 8265060178308352278580) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 936856480001851419) (lf 942183) (lf 942183))) (node (node (lf 5435940873) (lf 3293529) (lf 5435940873) (lf 5435940873)) (node (lf 130304007577741) (lf 8265042148516679974936) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 8265105231896812109908) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908937) (lf 7231862342004387381256) (lf 1908937) (lf 1908937))) (node (node (lf 84023517546408279848181778) (lf 918817891968114712) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 64324987412501) (lf 8265105201110486532124) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 1130538755796418572) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 9076861010750892507148) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 121506572181645) (lf 864786796906020910) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 8265006130714777223212) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287955020955674) (lf 882795697320525860) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711438234393477180) (lf 9445525681745670045718) (lf 1711438234393477180) (lf 1711438234393477180))))) (node (node (node (node (lf 1138821) (lf 17249067201) (lf 9002803831672416895012) (lf 1138821)) (node (lf 4362330137) (lf 1008906383028650038) (lf 4362330137) (lf 4362330137)) (node (lf 1466539) (lf 7379508373079091216430) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3375413) (lf 9445795916415010439224) (lf 13624254603)) (node (lf 15637880997) (lf 7379409281792660979736) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 1080973873946099766) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130538760359821392) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 9002947931467330224136) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026202252887867526) (lf 918820090991370268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 8560081961807954444302) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 9445669804630327558180) (lf 2483134469)) (node (lf 319523) (lf 131954281570368) (lf 319523) (lf 319523)) (node (lf 499741) (lf 1080969475362652206) (lf 499741) (lf 499741)) (node (lf 8523603999) (lf 936845489918836784) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093893) (lf 3522875) (lf 9076843033735778336848) (lf 112710479093893)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878649892996) (lf 7896125303430559924288) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 1153059509289091182) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 1071941932593037320) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 6493920523659648335884) (lf 17114734831) (lf 17114734831))) (node (node (lf 204821) (lf 900809546275553310) (lf 204821) (lf 204821)) (node (lf 9076653869361651925142) (lf 1080976071358775326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 1044920335634071572) (lf 7986667543) (lf 7986667543)) (node (lf 17114783927) (lf 8707538824106122330132) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1105927) (lf 3375389) (lf 9076861025044543668262) (lf 1105927)) (node (lf 99517413499013) (lf 131955086876748) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7379517383576880857140) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 936849882931986459) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222795) (lf 3539277) (lf 11745222795) (lf 11745222795)) (node (lf 90673421238059478307651620) (lf 7896026202248525037592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 1080980472223924296) (lf 57729259970569) (lf 57729259970569)) (node (lf 197919140266084) (lf 9445372551661757775880) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7822230220957885309060) (lf 734172511369134104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 9371810766343270563868) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 828747552983023628) (lf 16040681615) (lf 16040681615)) (node (lf 132507191877809) (lf 7231952416195958210572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165338640520) (lf 864785690951942188) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526455) (lf 7822230229749414133804) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 1130517865746268182) (lf 6510256153) (lf 6510256153)) (node (lf 140753999134952) (lf 9445777882225291624468) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1368199) (lf 3326245) (lf 8560226095687728234544) (lf 1368199)) (node (lf 127005875364007) (lf 1144037461594194016) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862534705) (lf 8265105214304626065460) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349))) (node (node (lf 106505) (lf 3440987) (lf 106505) (lf 106505)) (node (lf 8707709976289488486564) (lf 8265060162915189489688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1080987070233313366) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615582834835) (lf 1008895936929988632) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987297813) (lf 1144046257217454108) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1130485979371716622) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 6789068429939049660430) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873420) (lf 131953072824366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 8265042159511796252716) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 14093889002893308969022) (lf 9445669796933746163734) (lf 14093889002893308969022) (lf 14093889002893308969022))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 9076626836764408348708) (lf 1204359)) (node (lf 6510092319) (lf 900825489529700416) (lf 6510092319) (lf 6510092319)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3359031) (lf 8707800059272789360708) (lf 1155085)) (node (lf 15637815433) (lf 8264852997332330070040) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 1080980471015964726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1062977065811017832) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465171) (lf 3342703) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015105872015) (lf 6641602571436743295004) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 792718755695558664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 9003074032256896827400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1677910037) (lf 1008892084880957468) (lf 1677910037) (lf 1677910037)) (node (lf 65425170161703) (lf 8264961087021922041886) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319253) (lf 1153059502846640142) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975260727) (lf 7674674275065304383502) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 9445777891021384646692) (lf 4630814725)) (node (lf 1466531) (lf 918844286085726280) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 1080973873409228846) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1062946279485440048) (lf 15101321375) (lf 15101321375))) (node (node (lf 918820095354028164) (lf 3522881) (lf 9445831958406169002064) (lf 918820095354028164)) (node (lf 15772016811) (lf 8264925054926368129048) (lf 15772016811) (lf 15772016811)) (node (lf 1646727) (lf 7896161332227578953792) (lf 1646727) (lf 1646727)) (node (lf 7449927719) (lf 1153059509691744372) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 8264952078723155656732) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 1130538755527983112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 9445399575458545303564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410057) (lf 954849988058832926) (lf 3825410057) (lf 3825410057)) (node (lf 1515577) (lf 1080981568916996126) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1071941933398343700) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 6789194534027151147028) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 8560118009296671146032) (lf 1543626759)) (node (lf 30239724199943) (lf 1008922875703066708) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 7527136372163099492404) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1130531062167699512) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11745353871) (lf 3391829) (lf 11745353871) (lf 11745353871)) (node (lf 97318390292645) (lf 7527136356769936703512) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 9371954905720602493000) (lf 7047028745) (lf 7047028745)) (node (lf 197919140249672) (lf 7674512142180183867400) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 47830836387863) (lf 774708756306296856) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308920467) (lf 1080973872201269276) (lf 16308920467) (lf 16308920467)) (node (lf 1071978771065159822) (lf 936833944040112140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419347121) (lf 8707745985290935238668) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1286299) (lf 963864884029186092) (lf 1286299) (lf 1286299)) (node (lf 1515703) (lf 7379517379178834346028) (lf 1515703) (lf 1515703)) (node (lf 1549291054145634328) (lf 1130537656955863062) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140753999036600) (lf 6789140491931134230550) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 10268778631) (lf 3260711) (lf 8781695110963702595632) (lf 10268778631)) (node (lf 11208532105) (lf 5829873772398985314328) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744817) (lf 1144046258828066868) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515))) (node (node (lf 663565) (lf 3514795) (lf 663565) (lf 663565)) (node (lf 8707709976289488437388) (lf 1080980469002698776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 138000520839195) (lf 1925323) (lf 1925323)) (node (lf 7315742765) (lf 9002803816279254106120) (lf 7315742765) (lf 7315742765))) (node (node (lf 118208171548823) (lf 1143997876692082712) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 900818892459933748) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 7896125292435443646508) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 9445831926520331796502) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 9445480653445977653284) (lf 155653)) (node (lf 999903581552459918) (lf 1008905279020490804) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 9371900847131911159852) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1153059504323035172) (lf 2056395) (lf 2056395))) (node (node (lf 13490004101) (lf 3457325) (lf 7674728341350577111096) (lf 13490004101)) (node (lf 12416508041) (lf 7822122132363240767512) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1044949473161969744) (lf 1876069) (lf 1876069))) (node (node (lf 663601) (lf 3178857) (lf 663601) (lf 663601)) (node (lf 61026184060967) (lf 9371954879332323426328) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162635) (lf 698134917183275016) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 9445561702846107680776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532435) (lf 783712101566103580) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130511268139532302) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8560027918612425900046) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 729663413244969092) (lf 3187075) (lf 9076680879959936892964) (lf 729663413244969092)) (node (lf 794653) (lf 954868679756505152) (lf 794653) (lf 794653)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1153059504457252902) (lf 14832738461) (lf 14832738461))) (node (node (lf 5167620109) (lf 3211577) (lf 9003056050843736145988) (lf 5167620109)) (node (lf 1044936279761125512) (lf 7527046284777389129752) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 1144046258962284598) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1153049058358591592) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3228023) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 8264916049926136627228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182190) (lf 9445840926023005159432) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3825410071) (lf 774706001822973982) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 7896071241543333707806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 792718756500865044) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798700558169410289718) (lf 9445669792535699652622) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 8707655927592038826022) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 131954818441288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 1080980470479093806) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 1130537658700693552) (lf 1826975) (lf 1826975))) (node (node (lf 1171471) (lf 3293509) (lf 9445840978799563292776) (lf 1171471)) (node (lf 59926403964965) (lf 7822230218754297856024) (lf 59926403964965) (lf 59926403964965)) (node (lf 126458200129670) (lf 9371909865326282195008) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638257831) (lf 6493884492663606050824) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686381) (lf 1080963976596471836) (lf 16174686381) (lf 16174686381)) (node (lf 1712331) (lf 1130484879725854732) (lf 1712331) (lf 1712331)) (node (lf 17114718383) (lf 7231871351402665394188) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094462613) (lf 131951999082526) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710617616408) (lf 7527055302971760164908) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510272597) (lf 1153059503249293332) (lf 6510272597) (lf 6510272597)) (node (lf 17249001705) (lf 7674674278363839266836) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 7674728336952530599984) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 1008923975214694486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 9371810779537410097204) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 1130538758749208632) (lf 876645) (lf 876645))) (node (node (lf 5435940877) (lf 3178841) (lf 5435940877) (lf 5435940877)) (node (lf 97318390243469) (lf 9371810764144247308312) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1080981572004003916) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 8707538817509052563464) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832446984199) (lf 864774695835664408) (lf 47832446984199) (lf 47832446984199)) (node (lf 64325255864371) (lf 1080976071224557596) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513262256791060552) (lf 1071941932861472780) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9445818464107210014896) (lf 9445669791436188024844) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1946329101) (lf 1144008871808360492) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 7527136367765052981292) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 792723704772952100) (lf 761883) (lf 761883)) (node (lf 8658002029) (lf 9445480645749396258838) (lf 8658002029) (lf 8658002029))))) (node (node (node (node (lf 548871) (lf 8657838145) (lf 8560081973902582349860) (lf 548871)) (node (lf 4362330141) (lf 864791194952532022) (lf 4362330141) (lf 4362330141)) (node (lf 1564843) (lf 9371954890327439704108) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 1130511269750145062) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3408175) (lf 9002947957855609290808) (lf 1006739467)) (node (lf 11879620745) (lf 9371648634557661675544) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 7822320307239519846454) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1071971070926241872) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 7379409283991684235292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 698139315229851656) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 9445615746041636225032) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6715326495144419672198) (lf 864776894858919964) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 1080959578684112926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433477) (lf 1062934733740933134) (lf 7852433477) (lf 7852433477)) (node (lf 16443662517) (lf 7231871352502177021966) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 8781587017975575740452) (lf 2483101701)) (node (lf 6510092313) (lf 1008911876090232867) (lf 6510092313) (lf 6510092313)) (node (lf 499765) (lf 7822284274044454305838) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 882802294390292528) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3391803) (lf 9445831951809099235396) (lf 112710479093899)) (node (lf 3154485291) (lf 1080958478769815576) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182341) (lf 1080973874617188416) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1153059509154873452) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3342711) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622125) (lf 7084333436405832597532) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 1130531058946473992) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 8707502790911056789516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410071) (lf 819744752982736926) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 8265042151815214858270) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1130511268542185492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 6493929535256949604372) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 9445615762534310641702) (lf 13221666949)) (node (lf 12148056197) (lf 963882476215304259) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 1080987067548958766) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 1153018272033013808) (lf 8657838161) (lf 8657838161))) (node (node (lf 9961448981879698046982) (lf 3391821) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926672416781) (lf 9371756720948718764056) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9445363544462503018504) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 1712271) (lf 1130494775330652172) (lf 1712271) (lf 1712271)) (node (lf 132507192107185) (lf 7674638245168773726220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122707067016) (lf 783720897659125804) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639157) (lf 1080959579623637036) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 1130500273559961622) (lf 6510272537) (lf 6510272537)) (node (lf 17248985273) (lf 8560226080294565445652) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1171591) (lf 3227941) (lf 9002893910262034235440) (lf 1171591)) (node (lf 15503581351) (lf 1144031961552699459) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588483047582) (lf 1080976072835170356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942187) (lf 936856485035114564) (lf 942187) (lf 942187))) (node (node (lf 401423) (lf 3342681) (lf 401423) (lf 401423)) (node (lf 130304812884133) (lf 1080973871932833816) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1080987070099095636) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546404981246148614) (lf 954852741401444376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 1080981568782778396) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1153006726154289164) (lf 15101206729) (lf 15101206729)) (node (lf 9445818463007429755056) (lf 9445831921022773657612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 846763051944411276) (lf 1008901984982138926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581241) (lf 1080969475228434476) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 1130511269615927332) (lf 1827037) (lf 1827037)) (node (lf 1711431637323710524) (lf 8707691947592964833302) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 9076590807967389319204) (lf 1204357)) (node (lf 6509813785) (lf 1008906378532118582) (lf 6509813785) (lf 6509813785)) (node (lf 1466523) (lf 7822230230848925761582) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 1062940781927301158) (lf 761933) (lf 761933))) (node (node (lf 11476787339) (lf 3391797) (lf 9445804923614265196600) (lf 11476787339)) (node (lf 15637717129) (lf 7526983234382605828120) (lf 15637717129) (lf 15637717129)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1153035862406725659) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155279) (lf 8264852999531353325596) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 1130493675550572552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 9445669789237164769288) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551489900678) (lf 954848888547205148) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 1080962877219045406) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 1130537656418992142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 8707655914397899292686) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 1351843) (lf 131954280783936) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130517867491098672) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835717) (lf 3350935) (lf 9445777915210640457808) (lf 112711552835717)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276696404100) (lf 8265060184905422045248) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 1130538762775740532) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369129474381430828) (lf 1080959578549895196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886822541) (lf 1130534357481406472) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 7231790286609372577804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759285257) (lf 900806791725080606) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 8265096195010743402526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1130531059751780372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 9445408587055846572052) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9445831935316424818726) (lf 1006706695)) (node (lf 125906229502117) (lf 131955086164035) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 7822239241346715402292) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 936849887965347896) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96217938911367) (lf 3244369) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421184014633310388236) (lf 8264961083723387158552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047094345) (lf 9371900862525073948744) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059760200) (lf 5534689829625983565832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 702645109250031640) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 7527172387765978988572) (lf 16308936883) (lf 16308936883)) (node (lf 1958111) (lf 1130504670935449612) (lf 1958111) (lf 1958111)) (node (lf 141303419347177) (lf 7674674273965792755724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101165338624136) (lf 900814494413422636) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288719513) (lf 8264952087519248678956) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 1130531059885998102) (lf 5704851481) (lf 5704851481)) (node (lf 1153056760913526968) (lf 9076861015148939018260) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1122313) (lf 3162407) (lf 8707800048277673082928) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1144037459110920259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575993) (lf 1080981570393391156) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 1062957274601717828) (lf 1990885) (lf 1990885))) (node (node (lf 3288440841) (lf 3473755) (lf 3288440841) (lf 3288440841)) (node (lf 8707655931444491223180) (lf 1080976070956122136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 9371954913417183887446) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 9445480638052814864392) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879251) (lf 1008889885857701912) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 6420241643651337650206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 738675560569667598) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 6051207674188580175886) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414155484147122316) (lf 819754099167117364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 1080973873275011116) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 14093889002893308837950) (lf 8707908120375079010326) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 1335431) (lf 17248952513) (lf 9445561718239270469668) (lf 1335431)) (node (lf 237593) (lf 900825483422752832) (lf 237593) (lf 237593)) (node (lf 2056347) (lf 7379517380278345973806) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1130537658029604902) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167489035) (lf 3408183) (lf 9002947964452679057476) (lf 5167489035)) (node (lf 15637880969) (lf 1080950782188306456) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 1130500272620437512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 9076861008551869251592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13745439023113) (lf 131952335355932) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 1080963976730689566) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1130485979774369812) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162423) (lf 9445561706144642564110) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9076861023945032040484) (lf 9463472261)) (node (lf 1351717) (lf 918844280247222339) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 9371846805035894243374) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 1130533260654116912) (lf 1827031) (lf 1827031))) (node (node (lf 918828891447050372) (lf 3547567) (lf 8781713156148537688168) (lf 918828891447050372)) (node (lf 15771984011) (lf 1080959578281459736) (lf 15771984011) (lf 15771984011)) (node (lf 15503909065) (lf 8265096213702441074752) (lf 15503909065) (lf 15503909065)) (node (lf 7986798631) (lf 1153056753127964699) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460911) (lf 1080962877084827676) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1153006725885853704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 9445408582657800060940) (lf 16040943791) (lf 16040943791))) (node (node (lf 204809) (lf 963857187447791646) (lf 204809) (lf 204809)) (node (lf 35737953558581) (lf 1080987066475216926) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577716439) (lf 1130534358286712852) (lf 16577716439) (lf 16577716439)) (node (lf 9372058511608756486326) (lf 7231916391796985692180) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 8707691961886615994416) (lf 2617368583)) (node (lf 56628540203047) (lf 1008922871206674499) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 7822284277342989189172) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 1062950677531951160) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206178758790) (lf 3424597) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390292621) (lf 7822284261949826400280) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077006856) (lf 1144046260170244168) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447000599) (lf 774702703288090648) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 9371846795140289593372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1044920335097200652) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 8781532961585907662860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302683) (lf 1008900885470511148) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 7822239236948668891180) (lf 12416639129) (lf 12416639129)) (node (lf 1549285556453179416) (lf 1130538756467507222) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 140753864818872) (lf 7674584207470803320854) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 110511187370119) (lf 3309863) (lf 9076843016143592292400) (lf 110511187370119)) (node (lf 15637733541) (lf 6346382606463792283672) (lf 15637733541) (lf 15637733541)) (node (lf 141300197728433) (lf 7379562420672666271798) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891))) (node (node (lf 5436219405) (lf 3162467) (lf 5436219405) (lf 5436219405)) (node (lf 1433647) (lf 9371900836136794882072) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 138004279394331) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 9445525674049088651272) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834823) (lf 734173611149213724) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025317) (lf 1080958479172468766) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 792718756098211854) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 6493992582353198022670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 900818886352986164) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 6494001601647080685604) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 286725) (lf 8658083937) (lf 6789194542823244169252) (lf 286725)) (node (lf 8191210140077751713934) (lf 131953476263988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 8265105209906579554348) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 792724804284579878) (lf 1663131) (lf 1663131))) (node (node (lf 13490135177) (lf 3506477) (lf 8707746009480191049784) (lf 13490135177)) (node (lf 15637880999) (lf 7895909108658213191704) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231151792) (lf 1080969475899523126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 1130531063778312272) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457404407816) (lf 3211625) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 61026184060943) (lf 1144046256949018648) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 1130480481410842632) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 7674728314962298044424) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488007) (lf 810737553593761820) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 936833944174329870) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 9002749776382260445198) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 3260675) (lf 9445615761434799013924) (lf 1089541)) (node (lf 6510092317) (lf 963875879145439267) (lf 6510092317) (lf 6510092317)) (node (lf 532541) (lf 1080963977804431406) (lf 532541) (lf 532541)) (node (lf 1008927826794610844) (lf 828759092217905179) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 5167751181) (lf 3277113) (lf 9445777908613570691140) (lf 5167751181)) (node (lf 1044936280432230536) (lf 7822194189957278826520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 7822320312737077985344) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1153059508886437992) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 1080958479038251036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 936833943771676680) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 6789041407241773760524) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 204823) (lf 783715955963707422) (lf 204823) (lf 204823)) (node (lf 101717107859607) (lf 8265006123018195828766) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 1130500273425743892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086115580952630) (lf 8707908115977032499214) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 9076590809066900946982) (lf 11074117765)) (node (lf 12148121765) (lf 131954817695811) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 9371900848231422787630) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 1107982275759226928) (lf 17114587295) (lf 17114587295))) (node (node (lf 2080497675) (lf 3342661) (lf 9076897092324469669996) (lf 2080497675)) (node (lf 33538393350181) (lf 7896017195049270280216) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 1080987068756918336) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 6789032397843495747592) (lf 1958119) (lf 1958119))) (node (node (lf 117110136283269) (lf 3408255) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 7379562406379015110684) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730827) (lf 738675560435449868) (lf 16040730827) (lf 16040730827)) (node (lf 9372026984762366017710) (lf 9445480640251838119948) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462601) (lf 1144003926154002462) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405154423445291032) (lf 7822203208151649861676) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167561) (lf 1130493676490096662) (lf 5839167561) (lf 5839167561)) (node (lf 17249001657) (lf 8707691946493453205524) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1122439) (lf 3490079) (lf 8560172052492199690288) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1008923970718318659) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 1080973873811882036) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 1153022670079524920) (lf 942181) (lf 942181))) (node (node (lf 122889) (lf 3211609) (lf 122889) (lf 122889)) (node (lf 130304007577765) (lf 7527172385566955733016) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 1080987069562224716) (lf 14027399305) (lf 14027399305)) (node (lf 1974505) (lf 9445408580458776805384) (lf 1974505) (lf 1974505))) (node (node (lf 84022336846697872777953286) (lf 900809545872900120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 8265096193911231774748) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 1130534357749841932) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 8707908114877520871436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515701) (lf 7822284272944942678060) (lf 1515701) (lf 1515701)) (node (lf 679963) (lf 1130500274499485732) (lf 679963) (lf 679963)) (node (lf 1711438234930479164) (lf 6789194535126662774806) (lf 1711438234930479164) (lf 1711438234930479164))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067249) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 6509813789) (lf 900819991971561526) (lf 6509813789) (lf 6509813789)) (node (lf 1564827) (lf 1144046258291195948) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 936839992360697894) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3457327) (lf 9445669815625443835960) (lf 9597722763)) (node (lf 15637815461) (lf 6420178589958019465240) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130534362313244752) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 7526983236581629083676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1130484879457419272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 8560226073697495678984) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7895918115861830975622) (lf 900809546141335580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1130533258372415502) (lf 5704818709) (lf 5704818709)) (node (lf 16443547861) (lf 6789194530728616263694) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 9002947946860493013028) (lf 4630585349)) (node (lf 794689) (lf 1008911880586788928) (lf 794689) (lf 794689)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130511270421233712) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835723) (lf 3473723) (lf 8707908152260916215888) (lf 112711552835723)) (node (lf 7181017131) (lf 9371720692151699734552) (lf 7181017131) (lf 7181017131)) (node (lf 1026937276964864197) (lf 9371846814931498893376) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074085041038983332) (lf 1130537662861443182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719405) (lf 7822203199355556839452) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1062934733338279944) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 9445372553860781031436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893641) (lf 864780749256523806) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 1080973872335487006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 936833944576983060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221798021) (lf 3293463) (lf 9445669805729839185958) (lf 13221798021)) (node (lf 15369412773) (lf 1008918477656555596) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 9371954891426951331886) (lf 4228309023) (lf 4228309023)) (node (lf 794705) (lf 1153059505128341552) (lf 794705) (lf 794705))) (node (node (lf 96217938911371) (lf 3457357) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1080976074177347656) (lf 7047028805) (lf 7047028805)) (node (lf 1892519) (lf 6493893499862860808200) (lf 1892519) (lf 1892519))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 16040730767) (lf 792718755963994124) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363537) (lf 8560081960708442816524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165338640532) (lf 810742495423397932) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974297) (lf 7084360466799689891884) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 1130504671606538262) (lf 5839069209) (lf 5839069209)) (node (lf 16443580601) (lf 9445669795834234535956) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 9076680886557006659632) (lf 11208417415)) (node (lf 12282290311) (lf 131956429054048) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130517868833275972) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 663567) (lf 3359067) (lf 663567) (lf 663567)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 9371954912317672259668) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546408279848181766) (lf 954846689523949592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 64325255864357) (lf 1080987066340999196) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1153059502712422412) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 6051198666989325418510) (lf 1990771) (lf 1990771))) (node (node (lf 990878240020267148) (lf 1008901980485607470) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 9371810775139363586092) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 936838892849070116) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 9445561710542689075222) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 9445525689442251440164) (lf 1335429)) (node (lf 532511) (lf 131953610481718) (lf 532511) (lf 532511)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 3424565) (lf 9445831945212029468728) (lf 13624270987)) (node (lf 12416589961) (lf 7822131139562495524888) (lf 12416589961) (lf 12416589961)) (node (lf 55531042086981) (lf 1080976072969388086) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1153035864219058256) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 1080950782456741916) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 747682759421771784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994217999302828) (lf 8707908112678497615880) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7896026205551422750854) (lf 963856087936163868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 7084369466302363254814) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1130538755930636302) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 9002803819577788989454) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 8781695104366632828964) (lf 2483200005)) (node (lf 1368227) (lf 1144019869408149568) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 7822320302841473335342) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1044931880975925296) (lf 1843423) (lf 1843423))) (node (node (lf 112711552966797) (lf 3375425) (lf 9076861048134287851600) (lf 112711552966797)) (node (lf 15772000427) (lf 7379481339386699038744) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964839556) (lf 1080976073640476736) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 1153055653616320539) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 7084360458003596869660) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 1098963530357309448) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677893641) (lf 918823944785068062) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 1080980469405351966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650899) (lf 1062934734143586324) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 7231952435987167510576) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1144026463994478659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 8264961099116549947444) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 1130517868027969592) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480967) (lf 3293521) (lf 10671480967) (lf 10671480967)) (node (lf 90673421238059478307651596) (lf 1080963976328036376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 8265105225299742343240) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 6493920521460625080328) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17044108140563) (lf 734173610880778264) (lf 17044108140563) (lf 17044108140563)) (node (lf 12282388627) (lf 7896107269240841109532) (lf 12282388627) (lf 12282388627)) (node (lf 1826959) (lf 882790748511567884) (lf 1826959) (lf 1826959)) (node (lf 132507057856721) (lf 9445561705045130936332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 237595) (lf 918828892922937388) (lf 237595) (lf 237595)) (node (lf 12953526455) (lf 1080962878158569516) (lf 12953526455) (lf 12953526455)) (node (lf 6510157849) (lf 1130533258909286422) (lf 6510157849) (lf 6510157849)) (node (lf 140753999134904) (lf 9445831925420820168724) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4899151881) (lf 3211559) (lf 9445669811227397324848) (lf 4899151881)) (node (lf 11879637157) (lf 139654084190334) (lf 11879637157) (lf 11879637157)) (node (lf 8657575985) (lf 1080987067951611956) (lf 8657575985) (lf 8657575985)) (node (lf 1876131) (lf 1130533261996294212) (lf 1876131) (lf 1876131))) (node (node (lf 5435924489) (lf 3490139) (lf 5435924489) (lf 5435924489)) (node (lf 8707709976289488486540) (lf 7896161310237346398232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1144046261109768278) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 7674638242969750470664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87421443301511) (lf 131952335323160) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 7084324430306089467934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 1130493675953225742) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 7231799294908138962958) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 864790095440904244) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 9371846803936382615596) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 14093889002892771967038) (lf 9445777883324803252246) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 7674728330355460833316) (lf 1204363)) (node (lf 4362313753) (lf 918839888039215168) (lf 4362313753) (lf 4362313753)) (node (lf 9224227824150015983770) (lf 7527091332868290822190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1130538757541249062) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3424567) (lf 9076734940747651481668) (lf 24740957888523)) (node (lf 828759099600830600) (lf 9371657641756916432920) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 1080981570527608886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3195253) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 7379472334386467536924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 828747552714588168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740300103782) (lf 9445795890026731372552) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 31337759301653) (lf 131951864864796) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 7379562407478526738462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1130493676355878932) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 8707745986390446866446) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 6789194543922755797030) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 954873077803057219) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 8265060175009817395246) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1071953478740197424) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453707914) (lf 3178821) (lf 9003074085033454960744) (lf 918828892453707914)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052487) (lf 1080980471687053376) (lf 14430052487) (lf 14430052487)) (node (lf 16040927463) (lf 1153059509825962102) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686383) (lf 7084369465202851627036) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 1153059502443986952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 6493992581253686394892) (lf 17114718439) (lf 17114718439))) (node (node (lf 466969) (lf 1008895937332641822) (lf 466969) (lf 466969)) (node (lf 31339772813337) (lf 9371954882630858309662) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038103) (lf 1130537656821645332) (lf 14967038103) (lf 14967038103)) (node (lf 17249001717) (lf 7674638249566820237332) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 9002839867066505691184) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 131955623747668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 7896071253637961613364) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 1130533261190987832) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1006739465) (lf 3539285) (lf 1006739465) (lf 1006739465)) (node (lf 95119232770189) (lf 7896071238244798824472) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1080980472492359756) (lf 14027399365) (lf 14027399365)) (node (lf 1908967) (lf 9445399573259522048008) (lf 1908967) (lf 1908967))) (node (node (lf 47830836371475) (lf 810737553325326360) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 7822338307344378200092) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 1130531059214909452) (lf 5436448841) (lf 5436448841)) (node (lf 141303419314353) (lf 9445615748240659480588) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145536024) (lf 1153006726825377814) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2089211) (lf 9076536757075279380502) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13490004103) (lf 3326247) (lf 9076861030542101807152) (lf 13490004103)) (node (lf 12416589991) (lf 7084252369413516525592) (lf 12416589991) (lf 12416589991)) (node (lf 141300197695665) (lf 7527136373262611120182) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283))) (node (node (lf 401417) (lf 3195235) (lf 401417) (lf 401417)) (node (lf 26941189349415) (lf 8265105198911463276568) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 138004682096667) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 7231952413996934955016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879239) (lf 711654507528044572) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025301) (lf 6641611579735509680158) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1130500273023090702) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 6789140487533087719438) (lf 2007157) (lf 2007157))) (node (node (lf 855771350710796430) (lf 954862087988478004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11584834534455200006170) (lf 1080976072298299436) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p35166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496609c86230b51495e2b886370cb944fe32187330ff50656234913e8323065400d8190a33f1ecc8cf5255821a0522929c5771036197a38bc61b0cb11c4e00f80ad21e919ce38b86730e25494630a80a7235a1bf416b924f927a221648e8884911322f4444524d855a0c3a925c6ad04ad49262cc8608a48f023c05c5245880e100431d8204a4870344012524188c6119c13a523da47a2b8c10b8a9ca47f1ab412b812f028a009405684b692af48fc4b1821712ad48fe1088229135d48f61088229175148ee23083aea47304340c752378ce219cc3a35235903e197a873d0e7061d3f160df81b31f8948ce45a890e848308c401982cf048148c6086814ea45f023c06e522d8c7a1822915c08f017948a60478024a3a70ffc8e98934a20707748818608a41f04c49075227903a1daa912d2251606086454e5225842208ac5de5223846e48863668274a35746ac10e8a8b04162a7290fc61b0c3a12da90ec3ed0911486e66382291605486690c822f0456258a90cca2f045225ca101c645040548468d392108cc30d0c243465f8cc217b432f52178c3e4702459c3ff117a22ca90ac3a32427252444fc92f113d48469088a8904162a6a908c211043a2c52907c62321994836905920d045e0864548520da4162a6c10b8ae0a41708441158229174d48262339140a40f08741148b5083e7076c0f9520587da12020a9c153240708bc115822514fd480631d8658a3ff47fc1148217044629ea8ffd1ff14fe082c54851ff8422087458551fd811e02ea8fdc1e103b602ea48fc933123d47e611c82b5004947de1c98264a3eb116c24051f3803a1a0a8f8c04d0b5147be4378921923224828f6c351083d47ae11b86c90d0521ae43591e9926620da8f3c6d523cb098c8f1d0eb1209235e47c88d69b7f398c1b68dbea3c324ec46ec92f11b9477e5b4820b176d477602184b4a3b71a0c3f087790c11476602684b4a3af2dbc1058bbca3ab0ffc45b91d3928a22aa8e8c44708f1473e246849a9e6b00cc01d8f34a39b08c412051cb80c602228e4c0f3020203fc7a651c7835e068c0dd8faea37f1f848df51c5891a1a2c265849aa38713d429d51c18c6e19628dfc7750c1146f61b6868d006e090a8ddc68b099e1b5a8dcc23300be0e4413191b7878e46d643a8931114546ce159809501b946c6086814a8187191c2358800817f02fc00980c2a1e3118c87851af8c42128429d51ad88621bf43f545e383ba080a28fc6392359146628c85e30a3d46b63ef881908be20028d5ca8b04222c5a8d4c2251515469e1158225043229ea245ccc7101233e20a9c1531512088c5704153843a08a45a7414d829a00540a94489891610042445115809a12c2291c0930a4602f219cc3392229459e006800122cd46962348802a3471a7c25751a18d1a09028cfc4650ff946762cb859d0c1120a635986d8904b228c45388251052248c485919b8f4a199c36b5169801a00048b4519986b2107a8cbc7930fb1465627291938d8613128c8c3510761463e026814ea31b01342d1814ea31745ac452517f801600048bf83c6a2bf076c8af5189821a064a401c7df1005461e48c88a6a30b08d40278024a30715f43045181896e159c25a517f824e211c45245318d4a14c425b517d8c4218228bdd1710dad211e4998846a2f324148bbc931122945d62a2854922e716e43044d919b2636443045171a2d6241a8b7c6ad009e12ca462c8f9118945b6473916b926621aa439c5b10bb920be41788728133078404c51698d161b5c891849ca2cf1774895849ca2cb02940538b26a2c7242c8b0c91911d1457e304840903e9457630e84f50ad214ea8adc249004945662a691578a960c928aac7df04ea1b243668802a2a708dc13a5151821a063242dc61f10b5453e06d8324a29b10fc0f8514b828645260988024a28f04b409e802483e3188c0f851458c42169a8a1c3eb086e0d0c24051418c8a077406d8204a26b076c89a513f8fbe190c3a28800a27b08dc3678274a277188c09c85aea267076c899484992322122488c9271221226630e853a906720cc44c513992662302441c9391105238e47d88e2a26f238c47d88a0a26b1894899c43903e544c646288f910e144be37584f0a25b1774895c8c11266239a867c625219d44a61f881d48ffb1f7c3fe5127801a0004345849b224b1b5c891c8c11266241a890c6f10e1d447e19e9112a23b225c497893aa2370acc1905119906224fa88bc9431269445621b8480a2270fac24050d587c24352888c4130651443e05981f2a21b08e411d841ea2170acc17b510986662fd2879c44521e5215649c8854a20f43fc23c5105848e10ec1785103822a080a44ac93911294406159843b083d43fe49b88b8a1fb10f487dc137219943e610b8baea1ef08a41118a80a1eb07cc0f7843d029d43ce1a783a2a1e307740bc8202a1df1aa425a50ed90d243ae4988874a1d3253c23c88bb906622ea47ec82511fa19ba873d0e10fed439603d90e382fa074a870c94b111f2474447488b928a222a86fc10d004943760ee8204a1b715f42d44937927224da42fc94510bd43664a6886791f6219a4a1c9451285435e1ef90d5886a1202869c43b05e543463378905126223f2867c1db016e216e21f81f2906320c442d41f183b604e40f850cd83b607c2865c08703a9432637b84190c11) (ReplayFast.packedGroup 6 0x1e8c81792b5206217042db87b909a2407c34f880b1f720e240e88371157d202e02684b50966167c97747a3a032248c80090290d86149c26384c5255a16c477681c100b21f2c34e87c1206640c426891f7203e21fc43a88b5126223b449688a30f460f243f8880b205a176c2ac858b1f0612d406f80491e814ad602c92bc924740a414490291dda4be497e90311dda4bdc814852709a2407c34f84c70d8601cc262863d2032248c1ca8fdd0b724bd481490191dda4bdc97e8923071e0a0c80586c30a4e131c03984c50c7a08dc13a84d1203e37c46f7855101a64b4c97d4923a06240b435c90290d86149c2638073098a16c481787710f4a248c49888a32052070495a52ffa55e402a97ed0290a4e3bb4268901f0d3e01cc26386c3098a08dc6f887ab0f721a0c13a84fb05760a0c39e86f720164b3c97dc0f51e814bde81492f725f30a0c2ac900b01d23e0a97bd0290f8240c43e590330a4e01cc80c84c70d86131431e8df1205a1fec3f886e70506402c239848919954bd62ad85f109ea47c625991f123454bce0da8371236d4bc614e8eeca5df13d430452ed8536402a8dbc393236e47da48bc927122d4b5616686910a264b52975c8751262228c95752e98e464b9e43f88b512354b860718089007a3d02455c94511560ffa41cc84d123220e2293d2a50a4d4a9e3718682a453117c40b848690e708cc9534527a052149c776829d0d8613a426285b1203221cc2e09031245202241448043007e400480f8fb9255a1af424681b925c148a680c88730d8613a4262818102ea1b0c27484c505120a6c040900120164ab407c80ed141e48a2439d0190d8613a426285b11fba06b414492e7200202244b492ad00be010c01f901f1f7221cc3319264a5cf40647ee81ad0d8613a426285b105120a6c040900120164ab47ee900100be08cc07c80ed1e823e0c0478559205a0c1435d826310f62464426816d02de04240fb8025245e08ec91d8a0ea5cb00fc04452e38dd60222914cf4124523e0a95ec6bd23ee1dc43d292bd10fd16be3dc83b48b5716ac2f785aea5c3163c01c85dd11ce23ac49988f9118224ac24e86670f494b7e31181eea56f48bc7c148738072163c085849d02da22fc334c9311095149e8148df11bde21cc34286c30a4e070480c87cf205e06dc34a86691f72407c7a0804d09c212d406f84c50b3e16647c1863d0aa21822334c68f0d2a40ac967901e8a4f21cc29387cf205e1a3c34a902b203e4b3c7a080f50532402a293d0190a4e1b0c43986690cc603fc80592b70506400403c883b11f221f48fb826520624ab43e084c5205e138434a901ea5bb19a433192db87220992966c04925994b1e27a855a90e74b1c95b92db20321f3c81781bd0a4e01e441b883d126622d446088ed10e54ade02c8283200147de11991f690e721cc94892b6a5b74b1c37186eb0dbe0a0c800823300b2070426292ad0a4e01e441b883d107624cc45a88f9118223b443e82650d7a40c43e08873205d149e293927aa55b0e4c1c892ad20614b6618a8078a5af23042c7893311ce178296ac6ef0dfd1c7e3f8871e8407080c91745278d8637c46f78027005e00ac80f8fb90d3e138425984b50a66149c262859924594b4e34f804909c212cc25a8533004a160430452d18cf60092967c69b00921384966c53509654b2e29985270c114b262db8608a58f03fc80552c5808a02ea961c93311824a42960c18103a514962928608a57f1ea434152bd916a24b295dc93311fe19ba95cc93112454ade34f901ea51f00140b648738d8621cc270901f091a00bc9474873898a21cc8ecc58b23b14ad61e4828308e2402a959c23300b247de35e91f6a5631234017849ca31307148c452af88e20f22956c5c11fb947662c68591203e47647dc51e98576107a3d3d1e911811e8e3d3866b0f454aae0179290a55307e47c152a78606098a952d2a500ce3bb2952c0e700da3e0a951c46b0c8e178a950c26324fb49f443f42e9a36e49ba16ec2e905ba107a94fc37f029d059e11981a50722059c931826489370bac05e85010a6a407c017849aa53b4a6c36b902b0d160bac80f853501794a6e34386d6a533018c776929780d2039c7c1431580563ee4086927b004e37c46f780ff01ce402c7c1808f004a08ec11c9297083e07f418a922ea52f0ba40f49246a52b0c14131529384661adc3375291891a1a54947c58d0939477627191dca51701cc36784e30086131431e928b038607242e1857d096a1a7c3ec528b80e61b3c27184c5205e3ee494581c705121f62945c63d0b62010c0cc90311fba0a1480c928b20521a7c25a928d8afa170a945c6b50ee20dc41ca87a5124624c445183c6a51303b47c152878ee61aa4341528383321b44246868b099e46ec483890d126623e4460883b2506070c7dc8039250b163c24e52839dda0aa40178079062201547c1528180ae05b40028078a4ff0e74937527d916a243c369527b805a00a47a05279921a01e493bc8f9107549d636583b780ce13121dac3b508160eda939c03d245549c602d81f902d146f611891bca4df08cc933526d83260054044526b84660e4c13291e30db149a600a80110319499e35b805f04c94996119810b033e0e44132816d24c721ec930c91910990e36126814707130e342018388a4bf186c92ec6350cb1496e0bd86410b85)) (q (ReplayFast.packedGroup 6 0x212c43a883b04c601e417e800524f64adc0b448ff9dda09d480085270d6e40a213ad31504e914ce246868b250909d624d92f720163bb4299805300b2015c02a90011fba3e0c11b86cf062209d40c580f3245e3d02299d0191dda0704293849b0a6623fc2dc85c10b7e40c435a88a7203e149448688f910760c52292c04d0a4e37c46f786d725361a14344902b205e168c25b85310a4923fe29386d111fe01cc15248ff8936149c80c8eed1fba4c2c81888ff0d96070497b900b231a488435986b7205a400418987b904e9488629388a7252e407a8c6c5271dda3f7498590310d960704482890d126223e443a883b25b601e498e900091ff149c3688839846e0a92299ceed0a4e126c7dc9305107a22d448785330b824c0a299c49b0b623bb480c81c10a4e3ee498288351262212c41d88f910fa4bdc8058fdd26164b6c41c810b206240041c78169046e01cc91083112551126e97b900b1dda149c299849b11fe40c435a9293038a0434038827f231240041c7823300b2099443f88b5121e4632949c53325ee402c776827f200201642938eed1f7223fc81886b520534c2498248ff893614cc1d488ff1f724a648c448ff8a664bdc8058eed0a4e1f0c13f902f20021a2435b80590dae40a4982449b9dda149c7ee805725b2400424d90310b660e74986449ba54a149c7ee86cb0a664b6480092f720161adc77680570356229c80f930700f2009c93d929d120a24c443a926f071e1f0c81786890466098c17e89071266230447f80090d964bdc8058eed0a4e37bc0738f830ab2080c917808f205a11ac24d87bd20561dbc3779292a53b149c94e8021252d4c1e29386b7107a20ec45a88f9121e21f436b927f0d1240c43e1902ea5b34c54299c5270da214cc15248a7805e49e48dd4533a60e01c477685270da208dc36784c509e24c6c02a8f830a663ee4086804d004a023c0798f408a674c1c3678071046e4bdc8058eed263601547c1831104ea0e3c2a885570a4e4b6481886b50da213142789019038237c46f7917f263e242c48c88a7078e0dc4079902f1e821aa498880490a6612da98fc6d90a4d45fe6f88def0b1645fc1b8919d205d4c6e9838eed2032070418a852725b240c435a9309907a22d49845311a37e182408ac1150b114b6629386d1260e01c436784c509e208dc776901903824bdc805930f26220c448168f830d66015498d92d8a60f3bb480c85270da23f749859031260e0a92985c5b326154c1e03986cf1dda3f7402b901903824c1c03c931da4f608dc97b900b1dda37bc0738f83062248bc9208202a60f149c36880730d9e13142788237107a22d44879307263720f445a890f252d49262cf9248a52f149c36b929b0d1240ac81792870de220a4816431580f24a5c18a530b872a06a449688b5261524b635a892ca63308cc1858262a62f123424e5315a5ee09fc80553138466099296dc2330d6e4b6a95bd2a503ee032c95b531186264c3e0378237075a4882986c6b70466099443f88b5125b243c496919aa61720f44289280a613243c36c53078cc61b6a957c825255d20e602b930510724b228c6d1bb0dae407c344902f06fe4632982c02b036e01e2981d0310d6a1b62980c0d300494bf681692fb90524be64858919114e4aba97bc0ff1dd94bc636786c7200240b494ac23325294bb635b8872a5a7024c30452ad8d161acc36a52338de21c32814d23310791e8e3a291a48aab1e9c03c4527a052155497890290aaa149c26386c30f463f7403884d1203e13142dc863d05324ab480547a38aaa40a43e7902f0f9240c43b887a30d7a08cc02f85b3073a1e94494891910f60992964c10b034205b295ec5bd25914ab6814869f0a4e131c6f88def2559240e43f866f116a240a956c0e901ea3e0c7a085510092182429984b2a4cb155c304492380e2170426247a38aaa40a414390008aab40a4371892320021e8c81886bd203240a43618527098e155403384c5255a16c411992650f9640bc3b887a51252246443d92bca4cb248c80087a320621af480c90290d86149c263855500ce1314956823320664b4c7dc803f25da4994132805f1fba4bd60e18088a5db06fc80c52d3a066248c80087a320621af429384c720521b0c2aa8067098a406495682330372499495ec26504c201747c18559205a0c149765265a032248c80090290d86149c263855500ce131495688751262228c1e4847325d9476602f9264a36b18842d447a38a4e131c81487c1205e476480c86c30aaa019c26285c11fba06b4491900100be1f1481992ad0b6208cc3d186bb205a15647c1829b20160c0c239825f236a0f2262ad02f20323ee41c485ab06e231523d1c1ad00be08cc132887f116a23b432885da8aab248c80090190a4e131c8148eed00b21e8c00880711fba0e442aa90310d7a16cc26892b524ca407c8178fb90d3e168c25a45558f4600740088eed20521b0c29384c71be237bc268901f0d3e12d425986210aaa16dc2de87ab0c1213dc34145558f4600448148eed0a4e134480f869f098e12d425986210f8240bc3e29033203201c47ee81a9124640041c88df11bde13d495e85550cae18242cc8fb9071207441b88ac90b962b1a95ec059046640b435d826510ea24c4451847507911e8e77689232002406481486c30a4e131c6f88def098a07042d892ad0c7a) (q (ReplayFast.packedGroup 6 0xc03184c50d8e40b493a90310a4e1adc1d68f8300ba23fc805829724d640621d6c16502d2000c03184c50ce249d481885270d6e155c2a88205075a40641c987130dae241c49988c10e8a022401f88eb1f711d16001816903860bec7dc901f22fe47721d6c063038e0f6c93642059bde05a42938df10d121a2c8178597203d05960b4800300c637bc0b29001046e1b3c1d6803f021a070c01284b92472490432280d104091bb692a8623029d0eb60b4816520021b3c376852709c6407c2638fb90b1e4794460893311ce17742d8883b203e3ee42c7800302d2149c35a86b3206240b4142930f075a1d1462a87730f791276001810d02d200fc293868b091a12720b2c4c702d2138c80f82fb0a4e1adc376868b0006018c6f78df10972059401f810d2472064c231826500ba45a47c1858b01a246c40a78025087a4432132c6b7046614941324165898e05a4271901f0a4e1adc0b246ed866a40040018169071e021c031913d0d9e08dc25c81912482450219ac16909c6407c26384b90a4e1adc1c781690006018c17d8193021a059217dc5270d6e000c0b481c302cb20ec7dc40039fba20fc80c81a5107e40647ee800302d220a402d8f830d9e0a04805816500ca131431e8559205a0bec29386b31bde05a46f88335203e165c817868925f21b4a19ac527099e209217dc82902d201940b285270502402c1c7913d05f602248a48043099e407a17dc527107e40647ee800310521b3c0b4806502ca13141ca90310b6e016c7c18559205a1acc31e800b000237bc6f882fb1016133c7dc901f0b2e213481786d30b220dc44838847024d0bee41f90191fba20a40b48165072a40c41408335201505960b28527107e40640b48fdd0006131c414805b1f060a04805855925f905962938fdd000605a4271901f0d1620fc80c84c710520e540b2903122ce021c140858d0dda40ca17ac2f5080a0bea2cec5f10ab5000e414816900ca20fc00184c70b3a149c267901f109f010c044459d90521b3c0b48065107e000c26384c50b6240647ee891511d23e0c0fc816f109e23e4454828125fd165e02186a923ba12cc2ce859725dd23a648a8169107e000c29384cf203e406441486cf00ca131c262863d1bde37c42a88559205a1acc4748fb92492477434282810da64be4805480b8a4e1b44367816900ca131c267901f1bde37c42628043050216dc40587b9227924560b4883f0006149c267901f008620a43678065098e131480c8fdd0da237bc6f8838f072a44f481882810b6e402c4748fb910164a22476c7370ecd202e26386cf098a18f440586a5046e0c742a880db01a61d9c3049249004a12c4094861d23ae17448ef48e9907e214608c81ce909b05a40218def1be21a1442692ef096521360b485270d0a1a248ee859d205d20fe0b4828510533f740d38fdd200220fc4268f830a4e017c0b4882909c6407c34584c70d6e08cc428900b0606479a428c169052e20fa24ec49d2522162c94f902e909b017c0b4882909c6407c29384c70d161adc426900b0ab2229c816482982d2017c29386b7046620a442881c91f72042c426900b11da23a2487c05f04664b24931926691db017c119830324e2498c13148eb82d2149c0138043203e14ce267853290a3017c29386b704662134805885111d33e0c2ac902d060a098c43fc87f116a243c48d872311231994369485182d2019c970484d852e05a241fcfdd2002017c293901900060e44263926f10ea21ec4988919114621340d683c91052085c0b74829905205a2001cfdd02d2149c80c81ad0006400411986b70722499c43f88b511da243c8dd86d7203e1a1427191dd0b161774414c5b10b6649d4818400382d20a0400146ed8f7e40ba001c6cf1fba40640d6852702d2019c805800310a213142d8833520621ad41ca92ae866b1b3c0b48067098a16c42939019046e06b43dc87ab227a020417e883f205a1acc41489051212242c49889271232245444888e901da1c8c2ef84711f061bb43778219066a03e406d80d30d0640ac1608f41175e1c1c05e48518006021c0b44825a5f6149a001c52720323f740d6816900061ad42d98395104a24b41e388b506be2144964816d1f72042401f814f0b16177447488eb123223e4485892b2335000e80586cf02d2019c8188003098a1ee489e914982d2149c04492e1008600fc7c1901f1f720c7441d86b32059000e818852702d2138c80f901920163f740d6806720661efc817927b227a021400186b3205a20fe18e928880070bf42c685270d16123411b8fdd035a05a4033883b23763ee448389051216488449989311232230441f88e9252212642ee8003006a14040b18f41019a3e0c06d80d323fa452454b527b8a4e1a2c1c786db24433f740d692f8a0674064805903308e6197c244865115c1479601c8532a31b1ad4292927ea0531a949664eed86be053a47fc23310520c148f248db89ea14fa453c233060a479a425c63f234920ee01c91bb224614ca389d1f70a4b478c36b449b8c7a170a18ac6250e2505a6776852709b605a213ac93911b505a6776827520020164293827520021adc24d8eed11fe3ee40b48fdd0b7216fc425901f0a4a243447c883b037a0c52425c527037a229a0b4c2752002149c35b86d90a4e3bb424d827520021adc0d582330b622414486893111f2) (ReplayFast.packedGroup 6 0x40947bd8f7f00be0e44132868b09c63e02569c1ad072a16cc5695155811640947ba8f7b1f0a0a5c7bf86b700fe021c04284c709c63e0441291bb1ede242c086918703260e3c87991690b16053c1af81bf078d45262638662a283191c86e513fa27244f648386628db343ac36c50f38d160992045d0f30115443e0998116a1eb1a2436b4931806a24c2879c06511fd24e634a93168117400404588f90005022e8128f85011624e47ba8f7b00be49d47c488f1052e3dfa877c5b32029432602190398d3e12ca81bc0432067019c044503188724332817c45d03fd40b623181fea0570d4c08b4939800640940339193127140960778002a0470d5c08b50218c4a07ba80fc5a70bfe14ea80dc5f90cb11b6e25984b10d5216a236cc9050cc71b6c33186d8a03318ec100500b8d4a236a801c5a321dd400603391929fff191c1034fdf89f202627eec64504013f6e7ed839d20353ee61c883931fbd3e0e989882910f9022e031808b002a020447a4f41a2462e6279ad1e3173137c627e855a9bdf01749764c558d6e098a5ccc68b0da924ce36384c48117022c0318003126625160e38088927313547c2493381de3dfa498c50f238924be3ee87730fb524b635284b29257043447a491992322bb2494c81f0911249e4108488924718ec86e491d9022197a48dc61f03dd022e031808b0111246656c8915903a1222480c6870da523ee322846b21b9003e424800e841b2b8454d820d151123d60c7819308c605a632290dc8117000c04588f8819b1f2c244408b91ea070c0cc806305360a04262867b0d8e009427e855b0c8a065c1c780030776131419a86b10cf619c43638169004a022c27e80990ab618dc48088f7019a209447d49018c9e40a425980ad120213547c29003206e40d402e931306161bbc9744901975a082c5ac48f5800623d447c48ff8d9e131247cc0ef020a3df247ac17302e2070c001829b050223e447a88fb81de3dba47ac0630006193c47d88ff2042132447a48fb8006193c26a88f5098a0cd43588825204a0e4c7ff48f985020a6c0b9817111f223fc001864f09aa23ea47fd00307260cd481c48fb80c6000c26283350ce21b1c25991dd09ea18842ad91c10c86335c66d879f01de3e2247cc0030c9e23d426a88f781de3e1247acc9117324704105861f1681059e35b816691e701a493648f18d6e49aa477c235247d23ae0ed90f4914f1adc45348e98d6e1b62389c6b70e25235602c91b691a310c492848cf846e4552466c7e3219123061c992b4917b016497948b580be4b72458c231234122be312910e847f08c411f424584620912121c2310485079e0eb81e68933123424c449f891a127a456c3bd21e507ee0ec81fa84cf08cc133425f8466097a131c23304c5098611982609153133c8f2485d917a217241fc8fb107d226e47d88d0900322d4400483d916a20f2414c8f91051225e48e88ce908b2474422487f925e225a416c9391059209e49c882690eb24e44664841928a210242dc9451135213e48c8928909b249c46a466f920219ba2f5c8f30bd5211e47a85ea908323bc2f5483f91ee17aa416c8f10bd50ffe45883fe905722bc1ff4827915a0ffa007c827001d20a6415800e900320b400747ff83b64b7a3fdc61f24011e8e11b92408efb08d492542418d26090237bc7df227d1bb601b8f348673116c19c466583b6216a08bc1df022d16fe3f0877c857f08e415f45978fbe1fea2abc7df0ffd149e3ef880083db076c0f641ef83b607ba0fac1db03e9095e11a8256893b1f8c37b435d84760d72100c1dd0401081e0ee820683ff07740ff43ad8c861e8a19ac6cb1245030e3ef80c285f701cc89e40cd9f023ffc811805d061608cc131887510f224c449388a310820f2410b80cc840b14b42594169882610341d8416582e20092001c00302d20a1417d90188007149c0b4800309c6407c34584c720021adc0b28199107646ec7dc89071266230417d9019093a000419a82648007400417d90190a4e1adc0b2819902d208142ac902d0006407c26791bb1076241c7dc893311820a5c24e900b000223fa001c19902d220fc001420580063e0c1d685bf04090eb67c1805d0a4e1adc0b4800300c6131414b85570d8e402c332902d06064ba497842fb837e0596293816500060bec367892320621ad40b48063075a165c80f84cf10764b947dc459782ca000c367892302d2018c26285bf050a149c3688def1be2165c3ec43ad8a4e000c367892320621ad40b48063098a16fc1428def1be2060489e9283203e165c94542fb8a4e400435b8165000637bc0b48df1075a16e42df82fb2032071c4148f830aa21824423901f099e20ec1f38fb9007e0434376484782d2000c0e38165107f018c427482982ca081602e8169040a149c35b8233052e402c18192a085f7000c29390010d6e05a403182fb0112010c01f901f1f722096267883a85f7000c2df85c11bde05a42938df1104a165c80f84cf05f520961dd852710171b443ec455782d2000c03184c50a4e1adc7c1829700ba402c93e92f0875b05940b4800300c61314363902d0ce249d4818852720021adc1d684cf203e010c25984f50aae3e0c2ad805d06161914405901910fe47da405c1c707b606422abc1690006018c02192750a4e1b446f78df10aae165c3a2c089038e1f621d6c16502d2)))) (q (q (ReplayFast.packedGroup 6 0x206c656537784162d1a9bac247070524fe35284b4907f20fc49f48dfa20e1fa2419c83311bd4dce13783aea6e30fc457550fb8c3e43ea9b7c47921fe1faa89bd13707454db69868514a427484c3fa536b827e16a29b4c21919554d9e30f8665219a0114055812900494d96216911d0fd14d8e35484b2a6c318dc9afc5710cb14d762c08116a6b7187c99e535987d64d5e03d81d2a6a704dc1c3534b848e0e1248cd34b26a624629aac4c10d054d4e10c8cd926a30d1c9a7c81d269b0fbc244534b9232207c9a4c3ef068612229a3c13f070d4d160358024a68701ec15453418b124bea983c675260d4cfe30f881f267b18dc32d49198422246457653338c3e4cca48cc21112314cee40e848692330d1c23783ed12314ce61f68926a66f0f8c244533588be204c24353339042495a998c63b21e14cbe22c83d70909447688e8376a65b104c179532b881a0bca994c14521994c9e88b87e8929b20fc4a653258f3e1fd2991c81f26354c861a788aaa63f18d432d40a98852183c054931d824a079a98dc61b0cb54c560f3889710b14c3644d893ea6170adc3865309809a24b2983c67d0e194c1630f9132a607187c0f943d588b20f5424252ff8d324a12896c1b90b1e00e48969316a00313a48004f1da5260dbc78e52fd80764a4c8989290a5f701140a881db03d6182286fc06921bd043e087835ca44301ac91052f988520ab497bc6b700b2315498992f3869e1134978c30f111e20aa976c6390aad1e9e01781c10aab1554948453380564c143d385329273164c49c52e18d6e1b5a96fc8ab11020b5a96ec54b0a7d4b6e01584d120fd4b662698b98a5531ab49544eed8d323bb296bc64121b91dde3bb835ca59b461c1e352c9809212c295bc68d25091bd6356804f096d0afe37a82bea56b00bc03c52af822216228bdc68d0d6645ec94252a9809e12d2424c84904854a961858c5491df23bc05c52a189be081294fc19d00f14a760de8078a5331a7c2758204a0070134801420580920812932c897108d15462a89264a52b1aec94a529386de4a4a94bc699239d4a4e34b8242a31713dc24e50b786a20eca7d4c2431e3b462c1e348499092049a002d0b7000a3c742a680e71f5142de0028f1d020242da945c4e109654a2689291cea50b00cc16491cca50700e41b68242a4f7017c1c89312a4e3090c8b8d1710cc549b62f685c2a4a305d408b524b8afa48b224dc57d093548fe2fb8658a3cb00ec34c907f06da4246463882f048541fe2c79316800b42447d4800520fe153408290b6a18f0db48de90c1a3160f2a854d1870795424600280ed20fd414e23891e4a07b010417a4ff98d32473489893169fab45ec4584f35881a0bda002c00524a124c631e92c6800b00147ea829b052e0a348609091207a1adc34691bd02cf45ac48386d2800b00fc0028ff90386018c4988089098e138c274828121823cd48294005a47e42dc4988fa903f2016c01f84e705360a0414b828d2182414c848903d25b60e440b3868d10ee0014132916b099e090c854836f2006431a91fc93101de3ea27b5c6450bc524c614d90c11ed642a449884cb24f524c67b590a9053643049388931247e49ea7b5c4e300860a3481e829b218249b47b580330d1a0a5c848828120a60184044924b1faa400c0e190c71ff20dbc02f824321da4b6a925c29721220a6c860828d207a49c48de916b120e492c26a927b8a9a42da424c84910dd24c6498829b218149c635b9250926349b47b5828120a61adc93890b7126244e4483924aa4e30a0414b828d207a414c848806109ce1a3435b808924e23f548bd91bca4e3070c7fc805f072243ca936c03d0a9a42dc1408297051a414c81e86b724da42a42659262a4db135434686b72122018436a8907121645ac8c391bd1faa138c8018089218e06640e1836f078e0e447fc526b826e10f4933c6252199498e01d868d0daa241c89c916b239e473428082c124e549461409052a4970a3481e92418d1a1b5a91fc03d1e823daa79ac08521523ea479a907f00ba1a2c35b8297212243cc41286d707223f544838ff9038644e48b5810d051a40f4776c03b262e090c2c58eec9e6b1adc79a454380b24c1229ec53d0be2150a91cc70b0ecd488618e86c922a5479e012818301b93d067a08930a3cb06b41e448f98f7a161c3bd81168117022c001828111f1478e1ea8480a363221441551a186a20e0a8cdc2bb0d05463608b8024a2ff0c1c39151678d3648ca2d1c5a3096d45569048190a04b19e43864f8988ba121a7c3d20915753e162d2814e82d311740b44f818a1a47127bfc465083d3dee02f92da9edf0dfc2d248f7a5ae22a236cc39d0b66243a045c08b0dd6000c47b86d91edd3dd630d85a69edf3e14078900c8db323dc150808b00063dbc26384e30db23dec7c0805f0d6e1a2c8dd918d04ca242c7c491610f861f1c7c38f8b0b1a3dd236cd02500b61adc36c90090d1646ec8c68265121640548b087c3202616343e390171eeb19342f0815d0bb13dbe47b808b1ede000a79acf351bdd3dbe150807f010e021426384e31efe3dd47bd8f810d6e1a2c4128f6f021a46241c783cd04ca053c2c591689eff3dfc812c0f11ff93dfe36c8f7f20111b6636c8dee9eff1adc02e868b237620941328905071e43ac6f78fd923123eda47bc00311ee455414b808b098e) (ReplayFast.packedGroup 6 0x101c20c82f71302244c6dd8e190bea17f43038603119a009c6a38d050d26473443490eb0d8a352c02c92948d8b1bbc6a38693004e473443689110dfe45ac48388691bf23574362828722a61c749f894028edf03a46a0471d9aa6351c1188017080e1054026869f1a860e0c341836d0ede273c5e188fd0d721c746b487bb17b137e635984db0da92f16203841905ee26044898dbb1c322f140ed81dd280235041838b1904162dd25e2c5f50c0e26040218541080e106417b89131b7638640f081dd178a0904436891125aa038c06e8d82978b010c0f081dd1bd6144c5e2830701ba35d26ddce191bf21a4c6b2824110e223146dd804301ea34ca6d0c1db1b4136ee6b280270c0e076c2fa85411cf2144c590849f01ea34cc01f8db3810236ec08f8aa492272604203841905ee181c0ef81db0bea07848c2804b0a82244c73c8d651b76144c1668da183ca2c82489c5f50c0e07840ef91850a822604203841905ee012c02081e103be4614013824d25d2244c07a8d2292270b340ed85130d224b545e28b2117a2244c18288c5239e127c0928da11a1a09f42698db2a5d31bbc02081e103be46140138d571a0a4ba46a5827d1aba134c35993f32536356c48391391f014ba618286bb00b24b76974826293034ff44c04e19a80a4fd46b04981a5ba2604203841905ee077c20781e1004a08dc19094011c324fdca0294071ac1501616482cd1be93866a02830706063862a02c6070bfa17d43018d79060a3642a00c1e103ba037296ec981080e106417b81df081e07840ee8e3b1a9e38fc6f282cf004a08dc1908e0727ee0c2c06e8d7c9303101c20c82f70c0e077c2fa81e1130238ec6a793fd2802150401282370cee4b72a00cde5059e077c0f094050a22144c7198e2d004a08dc33b84b309da13ac15153fd83be07849fe498183be07844c093fd846a00924c0c40f080e106417b93fd0ab20c7ca0081df03c2501c4c08024a80f352c6a08d4706060b2c9fb4981880e106417b9401059a501c4c0856b13c126060ed82cd13020294a025407880e106417b940127fa19dc30385f50a7e501496e9402a80b077c0f089d70049500ea0185110a1a355aa01cd5b0a2639b2a00c40708320bdc0ef81e1004a358411a8df50592076c4c09401014a275aa00cd610c0e17d429f854f27ff038c6c652dd8c0e17d49ff92dd09654ffe27184e105454ff60ef81e127f708dc01253f982ce22c29fbc1df03c2272c01253f58596351a9f9c0411a0a4fc6074854d1a81434611790d08e031c043838682a7df1a9435185a4a7db19043dc818b0b854fae11c8237063d025e3118097011e182420481f2a7d306140c48024a7cf15f42d353e587024f429f1c2b906494f8623186410316178a9efc6290c5633129eec46302f207fa9edc64102f608029ecc64102f6178a9ebc0ad00490fd605981f485b317fc2fc85c285ab0b641fa82d4a6d315ac96350d1844a08645854a93844a262a48cd0d10da90ffe1ff8a931232085c9b453d58c86155a87cc425065a43e29e9c67d0f294f463558256864f1ec431f855686470c9c2068322a79f18f40ba85c2a79b04e43ff442f887a10ba9e5c80f0f621bda9e4c06d098943e615682d692330ffc549891921f24dea9e3c57119594f1613483b4a787205487dc73521f543e654983ff1232485c2b890f8a77704e42d3537f82fe074a87dc4690a4d2c3630f90fc924f20249b749198416085c5a3482b90424dfa1ffc91915262c341f583ff27722fd21ffc3eb07fe4ee44154867855a0cbc468482b9056086466c482b87d6249c6338435041643ec5ad43ffa776207c9dd842907d60764244832b06920cf461d820b0196114c1568b5b087207c430f93af07aa334c8668cdd19260464319834f11560ffc415889310ce223c0fd830d07221e1c1bb53bb84324eea9e0c3eb27714efe09493bd8b0a045a9ddc3eb19b24ee61a48914a23f116c88f53b7903e4c7a9dac45b08724ece1f793b2a7370fbc9cd53b3903e12129d8c32b1251495e31984570f3e495a9d7c61f10324ea29d6c43507c212129d5c33511fe0ec29d4c6390cb54e9e27e8098885f04dc0f640a9885e02a43c3885d12824e529d2c41f069a0ab496f53998ef216229bbc77b021d495e0b187f921b207ea586ca9304222c325d7c3e309092c365768a9304322074549821104162bac92b8a80924f0d244934a93975e4ddc5cf881d26ee2e7c5868a93175e0fbc9cc4b0d975e4ddc5cf822b175a208410e8b0d24af187c92b53a38c36495a9d0c61b263d4e7e08c81eca73b09a4190539b887212129ccc34909114e5e22d8341090d4dde111822f26ed4e5637e86150fd94e4e31c88110cb546b630a91aca723187c9b0538f89ea14e29c6c34f0f0e4d929c5c6e705514e2631a865ca70f09c491d466f905219ba9c2c7090e061a0a9bbcbad161a187c9b08bae92334ddc48c9385045e2eb29c2c919175e4e0640d937f8ae2197a9bbc91926fe2c349bb82251759478e22c91e2a6ef24649bf8b0d173e0874549937712530fbc494537792324ddc5cf537f92322e7c9bf8a932702187c1158baca66f207499b5383885a1e1c3f4538192324dfc549822b175a207c92b8baea6ff0fbc1a18489103a2eba9bec24706a60e0a9bbc347175d48a61a392289233246410b936926ee4dee30f933d26f3)) (q (ReplayFast.packedGroup 6 0x50045e14085810a10642078bd10a9a0c925e8c54b01092f0e0768d409153076c0ee91fe8b5b19dc01244ed8d4a010c2768bd0810b16b44548237136602146ad86070bea14ec04f841903be101c0f0828504f60bc45e180250006395420381db082a00fc6d783831b420db40528b1a810b027c07e808497b344c48e740858b5a22a411b89b31aae07741448d5d09962f6404283fe97b3077c0f080249787356c16480029303060437f48a992b622a404f80fd130126ce0ef81e1008600924c0c8a9013e03c46a0495b8832103c0f081dd01ba24462ac83209153356c07c809e90db0bc433946ff8f720eca2d6c5ad013e256c04f89110b5b1bfc4d98419080e22a4362809f130203fc2a58d05013e106420785ad064250045ec45ad813e152c362869b0eae341438781e103be19fc01285ad050e341404f827d1a260b243e5886c8b5b34cc20c840f0b5a15346848325060e34dc203841504fa0a1c6898d1f070a0b241b78bc28b5b348c69b86951a661064203840f0bea10543018d1706420c14a008d0900ba350c02582931a1a16b41c38c151a3d350e68b8d13250a43b494a44739a3e101c2078d3d090611cc6194c158b260dc460a4bc587a20e1a436cd1f080e103c69e848310d92a9687682629367027c6ae80f51a55263e02593e491530bc40f081df046a456a37fc8a90dfe027c26d895b978a3412454c6ff013e136c682854d17b11bfe04f81df03c222a437f8d051a4646144ad8d128dff1bfc04f4967809a49524add171256d244607989109153027c34581df03b622a436b8825120e44e48b586ff1a0a343401a92ff262e4a44689858b1a6e012c1c08150915344f435b81df03c244e48b588a90dfe341468b8d0d25fe08dc689804b00491bfe079810327e2356a0acc6f123d5027e6a78aa50dfe027c0ac8951846a08dc150415982b21bfc71b86c50ede133c6b48dba82b3077c0f080850049027e1f886ff1c6e1b140ef81dd013e063c0c6838f074e0ea47038e4702b236cc6a1826517f201644838d1b2272352a0acc1dd1b76055e25c83fe813f077c0f08dcb1aa6055c04f8025046e381a0abc1df0bea180c0f08e2d029636942d3858f034225b4012414b83be076c2fa860302963dbc0a4409f9b961bfc71b86b70d8a354c6dd8d4f0832077c20381db03c2461401282f11bca00cc04f81570356138c68d415792b6028c4a9409f80be08cc0ed81dd12ce25444c789d51366027c0ab81591f0536ee26384cf09aa38b47198d658d4a2f426a9c6ff1c6e353c6a98e071aca36ce26d84cf1a3635a60218e2c9acb1adc6a18d4f0dae241c89c8d4b1549354e1428aa49a97010c01f8e2d115236926a1c68b0d1a38b40278de497f31ad436b4bd18a5612ca590c4cb1e811bfe0ef81e10dfe2c840124bc7838201e2590c6c5046a101c20c82f10cfe1a6c373870e8e23077c0f092d08cf319e438a46ff8dfe38b401386c50d3610642038b210e921bc45e38d1b008200fc1788de51b4a1c4434c858f0a02127c463882f053a4a0c7144b219642346c5e3c0f31a9d2c8637f8e2d1a9e106420385f50c06010401f82f11b4a169c2c782891c7e10640ed840f1c0e0c84a008d7d06162f1c0518b2e8dff1b146a78419080e013c17886ff0086346c27580f71c651bfe0218d1b0dfe26063ab852b0ce51bfe71984d70edd1b164c086c51a9e1bfc716804315491bfe3628d4f1c76260437f82cf1bca0104552c0f31a351bfe2fa8607092615043628d4f1c76144c4c0840708320bdc552804b0dfe09345e846ff9b4a076c59084930dfd2a962fa8607092615043628d4f1c76144c4c08027080e106417b8aa51a3637942898691048221c446284d1239d2a960ed8b21007e07946d24913963e02945f8476f83ba0ffa362c6c5080e106417b89810ede39d44898d2f008200fc6db8e190bea181c2a08d61154a152c744850f1b412a963628981122634bc0208df50ede39d46b08ea917f22a9474d84cb1a85351e2a68d8c954b1b144c089131a5e0104203841905ee1dbc73a8d611c3200fc6db8aa51a873a242a693fe954b17d430385410a1e2a925fcc1dd22f63a6c27483fe92271b1407a8d608edf358402180f31a5d1b164c0840708320bdc362876f17f202142fa8043007e181c2a08913059a350c2898bf11b4213242a58dae9a87010c6a180fd1cd9350e2a780e31b052fe64c086c50ede101c20c82f712262f142a78bd981c634225e2c0fd1a4d2a960ed8b21007e0104203841501020a745528383023a2f42489c6070bea34140218041007e150470c854b2806350c6ab85f50c06169c2c78bf89223040c6ad476f81ea1b143b781030a9e356a466c51309a6473a436c47317d91bfe2fa8603024a169c5fc46c58d8a260401388cd178a244c1658693239a21b448886ff1a66010c73c46ff92261a4c1658419081e1bbc37f8bd900864564a014bd98832103c6a34bc5880e106417b840f064a181c2fa84930a822f145ec8d479a0a03f48ac8d2697b3010407c8d46978b1a4401381db059647344368871122223145e28d651a66144c01f8b211b66127a5e2c69109261bbc37f854d2805244e489804f0086344a489cd23008237aa466c419081e1b1408180f522b2356a3ddc54d1d191c762a680028d8b1b145e281e103ba038c38e80dd1a111c7607a86c5978a) (q (ReplayFast.packedGroup 6 0x63c697407f80fe181e04f8d710c0e019c388460781ca35c46b2860700ce02244d983f10541063e34c818e8c0f35c48fd80e503c2076c05c8705106a1b143034aa5832e073a303cd710512181c20c81df0bfa103c0f08067098a00944ad831f0ab61d1c3d885571022204c2d6caa50b5935c6008803d010935960ed81e105de02e20c7c03b031d1dce6f28e2d00761dca6b0c93906e642426adce6d01e2360a697c00301e235d253dc03b0d32473241ac1db03c202e438580ba818329ec0608d79013d030653d89b31a5e256c41a80c09a5f0304036883492db07840ee831d00d6037241ac1031b0d1dce07281db03c202ec05c850105820bbc6f28699031f473c89891cc829713ac6b240c194f6039406084d709a238cc6ae8e2c8183027c0a580711b9606ac2078a7b13661064036831f003a381c02c80c10d86039434d85fd1ac24b3c03c8e2d106e20d489c90eb2522356c7218e3f0de21d243a386830ee61f2c2ab414b94f626cc7038059018203940ef81db03c2021401282991ac24b3c11a8e2d1bca1a646b88d790296372c0d58079106e44e48b59297239a14046c6414b846a01d414f8e330bfa17d4301814b038a169c69786590c9e296a0a5c1df0bea07740c7814b27ce369469781b712d935c634d84cd1c661d5c297870c94f70044042804901fe38b42688011010a011407f8da5008e37940248e2d018229ec14391e51c5129ee07f8011018201d43dd8dbb1c65089e113821b14f5083e1078a7e9aa71a6c37887490e1a02d4387483b8d324a0a3ddc011010a011c0ef85fd0c0607748ca829f07e21f241ed818d0b85030606084db0182027c07284c72052354a060c0c101fe38da060c0c11b42027c06087bb107626cc0248e6d1c5a03a42a68d829077027c06087bb107603940ef81e11afa46146b480031d1a38cc707868d1ae135f64ad8e2d01d2360a6b4c6a5254120ee0728d69002247ea3ddc0c1013e03943dd801100da1b146c847bb8182368441d868b0182027c03a87bb1c6635e402382a29af31b1407247bb92b603a46bc87bb1ae30164453483b8182027c4d980451afa03a441d8daf0a9a35c26bece330a9a039c6be483b9b4203a43dd86b3107536862ac854b1b2338cc6c3c0e91b0d1eee30385fd0bea180c3dd8d908183027c6db80c1009203940ed810301d638b46be85591c7e1acc5cc8907227245ac6d98da1017d36ee075895b1af903066db809f018203940ed81e1020602e46d091311b6503064d9809f00ea03940ed81e101820bbc1514db7813e03940818d609b67140429785351c6647147164da181ca0b0417788b11bc935860ed81e11ac1363616080c09ad314bc29a8e6c9ac3009c017802d1c5a379429a82ef0181357626f8d649ab71aec94a8263061635f26abc4df1a95354e2688e709a9714ac8b74d478b220dc45624d4385d614bc05f4d2f9b4a163c7164aa583b6077486846c58a5e47ea2d6c1db03ba266410589be8a67077c0f085ac8533077c0f0867f0049039614c80e51d12352c3628e75154a37d401d8299098e34bc94e85331b6e2a946fa80e51d120a642728e9b0d8a39d434c803b098e107430381df0bfa180c41b913922d64c5c8e782431162162c1af92fb014e3582697c0e51a5e3a22299c0e51d120a642728e9b0d8a39d426385331a5f01546a34aa59a86010469780471549350e14c80e51d12350c6a5c4e71a5d350e079829901ca3a240ed81e11ac2159c05d46c581ca3a2426f829985321b140368d8c90931a5c1b988488d8b350c73a80e51d121b140708d609a8707741ff8d4309a234ba6a1c0670531341614d82f285330a646b08d0501c23632682c0e50a9a3a22552cd6101ca3a242a680df1b190a6614c8e9b01ca3a240ee86c51cea2a9401e8d2f09a60ffa552c2991d360394744854b1d521acc3628e750d16077c0ed81e1017226cc012854d0582385411a8d8d1bea0174185803b15491b16024852d23f50c4620c840703b6078405d80bf008e0bca14cc6c501ca3a2418882991c7603a46a34bd983be07843b7c235008e009214cc0e51d124a6473a802f03ba0a3c14c8df51cba1dbc43888c517b20cdc91780e71b192f660728e89253239d434c81db03c202e402292db1b6d1dbe34c81db03c2473494182c11b6e011405c431181ca3a246b0854d1b1a0c4406f8d2e8d8b34bc188c419080e076c0f0829505360214179803d017103960728d610622157420c840717b21b14682829b09aa3a6a362c6c51a0a138c3b749b383be078411b807300491b162ae85f50c0e14e43628d8d01ca35848fd803d13652a9655291cc9a0b040469746c581ca35842ae8d051c761b140f081dd00da0cdc06e4d05862203946b0855d0832101c1958bd985e61b1630381db0bea078405f80b9009214e2188c0e51ac2157430381df0bea078402386c5062126ce0758d2e8d8b019c0368d2f01d63632188d1850a7247ea072c0e501ee34ba072c0e51b1a157430385f5013614fc0308bd90d8a0c5c1888ea91c2a26cc73a8d051a831aec5904d0585363a6a4d9c067008626cc271867709652f660f081dd00c20372093c61908661faa007c00f024d2f468b7852b05ed027e042809f1a9e03cc0708d1b00c235f204fc0ff01f203b468280611a81021604f80f901092f0e01d869917b24bfa042c09f010a) (ReplayFast.packedGroup 6 0x510e0318192a88300f4178543f88be1212a1ec015032550ee1398320a873131c36b543785520a840329222a6e7061c9b952a588d24a92a1ac7b31ac950ce2c69088a29f0cec1598467229d2466399919e8f3b1e6c3ce8918a86345c4582542f901e4e52a15d42b032550b68f7878880d7191c235806aa8570d4c0868382a853109c3f448038e66200aa13c0c504b20c8a8a7c737229d4fee443855f27f55096205835326d7490c86e47f3a6d61fcaa11c56f09e150860bd81cea83f18f447f541d8ff21c643b1413f8f2604fc1c452a58e821cec952541b82e2490aa0cc791049e0e22461c0c30e4e230aa0bc2bb257d50561268382a82709341c45411881a0be29cac7332729503e09d8382a81b1c2c179540b80c201a40e654098f1a38daa03c55f092a1462a02c7370ad61daaa01c6450e6e036c9b4540184764aaa6e5c17b1b954ffe38591fca7fb04dc9ba4255887609543c88384a7f7125444d8518a7ef18f49b453f58dca1f620b2c17702c9347e37c8d1ea7e72ef40658c4ca7e309543c88388a33f203c8cf53e78dce1d8a9f2c17126b9490e06b9242a79f1b9c1a2824705414e563218526a70715f492c536b87fa0c241d0530181b24c02880c1df06a644029b3c30d07fa0e92974c0d525d14d4e129813b07110fd60a083f4a6970a8403282a8a68b48bc008922aa65b417483187e520bd4ca632390f0a64b04bc0a08024a5ff18848795141888e11245c548cfa7d2178a035c8cf00d6450297dc3311899466e12383888833104c202841923354bbe209840507094ba60678024a5b7178c88181928b7f0d542df52d593ba1a0a968ca6f0d054b3e30a861916c5212e3d8884aa57f13ec24e52ab86a60092952c43b220244341aa8682a52f37e465e528b8c4212847b785a4a50704bc01251fba19a47ec0f9519ba21a466c20f5255889211145cd523b86620ccc5e5515b888e456a8fdc045017946160f990cd008a48aa8b8c80f1aa5456e2228c24a2af007c0c9513da1da090a898c7790d0544960aa83a2a1e7128429c50c98666302a848c4a10b5541fe323846b100540b63a086829b5f188c6d74e9b8dfa3a6a805c80f03290eb63d983ac816f10fc05b82f69fff1cd419d87649ff3118c20f4f83910a43e2699c345048e34cc1c14df9887a37e27b7c5ff0a713d0609f85aa9a3f0d1468f4eed867e1cac3b24ea98d061eb413983b08f6f1bac3ee47ad8f5a1edc3414e9b814e0b5a746c119069a0e1a744c7290e5e1a0a736c3e90dca0d147364e79887a433273ac56f0ed539b604382470551397631e855a8e571cac398868291df013c477471189b61c4204bc1db012d2f1e02c8bc691ef133c47b4e55899e43ca18ac01306292f163c98bc49afb13d46be4e478d664a6a326c9b30c99390e3448bf88a4b1a5c2924e3f8b0a4f3a71dc57d277538de21e93529c6710ec9a5454389b6150a716c059254938a601d8ff8807300e483f487380ba21ca6dbc3371b6d36863198da09b1b11446c64d878c6e361a046c63701191ebe32187ae9a37187468d4e1980764a5a70ac6112705383e26892aa927300e449c4e0788624e526fcc623265137d622e89228e470c1c3778722915f076c4574deb887207c26e5c6451b05168e35485a291ff01cc47f477d809e1df26ddc45d27b136de234874104da446a6d9c63b0cb536be86681f3011e452a6d2c14303e92f161a881451789368622b87f49b2309a491d4d8d8c5e4c926c3c4f50ad2156a6c1c46701b6081a6bed00b0a7535e621f93669aeb118c1a88179079e1ecc1d94d718e6a203c061418b831640b2046c61d0ad2195a018c55b0be2195a007c08d0062003a6b4c63b104219726b2c64708d6155a6b0c79326d5356e0bc8463075d354e39980c29a6f43741ff4d338826100c12382f29a5f0c84192808f2689347e21d83e7048e4cb49a547af8e7e1ebc2cb4d1b89ea15a429f4d178f621f5a689c7b10b2d34360359222982b30542ad4d09809a492449f4c558e721a0a46dc56b11b53056036922e92db1b9c3b2495b8f5e4afa461c46b0c8e030c2ab872d257d229e09791f8906b11ac7ff47bb89ea1824294855a8e431bbc390477387ee211a3abc05918a91c46345912525551c1689c916b1dd9168e02685a28d8b400431e84e90d3e477486486210afa4bba326c69f09c24a2c03984b52326181e31084f5249514d6031810d0386064a292c373048511ce292826285330e4413240c18a561c3204fc069032d01fe060807f013e349c68d853501e2342204fc5350832103c8ab8535018201fc04f80e50532181c3ab827d08e6354c3624473850e027c6848d1b1a660c1c2398d1f2532348c20385f5082a180c4d980450f9634342d38383182a34da303c299018201fc04f80e51a56152c69986b3136635a40228d23104a343214cc607018201fc29a8d0901ca345c02e8d17013e14bc68d8d690a96348c699864d053234aa326c68b099e229a14cc69b0eae1eec14c870c8c0f027c07280110d8914d6036895b0a9a25b403f80c11a66027c0ed8d271366009c0248045008e348c6868d130992163c34c8ff9262e358416088c3227234dc05f884d120e140495685651a5619343e58d3c80ff35c40ef81e100fe4fec03f895b00fe02146b880e51aca181c26391fb0a6a1dcc0f081db01720b0428086c51ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6487880c525e63282a6ccb6f043a2c0a168c2d119f152ce06c8322a63b10ac309931c89172c941058b7a85a30b442458cc704520fc458154958d461e52a3ec137219615e29f9c625026a54ca9bac17329b54bee97d8223042e2c5297dcb4f04162e9a874d0e91b19122e1688cc7044608a410b8b6f16062ef49f98ca128fa48248a68ced087e29bc663848b25f6313487f8c77026e5174a129374a1ff109c1de8e1521fe4742a3ed20918164324663848b06963134a5982ad2a1a23449358ce6a7e70b446638217177a08a4a3d8b02a68f1e4c9a351b19716082c599512582c65352467c17f00c2074a1eac641119d0b4616884370686122424383eb08ba4892168cc0b05a210e489283eb1bd6447c1ea946f19da31349f991b1194251f45de8611055a18cca6c8c77085e5254935809b0efe52fc92754d983b20ab42188787069e5204455952319ce224c430888d0c4a07ec18690cd07225472892c2d10872544c91242d18862475c5b7845d03ae0874051861916060fac6dd93ad091233cc63b832b067a313422a82ad224a075ca6c82d103cd449622a845d28f632841a7879f2a46227432291249b4b188c21f80b11b4954de22e8f6aa9ef0474a7b437788460ddaa9ac1130eed54ce05981ee9b230d5c6c849038466240c1305531982e0ef4612552f884e1faa88ed11d2a3d54a63d59528aa5b160c304552b8f561ed49c255298f6a1c02a39d24328e60092a93c585022e105c30451db8d96476aa92c44f08ae328aa91c2ad0852209a7c4c4391f1102de38580b6a43b0d2490e55218f0e2ed2a8fc42d0fd936461ed8d90aa3b04641bb54c7a98e3972a8dc013003e053aa8cc0b103e90b4e441882706d20b4aa8bc5e50fd5504e4308865104e223c1a694130619545621c951388ba54461f68484a97f52fc605550f8c8a076c8868625115e13d4881936aaa1b32841de8c76816b092405a550b84d20f646ad550987b60ec2a83c24b05e954161f886e7054d540e17886f10d4e1c32a80c021003a0372a4dc3fd069a526c18654ff8f624a32a7ec45f086e1982a7dc3bf07454cd621b834326694c862269320816b02d417854f986b20ec21bac34f06e9528e39b87648b3b17b42ce521589ce02220b5c45102d61e7c0ae9214a6cb4d9407e81031d994b8e971829ea6cb3d9407a8f1486b71f841ad841e82df1e1c308812126c905ae31794a2801705bc005816a8edb1db42a78764a9ef04845b354f5a2323852a79c24901020aa2a78c56b247153be3c192baa9db092c3ca54eb8f721f6aa74d2fb198d539e12480b505e9539601e80baa227117488952058686117421b9204a9c70574a6a54d78f3e22b2a3bc2a129ae0a9a18bc0c3062e23ea8d8d47718990d8e361868285a30db41b191b105a1536621494d8a8fb51f46128451189d0d9e1b382d0a9c311943d988130aad537e1a494dd903a487248ac34907a62452a6dc3571b21025618c8094a9b3214c42c88ab110a0d82a6bc04127a10d861fe836105a15356228879f242a3632a69c77f0fa953468a285ff235d533e3c787dca99b1b043de54cb8f1e1a0a1e2d187078953260238045070540b639d902ca87b5314a1e80bca98f12e42bc42d7884a0b5aa62c019002202f2a07c24d281d530e6c68afea61b146498691aca9831cdc9b454bf8dfa339aa5ec2b9015a3f7aa5dc5cf19811f9e16287e6a973124c28e54b78d421a741c4452f8a5e19ca864d0c9198d52d62be914589424512a59c48b1046418aa58c6a30e1d52be0378322a95b0ae49d354ab847208dc1905183a602460aa54c4fb2495529e353870ea94b09b419154a38f3e1fe2754c3510f221e3475451e98fc647a23a1c73d0e861a0aa50c187030600928c1c32327c609c401242bf8c42460a04ac095057d39d64048bbe87eb189421e83f48dd31ba473a549f8b0a1822a0ac43d028250529b5c64526d552761868155293709641d752839bf210f40ed862524d622bc18a92831cf1526611a823b07094d562ad84fb26a950963229424a92f10f40a08389008e07b2a47c0710325493e21882d7249e1fb29b9c46326e53fe61a88ff8a47748eca478c3085ab029c37e82d4a92b38dc20593aca9270a84154806522a5524615694808a370b5c96f88870bd2226c28d548f86620cbc5f5541384b20ec2337c6e30549097609d941284b7097412d866e8fe711344a1885b0fe622aa099c133070d205e22f8816a5ab0ab416847398c86149c39c873f25a9523640993aca9171b943ee54898e32467aa43d22f0022491aa42c45d21b9520e3108538a90310c4703924f1d3551fe3229368a8fb113422a8ca2a8f71914878547988be4e52a3bc32f181551d6373876ca1ab117486a4817902e4e529a5c0ab05d64d2c0125125a24a178aa39c1771fb94e1e0be9386a8e312dc37a804905e151be22e8484a8db1b243a345f98bf251ae0558098a8d3490c7ee47698ad61da22dfc5830f561e342df52bfa70a4afc341546781861f1c83f546586a20ebaa31c1a11dbd5186322945f8bc601a486e545d8876050405881eca8b724d44a18d8ca8b3045ca2bc5f70bc551560ee820303fd514e92181fea8a3018c0c6544f807a0222a26c5890c11003e2c8800ea897190c3d78c550a4d512615b92bea88f157c655541b8c8a178ca0d90dca88b10ec12981410705) (ReplayFast.packedGroup 6 0x21bc8c3901d88e20f2a7ebc1c103723b7a7abc36d06de3f5a733c3070d76098c973917e907b20f478684c91e2920f626b84d12141149e0168f1c893f18848da90db0bee18042bf91312316104c20683af0a4e1ef202dc7c50f9239a402d8e67093e1b14782449f8f8a1f2424f87c50f92016c94c8101211d127e0798f5680b71f243e2849f1e0a016c07f906280b71f143e490890f82425c24f8f051c1e231c41e802f00b60a0c8258f9d80b24a7224fc7c50f92127c14d9062893f1f143e4805b0f82425c84494330dc6127c8498295203a00ec94888bf118e43ac41786eb0dce0a24714904b0582448484a929500be0cd4abd449f8f8a1f2424f87c50f821f24a19908900b638a4165849f852a407202dc7c90f821f1484b90890d2a50cc7338e69098e13442648f05211e153419a90011f3a3fbc2a585b70b7a016c2a290950c120a6c831829505124074825803b252a21dc89c916b093e4a1453d85250a023d5c1608fc903d602fa836c7e520d955fe84490ad204e3fc4abf904caaf73fec7f7957b1fc155fe0d6839106de0f1aabec7890cd649eaabdc03b252547be8f78242aaf3069c7705433a866425aabbcc030dfa337aabac225162d333e2b18561199d55ce57d8b030ba22bb2ab8d46f07fd55beab781c109a24222ab7cf05035a0cd4773556d886a47d424243d588ba0f52ab5c61f03e955a630d90daaacf004c008808325e5538e1a794e2aacb15b48e05563a4124342ab0c3bd08f14f4e22b81faa79f0f9c9e753bb8c464eea18ac1db06294dd622793d287b30f649ba425d87ca09729f2c12d27c94b3e30692ce978b10f45e254ad8c3636ca292c0370a49505e06994ac8e7b1cf4a0b4d2fa95634ba8f3c06923cd4eae03893aaaabf10f4992940107155576aae8ca70ba62b62aaec5d70ba22b72a32c45118350d6e0ef835aa323464419a94649853112c22384451851551e11b9546aab710c43f4413f87d204fa928c12b24a15566236841eaaaf17ec302855aa5df168c977555580e21312aa9c6cf0d05554602484b2857b0af424e5179a2f21b4a95fc683056e4afaaa7c671098947d620584010709062e17d818b11fd094e00f8015017908e611a8238828f10d48fa4133887604cc1c283890476051ca1241338876035c068823504a6490ca008132aa9b491c29f510f8b02443a7fcc1dd1ff1552e99290cc847308e41795549a4d64342928c58524a12c66aa48b1d06622c62aa4c333065e2cb2aa3c6cf0e01551616582c91ec5550e8b784af222a1aa41c451c9a39212c2aa0c69f096954fe126804d0711484e2289213074954f6a9e8add0b9a32eaa9ec5d30b8a2b7a8e4c43d028201240f64ef79dee472407d81051d8954ee1a9841706aa5132a9cc43d28020e1c1c28235264954ce3128538907308d441c4221846a0882a86c4b3002e1a0a887c353221d49461a992508cf319c433c4b0b808612ca06ec01300220372548c22f044a2d1a113c64320fe11ac19a85e2844308dc14f420f844e083c1138a9104422c2a113c22d044d083e10a820eaa031a9425754e98a262fc2188c311010946360e481c723193dfe3ef83511efd53661128b3ea99704ec0959242a87f029458e5435865e30ba955c5452495443688692ab083d2dd6199833116e92dde4338b76a833192490651578032455a28dc2ad0a354f4e318816303f51e2e3c594caa65b10042ab52f3a28e07521d4c3a91f11488688b87eaa4371a8c9e9870ca3130d3ca9150c9842e2e4a71dc6231c75122e31181f2875710e4a1f4319aa021a0a168c6a704ad044e1688113198e0c5e10b8bbc85bb0eac20f409faa26027a168c48b05a210e422f951082270b4423586470bc623ec24582dd1f12030c6b281db0fbe0c5ca7490c9063210fc886841f0756044ca2e92428cdf0f9ca0c431785a21f7c245864701860b7447d8317244211ac2f181db231219bc217843d1a1a023c88681648cdf46241f8848b05ba0b4418b8647018623ec910846b0bc635940ed83ab0cde10fca6c86e30f82448490d950d05a2122c6b287a905ba3e242358a2f2895486e16e932c8cdf23ec23580c30fbe443420f866f0129462624582dd1f12486a18bd43505a10b768c482d108d6191c24581db0fbe4bcc18b88fb0bc610fc16e910d248653f6058813503d94bce168846b0c8e122c3ef92f328be178c16e846b286a0c9c0c942dd887e076c089810d05ba07b2979d189062e0b421d5c3ab25e54626168848b087251bc1f183a99aca10e4a37846b0c8e178c1d4945f11f6030c0ed87df25e6107c04a82dd03da0c9c8c4448ba9fa547497d815305a219bc2454ef7a3923b2407c8ef68cdf11aca0d82490cdd3b1ea9980fb02023b1aa99cf5501e63c02337cd650f520fc432390f1018623ec910846b283619bca25551d9332088c517466f810219baa7ec48b29fa0b42a89c01f00360372898d1310c1153661f894770fb9504e59d822318c10c5e18b834aa5e7044c1ae448b89161ce2686c3e5049a020414f4739998e088c5b7435d8ef60d72245d4d905a2117c9d68c7705a24bcc2458d6529b20fac244833d0c8e43c447d8d0d08be35943d489dd2a261ce21d9c7b328260ecc0aa81faa5e74bcca6c5513a836536e371808104a20a92979c3eb09120cf4195842d05a22dbc8eb8c4d03ae030c32388fb055a)) (q (ReplayFast.packedGroup 6 0x105c20883b111e6138c25c85590a6a39ec4128dbc91e70a5413d829105fa105c20883b100821f8c3f08235117f1f643558683013f1304479941b013d22968758411082e382471586b71ef637343318907227222941d88e49072647dc02e8d7f008222fc71786ad09c647742ac84b3232e324ca788256917f0004020882522d24a446d3858b1c8a0e040e19230914b43ac7158663120e44e47bd8dcd0fc6181420e85fb0be608d4365833523b6228c27386a70d5638bc71a8e3d0d1e391241ec28d052a241441e86631c7120f648288bf0cc620f2451c7e30fc208d435686828d1f1a3c2c6850d093120f614a827b1c260a4414687e30836181420e85fb082217cc30082350f7639cc41e8ea323b61a1435386ab0496169474e8ea10b1a4a4424c80350a0214346af8e8724e6139c18f8d8b060630da41ec29504f60a3414887bb1ce612347098e5b0fc61f842088417046a1e5c35e8393076220f434186850d4e1aac74e8ea112721dc46da88a31d3e229445ac3030ab2362a452ce1307261af4033841b0822098443d884f0f4a16c449985350ab2021c6ea831f035a2aca451c3050dde240a41ece130726106c20886c706423a7c1828c1d097a021c6118ab30b6606e46ea85351b691eee7098e5b0fc6106c30287e1083a17ec20885f3082e08d435684e323b61a0c75183b10d8e0e4c1908e9f060a30723c4ce5f09da395a3bdc05d060611ca364c6a92ad119ae21c81ec8b7b1afc36482a28b6f163434a878888e71adc2394487886e0d1c24345638fbe4a92293c5e307fd127e235948c880f18ec22e85e2848b13d48be415b805e1a4498b414b806e1a5c12240e980b61f043e284c70296056c074829505360a248269055200a412401d836f25260cd44378fe5230e06b480e40e98296131c3e487c52ade1f140a5883d02b603a4203828309a23bd2203c7c50f82016c0a5815b107a03a426885bd1e463bf4778803b209503a68268f0d0506153483880e91f45056e3e287c10f92016c0a584c7080e42b40ad829b051e55bc7869027005a0cd424f8f1c82b7056c85084c720e215347d183030a4e03a47864527837e42b414a902706de0cd47f8854b23721aec855449f87223fc2203c4c7066a1f1402d814b0f921344263849f080e0a54147883d2ade3b9c77e854d0722017c769830304be21ec8c383c908e23bf224fc7c50f82016c373814b0f92056c268825921763fec791854d07220a6c8008fab2102152c3dc83030646309a203c7c50f82016c0a587c902b6163434a84d1080e00ec1b79293093e21a44378ff31dce43ac490854d05361e247bc8feb0cd621ca203c7c50f82016c373814b0f92056c12c8e051fc2380c0018ef1072215342a4829b20023e2c80b854b0f7216dc18185450646308430486070c36531a0adc4c70aba20f414a828920020cd42d8815b099242b4813957f1fe2228c1c8805f035a19a49478f1c82b71324826414b8dce016c3e487c10f8a052c3dd815b0a4e131c26b84070b7a0cd42b145bd852a09f477a45638ac60a2471186c48ac7135c77a8ef10c9a0dbca9f804d0ac5149e8278289050641dc326804926c9127e0d684f682b71eec0a587c10f8a101c0ad849f1d2e380c26b82951a79127e3e287c102961eec203815b098e0cd424f805b0dc61b040d6852709ae000c11a92a922de0a3c2c5907709ee0dc47e785bd098a01b40748fa48a4f1eec36287c50f82052c203815b098e0cd424f805b0dc61b0478a8ef1046a4aa48b7828f0b163bf427b83711dbe149c2dec7ab0b7a351c34145278d8a131403680f11da513de1c883c7114613dc87588b4880f42ec75c84d70d8a3c8a0adc05b0f8a052c3dd84c7066a127c1c886e306de1a5c0ad84070d8a272c25a858b09ee06b41e344f7914a228c48f90eb2af9127e7f98ddf09ae1b14773415b8f8a1b043e087c90dc6131c3dd8259047a016c24f84f70722056a27bd53f071247d41c29191096a12cc2cc84150ef6188434184f70c1216f4a2587bc82b7016c1b784c7066a1eec0a586e70dc61f243e28d6d2002272c25a84b309ea023462c852702b6158c9248415081e0eba2b1cfd703a22b2a0adc5630c8a2e4c639815b03a62b22293cf15035a149a6b6c05b06de1b9c3dc8c589a8f13dc92449cb804e01347eb8f1c893f08f419a823b003a005c26284b509661ee430384071d72377c1c2836f093d1eee0a584c700b61b8c3e487c10d821f1420487e10fc63aec74c868309ae08d411b94991a7e38147129001066a0dbc3dc8de1093f0e444fa414b898e1b8c36087c52532153424f814b082210243f0841b0fc6366c2a586832a1a3acc11a82370a560be47028e2506523ab4167830b1395052e24f854d098e0cd494c805b0f921f043e2814b1d72377c6cc81ad0f7619347118d471a7a0a6c03380849a8f0e4401480e91e3a39341478e028f77377c0d68eb90bea180ca9f804d008607446e185a91a8d052e26387bb0c9a052a3ddc4c70a92153437387c10d820044026854b098a16dc3dd91a32ad215e224fc54d25321f146b78d6d1e5e1b14766849f1e8e0a0c0748f50893f4a643e2805b098e0cd479e81ad1ada1f047b68d6f04b20e440a58027009e3c747a1414b8a920cd437187c90f821b043e284b50966052c29485212492436c8ca801d0a96127a825c36f2526) (q (ReplayFast.packedGroup 6 0xc0c35a821f114a1e5c14785dd068a22d46e48e1b00ae06a43a987510e9a384470b84d90d0e1b543ea890d131e49dc6d1802b00f122d602c84db11e1177629a85dd0d0e375c45a8e168bbb1ad4369890521d61c4c26c92b30bba386a389c6b50da622fc02c8712917f243493b89050cd237241ca81a90b664a022eec4d30bb914d63f18534916b01648fb90eb120a21f493b86b5035223541af84db0e2601e4079929b0d0a009c12b82e705ca358a2eec6c711461772452c28f013e34b468c8d1124fe43ac482887b109e0e4c35b86d30cce22fa29ac2e7294d0c0e10f828f013e0c0c6968d191a2234ec35b8f7b0d9643ac451890523763492181c7e30c0a10742fd85f3046a0c0c7098dc91c3e015c0d486cb23b6228c3558e0d1c3a22d42aa430380b214d435886cb1d4637747bd81a910fa43ac93b890509b60c0a2aac4d3256914d602c87e30fc208d445186830d0a1aac29a85550d6e016414c86d71ba2376c45289068aab14d46ea8e731d4206a40178554916b20dc452d1391c1d14d626d84d11ce50c0e079807921ea35ac0158eb505ca263c6e0421f813e0a9c36f8235013e0a9c35087e30fc21a0a04fc7e30c0a10742fd85f3046a09ec146809f060614d410f86cb23b6228c35387bb0a96133c26a8dd11c1a38bc73b8e7b1cde017c377854d1cce361210fc27b052214d4181809f098e0a3402085fb0c02019c2e18933098a19c410f47bb899e1354737421f8822131c20485fb0902178c10f854d114a133c3dd48a5881217cc25982051b0e20f60f9820e843f13546e98e351c22087c72b47bb9ba238347288e2f043f3dec1c881a525d5083e86892fa841b083c106821f042608245a7421f974e087c58a45dd8a9639ba29ac5dd013e131c19a830305220a3413d82950fc61f8411a87d90d561a0c3638535099e106c2088321082e0ec473f8e0d1ca238bc73d8393060a309a29ac41b08220c8420b83b108124cec2678e7f1c1a39447178e7b07260c1429a45dd88360a3413d88a30d8e027c26380410d5a12cc8ee8291066a0c0c14a840909aa1eec276820505ee17723ddc41b08220c8420b83b11d2638d47088e571d1e0e4c1828c27247217768cb8256897b13b47554303851a0a5471c827b1c260a4425e83031c26396c6ea8391082e10441d7841b0f76156419085dc8f77384c72d8dd50722105c20883af083620f225ec29504f6384c1488e5b013e131c146841b0822105c19a8ea307620e4c25e87bb107b0c7c2eece391cb6102420885dc8f7712f414a827b1c260a4472d809f098e0cd47518393082e10441d8828d1c72106c204855906421776240853588e2306a25ec28d052a38e413d8e1306070c1425e409f813e0a5441e90eb0522396c13d8e13051a38e429a8dd50fc21f7c2ee8d8b06060174439825f23ee1ac41c788f31d45177614a827b051a0a4404f8e390f7620f48758e5b1c261f8c20d8605083a17ec20885f3046a15641908e9f0a9a1aec18282610bba0e4c8ed8ea28bbb39cc2f986010d4e1aac75085a50b1a1d9c622453580be0e4494a825f097b22d474f409f907a43ac148828d04f60a544528663120e44e404f84bd0d6e37bc2ee805f24f64a5429a45dd9b9e35cc2ee8ddd0fc6181420e85fb0be608d436591db11461a9c3558dd11bae376c347854d1ba517761c98261060a15646ec44bd813e09ec6e482911c16105c20883af107a198c4859161257217ec30084bd0d96387c2e185b3072a2b4c0438c8e897b17743f187e1046a228c3418e0d0d56387425e8e1f072a1dc445fc5b30f4912f63f087df097a1ef22eec7e30fc21f7c11a86b10d6a228c3418e1f1c1a1aac3de8e1d097b16c42c681ad0bb9027e33189072272027c35886b71205027e14a827b051a0a4441e88a521d61f843ef88bf013e37bc989838f097a244636588f38b821ef225ec83d21d64a5414884bd0a6b36042ac8e60897b20f4875929523ee365c2ac8eb0813f09ec148828d0cc6241c89c80410836104420b823511e60ec448186c7064212f46d188251c1a138c2fd8411013e34da25ec0630a6a070c25e8088920709ec02087e30fc217cc300823511461a0c70686ab049e387449c8da3038604347c248f38fc6181420e85fb0be608d4365833523b6228c27386a70d5638347088e170d1e387245fc29504f60a34148883d114a198c483913921d61f8c30287e1083a17ec2f987df046a000445f86cb0b820cd48ed88a30f7a139c355838f11e638349488e1c91e737bc130830511e636149488d9491e715640828e8e917f09ec1488295051a20f445288bf11e6153448181051c21240e2a68903020a395a481c393020a3a4a479c8bf052a09ec1468291107a229487588f31bde365c1c98d8091e717ec2088d7b01e238442738d36917f105c208827b05220ec414a828d107a229487587e308361f8411a88bf063e23cc4818def060a364c36388a30d063614353854b224e363c2868d8892071f8c3f082351af60c1c70d86c711461a0c70686a70a96449c70b850d1c2123ce1308c1d1af6139c0788e10917f105c208827b05220ec4146883d21d6106c45f82611c1624444818c1c917f0bf420b841104f60a441d8829500821f8c3f0823511e6382c45f89038bf617cc04384e71c22196432781bf15a923ce14a827b051a0a4441e88a5060a) (ReplayFast.packedGroup 6 0x1fc43e9872118a2097c698876b1aae349207ec09f00520a2c07a8d1d049a241487592950002003410f83bb121645846f78d0b0d6e0df41f883ed07ce0e042898907227208cc3e387cd1a7634e4344877125224aec69286ef0efa137c69882ef1a5203f468345139a3a106c20887df0ab20c8469a8305252a30ac55b8c3d1826017c404834f29aa05bc11685d8870303d404f80290516087c1f384c70836102426784d51a4a34a435692a117a21df21bec261060a2292126c21f0cc603d404f824d1a4a087c35b84c70da61a1c6988d4b06071354694424d849a087a07ac0f521d6241410f84db11d10b9626d866281eb087c26d80f48347152c73d40f580520a2c10f80f501fe1adc02c8e2f005e1a2c12f8e450dae1a2c483890d227249dc95889390aaa162c6d3819900960dec0a7810d0346373212fc68b0fc20df435587950b164c5c89192e081eb00a414580f504be040471a425f84be03cc6a8425f8d5a4a8207ac059252a03d412f81031d1d097e36388a281eb016494a88a301ea1b1c35692a11acd093e2688d2c843f00a4149809f051634b40adc0ff1c7100a604f8411082e087c18180290a6a0e041538e1302b60ec475182e5009e1b5412f824f1b690b960ad8ea3072618142f98e730d420d1417382e51d3a15046af8513192d1a860178ea3256621f493b805904be36d40da84d100f1097e4c787d8849f06d445e88d51d420d7c9e8415b8bf6056c11a85f30fc6181420e91da82b7027c33886a70d560944356824f1d3a39cc75080590fc61f843ef83350b82131c3de838f02b64c4c12f86bb05fa3a7c3a3875309e1056e017887710fa44e493b893902b601e46da858b033248c21c0c23507011776959887d24ee2f1a29ac029013e08d469683818d420d8e3f187e106c500a6181821f013e1b4415385dd0052346469286b70d160e04000805d1a1614d436948a58ab234d229ac6b7120e44e404f85350a9a34a229ac09f164247146838501008f011c172922a8703027c35b87e10fbe093448290eb23ee4c4c69d838f1221093634586b70da500a62ee809f0da20a9c181821f046a00a470680590d6e093495990eb120a23c426c8e6f120239dc3ae8534849b1f843ef8e7f114a170436583350d0a1ef4263838f04c900a6269913f060600a4269868b070249dc48692e104990e061818029049a01640dd8554849b383c70e402989a61a2c01787e30fc21aac45a86b50dae241c482890d227243ac93b92b1239e4acc2c585010f2a093412383810e2a368c70b81b5005201e46a68055245635ea45ac6ab09a61a2c3f186050fc210742fd85f3046a1a0c8ed86b10dae241c486913924ee4ac445a858b07021e5245ace1f1b8201640da8554914b1f8c302841d0bf617cc8ed8e7e901749e433145dd91461ac4356809f0da20a9c18187e30c0a10742fd84110be61f7c20b82350bba346411991db0d8e0ec469d8d350726229440588b50a6a329450c8d310d0e1bbc480890725761e642608c9e916b228c358809f068a1d6c3be898f1a620d7c687890103724b3448548a58bf61ab411a85f30fc6181420e91db0fb517762ee8303013e1b4415386ad0fc6181420e85fb0be608d48ed88a50a6a1d6c3ed48a59c2e22d400245dd8606027c36882a7043e228c36385fb0d5a08d42f987e30c0a10748ed80710d0e1ac445285dd01e6353495088cd82023842452c68711461ac470f8eb100b2136c94d8473121a0c2c93b8d970a8603cc6e08d6b05ca023c47745dda4fa4aca181c21f013e348470583031ca2228c3638e610d86396c038804f046a1774482890d21d649dc7168d810a8636a40868025011e1c4e0798d548bbb228c3618e5b0d62198c26c8e571aae1772181c7e30fc208d41818e5b0d420d8a181ce0b046a087c04f8d2100b20c0c73286bd0da2134c15387130d8e39845cc890521d638b46c081010fab153472b47138d161af404f8d21005e123402c82330fc61f843ef82350d061a9c3558e5f1cc64b643b88907120a4aec89c90eb0dde3e041318e611cae0bf43a9874686071f8c30287e1083a17ec2f987df066a170436591db098e1ef434286e3071e099472d421f813e087c14783031a42382c72d8dcf00b21adc3898e65114a1f547288b99121a49dc0d58554914b134c72887d58d96228a389c09f0606348470580591b9e087c1478e5b24fe21f48759277120a1c4c26d8e431cc6263c6d4802b253d1c4e10f828f0606396c7058dcf24fe43ac48286b705ce17764808e5e805300a434388cc899b144c8e74303843e0a3c18188a50bba384c6ea8059256606a443b887d24ee1f54739848d005e01e42668e8711aa0d7c47987130d7a08cc9e882571d421a1435387711d3a4aec377854b1d3d23ce0238d5f01be22fe2a68d8a8fab0a3c70981a90e261df41af88d48e270a3c36ac2e51abe037c07b8d8b0a9a3a1a2eec21f060622942ee86d50a6a1f5470b868709b61c4a3eac6d50a6a1ad44528059256621f48759277120a24046eb81a911aa0d7c3ea85551ced1f5629a877d05ca03cc6b146d58d6a22941a286d50cc61b4c26c84d30cce1a1c3ea8393256621ec42787a10fe222fc73787611d0522fe3be835f038223523eace111c1a355c70b46d5920a242c48690eb230e49dc9598dc900ae0e540d483c70aaa0d7c3be8e0c8bbb)))) (q (q (ReplayFast.packedGroup 6 0x1b0469f43139d7e3a9c7128de10b660e74487869d0fa509860638ebf000e38142fd860104c23a9c346831317f2241487588291bc2170c93f88ff1c4920a60638ebf04c23a9c0038e050d1a0c4c5fc890722d6014c37f8d3f005a22c44058e25046e03d413f86a51835202e0038e051d7e3a9c3468bf9005a243493b8f9c8dff01c402986c180862512189c0c71d7e098475386b500a6136c26a8d3f1d32152c276854d1d663ab46cd8901050a241471290eb061601741314261818e014c3f187e10bf6180434f91f30d0654342628017011a170c25a821f0be61f3c86d81c504c2175c3738a6e84c31b9c4bb421f8dce2912063c0530776031c02d8ea6818f0cd46f08053018e34fc1428e250d6e017c10384d5099e3a64741854b09da15347598ead1b361bbc18592dc840f0cd424140c7866a37840d580071c0a00b426d80571015014e0038e051cd2087c69f8053018e081c753868d04c20cd46f084db00ae0a2c14c92771c4a243491186d705521acc1898eb28d3b400c6e242618fb6081e10387d70d3a0d8c1038ebf043e34fc73481c1018e001c70282371c4a0e4c46a8a0f06da13446e290031d05081e73480071c0a1f8c3f08409082e1b0437187c101d21a0c75d838506de27ea063c207018e23fc20884170dfe0cd43ed4207818e08dc07a8e69000e381410f8d3f005a1a7434f8ebb1d064a4c43888c51c1d031e208841707620cd41d740538822105c02980c700e20eba063c26f00a701cc029801d1cd21f8c302841d0bf617cc71280c71d7e01c48ed8de10dc61f7435483911d4e395474140c780e239a410f8d3f1c4a014c8fb887d0726130c6f08e2500a6001c702802d0462106c2fd841100da366c10380eb1d32152c7598329061627a45c08c2302be031c414421f80ce0984712821f0fb608dc43980f4843f09847128d6f01d209847128d6f046e1f8c75384cf1d06087c3ee4d6f882217ec293823701ea0cd43ed88738d3a1f5a241c5fb0822149a130cd6f04c2378473483910822105c12c83af0fc61f8424186cb10e603a43718a0f0d0521ce12c87a5800e0a82241c259000e17ec30085c323260a82130c2591cd235bc72784090822120c20b826110f6213c19a8ebf07621af41c987db0fc61f848c986c30b621e943b88ebb0d3a1a0c2388a0c84c30cd475f86bd04c221cc75985591b3535be73480071c0a35bc6e182811c4a0a6c75386b700ce133c741804309da02247568901120e24148b590eb237a3dec6e281c31bc1370e6e18e0305363a9a701ce69000e381434686b70dae241c482916b21d646f47bd8dc51bc2376601f8dd380c64bd26dec90725c135be7348d6f05363a9c3ed8dbd1b870a047124dbd800e381434686b70dae24148758f7b066a37826b7ce990536135475345419d063ab40038e050836181420485f31ade0be42a082cf29d136660889103080243326cbc57d0b49342629f8d092385365620984050705364e33986a50a7536268e38ed903363b825ecd53d1b1102165ec80849b1332f466085c915c1361e31c85969aff10cc0f34d7b886e0d0c8894d7388ba121a6b6c3472699355e1a394dc9a97201c8d64d47867a24e2628c34907da4e2a61ec6e50ed50d0622d8341090130de21c91e298570b3c1649074983b001c6f6858d1bf9306e75682cb1c9d304e0038003059638d250cc41b14312f4640e827c978720742434b938dfa42e258acf110fca3c4a569c68b00764a2255bd4f526392ace408865c9433001c17949cb8872447a49cc4390901248622f88132735247e235832682f3118c0bc90b692231e4c7a049039aa6044a479c6f90a8123c623593d891df1b9c2bc48df884e237a474c42d220e385245ec45d175d22d61f3919a914b24dc70a48a38c3a15a48e045fd8bfa196a3a9cdb307fd1c8607080e71d951b5676880f31e591ab62a7865e8d571e543ee46a188ba4b5a23bc81d25a111d623a84768d1f18ec2ecc61f0cb511de23b90568b6f0a7424445358d1a059c12045138bda4332287c6b3120113361f88088893310dc91443818c6e18221bed0ed25250a4e3b8829284c30e4c182826085271a5c01d91ef0b6d0a2e02b802d035201e213ec439272d097e0dc83c684a3143c5e1409f8d22027a127c5a726c616a2126c03b262d087e3659286809f013c356918082b7196441140ff8d1e44e4483929a81fb4a4489191ba813f00d426640298fc61f7c189946c800f027c014827d000e1b3c45180fd099e093a07ecd2509b639ca003c0fd000e00a413b827d046a03d4355815b005e03fc72286632586241a07ec0fd000e00a413b80ff1c5d03f601482350d5a03d63f187e12aa5001e014827904ee09f404f87e30fc208d469686cf11461a0c34286a70d56092c1288d311a4234e4331890b230e241c89c8d25091a01cc367868f0b1a4a446948499000e00d42808d070a9634d43598d1d0e321bbc95d87711a7603d48a9930f071e414c68840f5883610449158324805303d4014828b1c12027c07f8d1881eb03d404f80290516347410f824d120a43ac6f78d0b0ab2027c10f86b701ea00a41458d1d049a24148758def1a160df41c787e10fbe34d494a805f1a2203f44888d3a81fb03d404f8d3501fa34fc014828b1a3a093448290eb252a0004182821f08361044190838122ee1adc14987df0f2e) (ReplayFast.packedGroup 6 0x379c0ad800709b60a5c68a415b8bf610442a68d368067014c26c803300731f341b440338066014c0b384d309b2099446680590776001c01c92e1120e2414486916b21d649dc3ab844d0f8e37fc681802d048622c403c834f2a4622740d583a2807313640b384d3006623346de815b007213640b38033119a1adc119916b055e4aea0adc05302ce0b342698541000e0a8c23f8a1d07e208a44b4403980a600e40b382cd02b6134c26c803304ca23341cc839b0d6e0eec3ef87710f361b5c48287cd07da43ac6808eaf195e1d5c184842723aa11e2157c0530072059c166815b09a613640198265119a0e641cd85410776001c3ef83b9054611fc657842708f222dc45c8937055e2fdc1a28cdc855f0abc37d951711550ee635b80070dae241487587570e360ac47478dfb19fe00b412188b101d60ee2132c03309b2134c02982cd0072059c0ad800708e637ec70d868d00b20992239c03309b2134c02980070d82016434984730f8e37fa360c1671c22040401946938d66001c02c931321d6241472184730f9a37f2239c68d04c900ce2a084d909a6014c166803902ce056c0038d1d1a3234d468a868d08e6342c0038d150d6e4904483916b0066023c48290eb1a5217ec2f987c71a7649fc68887cd1a721964292864f1a1e29042de4033800e34543f186050be6341c0198241116234c4160875b1b261c3a2a0c4d909a6014c166803902ce056c30285fb0a82156a239c30b00ba11ca2a0c4110bf6149c03081c7052e02247048e351c82010c01e8e2f1a82354226cc039059a38e426c82cd09a63a1c2fd85f30cb2193c0de937089a70b3401c84d31c723a1c26b84d9852e34b2269c03909a60a5c18144d389aa38d20adc15b1c7238d426a815b1c6a38e40038de70d1a382435b87190bf610443e687c70dae39147248907120a45ac875852524fe369c6e6810d038a134c03183db031a156486e44d3920a43ac483916b1c72001c6f3868d1c1233ec68e802d0eae03ac45892f904850ee621892f682b717ec2f987df08fe1d440ad4369800e1a343448dfc8607136c181416780720b34029836902ce1d4401441678bf6104471c8e350ab2059c69b4369859a00e413f80071bce08c47208e390d661a3471a8369046e03d414292411a3a241c8b583b9005a090c71786a90d4a391471e87670dde291ca7743b9800e379c346803b2512143471e86a30e2239121b4c27f1c7238d40b3c4d9050a3472081d2b70d6e059a01cc10300ce00e4081804309990b1e2f986010db50b0e26a8e10820700e41668053058e0b0c08180071a2a0b2c69841038656014c1668039058e0b0c08182c998263a2a161c007058604140018d290d1a00b4458916b120e1b4c35a869285870b0c7434261800e0b241308df685930b2c1648d62862701cc3678540858f0cac07f80070fc61f84352870f0e2a551c15140ff800e106c20482f12052286201cc2cd06263a1c73980ff00720b0e0818d2c8073106c1958409000e0bc41608df30d3200ec8e68871118a063c0e48db5099200e20c7c03d206503fe16683131ce63a1c26482cd062639cc0038df301fe014c3f185f30c020ee416187150a02063c3e68ea10b4a163440e8333194d0b0e16680071be61a6401d8cfd0be61f7c30086a30e0e4fbc75092910b1a231c7148ccd19aa20bc16182c7235a090c49a8369115611441ed8c8c87731f8c2f986010e1e52c49f78ea10b1a334a189c0ff0656014c00387e3020a000c737803b06263a3c35983b90f762b4c28087150d4603f474843b9800e000c737803b058222c48b589070f764ab2189ce6f000e000c3f1874b062634a426983b9058219cca5885011d22386489c89071c861a4e3e38e928773134c3a58007000600ec3f1818f11621404438870d118a1a8c7078e9086271a4c20883b9062615649f54693800e106c30284090be614ec436431380ce106c20883b9062600f420b8601011e463404445bd808a437a2a0c3db22a5132e195800705450ee63f187df0d8e1d1a189c285063d03fe1668053000e03fc18987cd0d5d0c4e73987bb1ce6001c6f68e7705961a4c73785f30c0a14e420d832b08120bcc3f187e117e22fd44ea85110ece1a0c2de8d5923d649cc706877b1b0903fe2f986050a720cac1668053000e0c4c34883b90d5e150436080ff0006304c01d93f881ff1b0400384cb06fe03fc6fe46c1800e106c195840905e61f8c3f08df31d0e0b2c2868bff13ae1d9c34ec6c70d0515062f986050a72001c20d832b08120bcc3f187e10d621a0c2a08df31d0e0b2c28689d68a8308dc35b87bb1c22143451d43b98f9a014a1bfc69100760b2c7ea43139d163a7426587cd1d3a001c3f187e10d5e3aac18986b10d6e1a0c11b8e168627001c6fb803b01f90b363e8805284c30b346a4421f8be6180434f91f0818f1aa407a4053818e3afc2fd8411082e18041308e8300a637842e185b311fe38941dc839d191e133c2688ea7200234fa029c2611d06031c75f805306263a9c10f84d1053a34fa10fc0c71d7e09841898ea70d861f8c3f086e3043e1a0a189c0071c0a3a0c34c803b00a61f8435a84cf01fa20948dd8ebb1b8a241c1bf810d038a44e4382824d008a162ca4a854084c3031c13086cf0d863a9c18980710d3a031c13086cf0d860c4c712880b0dfe34fa34ec05309b6)) (q (ReplayFast.packedGroup 6 0x4974411416789aa098202cc7bb00ce001c20b8409070a1b443f186050fc217ec20885f30fbe178c32c88230fb21b2c93a8e5d06860cf491783191afa1a940168039297e193c130402d89aa3a2a004c00902ce0a6c016403997ae1bf4636402d8012014c0b38001005a0a0c01c87cb1a7100e668c80071a2a34843f187e10812104420b877f06de0e1401c87c51a7500e63cb8393076227d401c402d8012059c02980010506001c01681c903f201646fe41c9800e378c6f4841b0822105c26b84d1000637b42a6854b0d3e1f141b18d77065237ec1d88dff06160e4c4f34059800e378c02c8de90f4e37b434f80071bc637a420884170f8a0d8c1d88dff0726283a016c00902ce014c0008283005a07240fc87c506260a4c732821f1c3d0a4e01687c506261b0c003841708120e1414981c1059a0dbc46a43139cc638742ee8eb4859b38741b792fd13f6383434f8362852700b43af8e631c160164149883725390a4e3f187e122724a44728869f148a1a0a10fd29310d62f1a0fcc0090f96014a0e4c00902ce014c00086c30f960a0c3f187e1082217cc20b86010f8a1b8ca84836323e6005c8c985b10392087c25a85a906c6005c25a8007082e10243e5838509ae07e472b92a10e2507e60e081f91c224a840798d4c83f310242f981f91d223ad49508569072607cc5098225131107e6016836f2526257c4378139230e261c11183ca839307242688e7d1cfe230470641678012059c0fc42619cae0dbc748425f9ca20dbc73e41f98fc200043f182210071072672884d11a41059e004800100a6001c204841702ce1f2c1c2416780a60004004816700c61f2c2f9860103921a7c02184b525ea16a20e4c7c50f96072430085f30b4a097c130826503f211c4731426588e239420fcc58d13fe07e2130c0071bce391472482931c5d097e2088409090227dc0fcc6e306c5059e02985fb0c021f140b341c98f96056c01f87c51ba618042fd81678b8640020adc00702b637a46fe83711b3d056e6df836f06e636a2081c00704c2379c6a882cf1c7903061ca8e1e80731b7c95340098002014c0048033007203046da8007082e10241c189511c72396c2fd84110be61204866847103622cdc56081e50102357c076820b1b162e4404781650bc5030601c8033000e0a846f98e5b1c7210242fd8411007e120406081c30a4e040c0ad82c105963a748148e730992059c743415b9c7211c40818199000e37cc0ad80ff1ce6430453d415b8be62f3c07690fd248e362a081ce3901f2357a060c03f00ca022201cc0071be6396c01982a100ca0db46da836f1d4217ec3008039038623fc3df85c28073001c6f9836d25ca36d2019c00705510026003800100660a942fd84110072149c696800909ae3a1a01cc2371a5a01bc19a80f50072134406040399cb600e4060ce730d521f6201cc0071be617ec20891e51b6a04340798d5f008a00940478d368067000401980390502001c6f98e5b1c26472c01f80431b6a39cc1b6883b10de461c19a8ea30726097a01cc0071be6000472d80530812105c6ea803906be0e141c190031ce60a0434c803b1c26017c121886921d647dc3df8ea2807300cc0038df30002396c01c836d1b6a00fc8194039806600041408dd51cb6104420b83af1c260e440d28abe8067014c00080331d0e001c6f98e5b081217ec20885f3082e00e40e183831b6a19641b6864f066a3a8c1408e1307620e4c62b403980a6000401985fb0822178c01c87512aae3a1c030833f245e03ec6af4039882217ec2938053000200cc74380071be6396c20485f3082e00e47398659039e193c80183851d420dbc63b403989923a1a019c0071be6396c20484170ec2152c74f803900660e141c1900303860a047398dd51c261a6401d86bb227a49ea01cc0071be6396c2fd8411082e0db46da81c3050237542f183af1c260e445ce81f9117d00ce20485f30c0200e40e18db5219a00cc73985a70b1e31c201cc1991cb617ec20884171baa178c14083af1c260e4435d927b171e21ec10b83c4806736d40038df30836102402184ed058e3a742968d5f05f207941678b1a800300cc00082cd001234b414b8001059a00cc0048d2d0a9a362c1578e3901c6357a004c0e7117d000601c800900660b34029815b000e1f343e3836909960abc0008d6b1c3e040c6ff40018a960da4195841b08220c8400386b50da6241c000916b0182378a000c6b508360cac204800705e2019c1b4854b120e24148b590eb1bde49fc132826103920c4c95b91cd1ace000494a43138466001c6fd8dfd060a1bbc3b889cd2575099600384ed04ca4a142a68d76855f019c1f8944e84cb133c6ac41c9800e375c6fb81c7256e513c6b141678eb214ba060d2b71a9900e6004832b0066106c2089159062500362fd84111a6d002601982cd00a600240068e090f8e106c2fd84110c0223fc2e19159074e0bea006c00704b20a8c0b3815b0d6e133c7178067008613b471e8901120e45ac1208d510a5a513c0e482c68013014c019816700721f343e3826502b6136c14b86b700a61d843f18d391a761dc42678d250a9634d4004916b120e240469886a50181002635b82310a4a343c0268d5d1a62090437789011a0e241c482852d257643ac52a8009001a22c4433826284cb00cc0ad84db04fe0a5c68c4167800e) (q (ReplayFast.packedGroup 6 0x1b3c19f91530c024fb41ff40298d0a394401d80290eb61d843a88e5f1cae398428686b3251100a601d86850052398435980fd17324a2473189070d4645ac72f86fd14f500b6005800d00120004029802d1ca200cc02c8e2b1ca2017c0328e61007245ec6aa40659c563944003841b0c0a10242f9874f0e96395c72f82f30a720b2c2868bf08073398401c86b30eb20dfc72f405f8fc61f7ca368c3b1cc20c1c359917b1b02498c6aa40599c56106c20484110be61f7c8ac8e5704a2355401c873700b100e673095570d66498a019c6d1006500b600486d10002001c1548009001608dc07a8685001a1b44000803900be00ec9388009001a0004005823701ea1b4401c805f11fe1b3c02985fb08220d7c01691e50d461f8c2fd86010f7e1e2c2e18065018200fc91840c19b72369c6e086b506fd0196300925b07fd017e003841b0812104473e8e2f0d46068c16582f317ea4cec1328be2807317ec208877f005b1f6419a8526801b002c11b80090da20004029800708361024208841700be1dfc1c2800d005a1eec07a854d0d5e1d6426d84cf1a4a37b40ad8d8505020dbc7179159060e3062016c0530002002400584d509b6017c3bf8007082e10241c282370da203d447f86a5005a00e418182810592000c747816701fe1f645eb87b90e6e0bea01cc07311fe1b3c0038417083610442a580651a6900b611b80f50d4a01cc47f86cf09b6001c20b86d10836104401c8d31005a0196021828122b2030201cc6b309aa136c006805f0efe001c20b8409070a1a243778065060634542a6836f1a162404483890522d645dc120823f22fe341c1608d1d0a5a1d8401c40658e3208dc07a86a50926017c3bf8007082e10241c286d10502019407f82c900061d9c0b38bd6801b1b44003841b0822105c00684d5099e019c36788ff0502395c728915900860306060949280bf136c02f823709aa133c081818b01ea068e35486a31ced062e74884bd1cf9056e0d187ba8207133c26a84db00be08dc07a80651d221aa43dd4065800e106c37c840905020bcc47f823701ea1b3c03286d1082217cc2a691592926062c06381c9090243340ad85690f7202fc3ec81030d522fb41328e2e839315c40adc409082217cc24090cd041d031e2088417007e03064c0808880bf08dc69c84cf018e3492005c0090da20004003800b0549003626d8d208017002402980070016017c3b08345018200340ad825f03f217cc30280530016017c3b0875b067e0d14006800100120304030815b04be14fc30085fb22be1d440e486b706920cac20b868d2482241c8b5865904c2022416385a70dda0ffc54882431ab632ac61c8c9121fe3342130c08102a5097e20485f3007a433492341c9800e382c6f18e171c36391c483916b237a368c0adcdd90905003602980090016017c00680c186920d1419f87610eb610242fd84110be61eec02186590182437410781f3219a019c04481f1025212d488a867727ad03062f985fb0cb2010c20e8409082201840608dd90bc6080c41e40c18c0a10242f990cd2a9a0b1a02fc0090da200043d2400b80121b44000800700160a8202cc4812382208a005c0090002014c3ef805902b61a340058dd90f7e017c70f8e0b1b461ad48de81b9104a45ac8638e0d120e11bc02182c70dae208c2b482c280bf002c6ec815b0d6e017c12f8043058e1aa48e584b50332030426a8e570f1214b429a8d548183162c34685fb08224b8469b890b22c2178432787d480bf105c208800b1bb2001c20487bf0762056c20d805f0182072402182c72396098426a8db109da14b46dc82f91a8a0b3c5f042618822283ca0d83fe839336b42678c9281830e4c3df8dc080bf1adc34691bd03720db4412886f22d6461c48383c725c20e4c26a87bf1d2639fc27689010009002e208815b0bf6002c7058dc9035a017c6d190030392383202fd1bd06da21bc8c383c70f7e0302005c15b0016373c02f8da90f7e1b64732425f9b522094728405f8bf6104480181c91ca1002e2fd84110016017c6ce90031ba20726267852680bf46f40dc836d10de461c1e387bf07263772005c68d0fbe06b41c8805f1ef6395414c887710f613548b59261230e46f41e4846f10461efc005804320060b1c2b48db0801739fc2d982170015056e0038de30d6e37a43ef815b1b8e37646cf81b9104a37b402182c70f7e37fc1c981c9121624046fb902909da07e66a480fb000507268c381c90791056e35b80070722017c72a8ded2006367c8ec87bf0b6637fa02cc0090002001c1b480591bd2378c35b81f902b637646e3821fa4fa3dea0fcc0071bd2378c0fc8dc7035a0e4417441f98da207e202cc00100121b4402c81f9866a1f620e4c46f1146208a02cc0010012014c20885fb0a4e019c2fd841100b215742a585e3099e07247058e611ca2373c3c486b700be2404483890522d643ac12082631aaa0bf4185922f1b0107262fd84110bc6105c1d7823106d2001c20483850392387470d8dc91c1a0dbc0df86b309da385c48086ef18b228245ca8905121623f40b1821922c21e042ed41c98bf610442f18007082e10241c286b70392376c6e8836f037e13b46eb8901172a242c10b90a883931adc0d6839124f621ec8759187120a0f1c12f836f09da2404755405980ce1f8c2f987df00b21b1c3a38933067a) (ReplayFast.packedGroup 6 0xf9c1bf43df80ca098c1e7c229079d05be1a7816e879f08bc4b94301846e08ec232950884130f3c51940cd80ca08d402d80e913f6286c7ab9109202d019611d82350906100410483e3070a03341ef405f8602019402f8fe680cb0e74032903e860341840328fe88597250c45583010fed082624184590412132c50b420985960824241845b08be110c2658a7713e203040ec89e1140e0d3c216867f0cf619dc34082ad1166250418992d089970fb416943138c1a201caad42cb890611741f689510dce270a104c2cb04320822165c31304121834241845b08b2117c22e8443046e08d44d189a9138e26b44d384310c56201c1a782ad1386132c49a8d4b0fd626dc37c84d30fee251ca918e010596392a269c7190ed1132e4a188ab0fee392c1828e208627120c22e881d138620744f0881d140e2074241845f0f0e29dc1898a5e88ef0ab48e94313903a120c22c8a1703b2120c40e880508b627c41a784310886104420782ad2a4622ac4a389351b1a0c4c3038a6884130304241845d0cfe19ec33b8681137e280c3c38a5b08ee08244cc8deb042225ca104c209269a25ca25ec57321e50f7e1ef895089070fb4240843907f7122433f867b0cee1a04169881f25a208944ce40c18cee1a0411a80c104c60fec3ca84bd18a203042418976897b207c00b801d07da1edc04444838182098c33b868107f61e5400b8023029e207c1f684890fba0a6c0d944738ada48d20d9c1b3037a06fc76c43fb84c60f2e31b9322874708444e14399836606f40d38ed485af24f44a0888511760b5c1fd847884c703041d1881b12ae18ec1cc82628773187cab243a3818225dc1148a328733187c98f81db0182005c0118681263619740a788eb0b124334204843f0a461822131c39904c6258a1ccc229043a262a131c22312a5030613183a30772088c06042638772098c1d183ca84c70ee411183b90746098c904933107320cac4ce914d142e281c4f890ff14bd0e661d18263133a08e633f8677219e10fc386823884c70e8c1dc83f104c625441e7822307964cc450b80c10cfe19dc387842707320ef45034399888a08dc11a805b20ba401c81f84791c4e418445b839911560b144f043cf86662782131c3a30772098c1a592090797085c4e143c98c6e4c6a1d1c3b907e219dc340881b0dce0e8c3ee8795295a085c111897c8773098c1f883b910361b9c32f89510fba15d41958345067e1dfc50f89d1292227aa1dcca3304c70fc433b8681103e24a41dc829b0fba18dc13143b987e2207c0ea83b926790f1e4e1820b13390f1639086d48773005c011861b0c3e05421d1c677002e1a04010881b0dce197c4a887dd0aea0d143ca80bd27990e6e1de8a16862727848d68a528183201418980c113390dfe11b8017003a08d4971895086df15dc61e43699022247a194c79f05310c6604482a28627202453b43078c36195a174c0771dad0b4e3738950859b06042d742c98c7e53fa161c017004202e493380bc85330d3ca7d42938102092414f4159864a056418f426d800e1f8c3f082a112a209b4341428b8032004405d4283922245bc09f426586a20f3c1c34263a6461e52130c6111059081e233892281eb20443d880f50a96197a06dc0db1942081c1178c8681ff191c23588fb248613d488140db840e321c06d822915ad03f623380f081b7081c64380db042e2e7206dc25f194a081c64387fb01b61004233930301fe309a06dc61f0c76196c40287fb142e517c6bc8be101fa036a12fc61f2725093631c8ab2840f0934103881f1941081e10382191739094622d833d21ad080e22d8202849b081c5ce821926b63282103ca170392081c65041c98872187c98181c921990906322823fa1ba517c6d74207887208ac56b81f11b76326c2e28c9e84070fb46a341f98b0a06142e141c9880e014c6fa41a385a6547a0c5c2b30156034c9d3416787d2073a0adc6391032117c2ab41038b52259c2d240ff842e2e744048a17045e088c6508b4501fa2f846bc80b10156006ca3940fd90ce15a464b40f58c7e165a078c63b1246437c2f140dba412309a063c56d0cbd030630f93a880fb1cfc62a4065872a0e44823405f9fd20e4c7f14059810601f40124053811e16f201cd0dd080207ca01ac6f10d3900ce8df919d0f2900b625180b30a7500a631f8d12801b010c03384e3098a477430384b2801743dc56c821d168d002602184b0800300a4005823700121b4400080f50d521f6400682068053003400582370012000400380f511fe1a142d880291bd237b48968d9f005a001c6f38ded00e608dc07a85fb0822198c4838905227245dc0198027005e00d468a8d490072000c0298d37083a104404790df0405014e00380f11aee036c1ff403980e623fc367841b0822456406391528067001c6f68685262e30743518df71f02000c2a5854d1bf635dc3598722805b001c6f488ff0b6208dc07a8685050234540e0802f0cc6241c485890d2272458493b91cf0bbe155402a85610e3a35da014c00b001a00240008053005a08dc07a828100521a1447f86d1000e17ec3008663120e243489c916b24ee46f40198039007609348e78a7b0486140437e80a905822d6c33986af1a6236e43df81c10b861554576818102ea015409a82fb2602363a01ccd2503820a2c5768dd102f60ffa019c07311fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1e00e8dae875f00744ad439d803a4e121cdc01d0e550e4600e8eec871b00743d6437f803a4fa218dc01d228d0c6600e8700860300748a542d3803a35e2161c01d23cd09b600e8682804b007401242638dca12d212bc4bd0bfe451211cc1ed03de1004110c5ed0bc507960f28f4881831f3c8094065834206e47f3405f8b2200dc387405b8f6241fa00ec22100b60304032864900be0072110c05b018201943248a3300bf017c90c413f88aa439a060c05b044204fc06083af161a0dfa110c065145e007402f806524310076032813f0472088400e4065827e0194265823880bf04fc02f405b80b6095c1f6805b04ae04fc1fd425784ae28cc09f82d284af2a4c1ef42218cfe19ec33b868104424b4211bcecd059e3c7a110c80d146508261f887da827f098c1a48301045e0b0c110921907360c6c1318677046e1a049048d5328f627ac12b8a37141a08249ec817b080207c4511813f13ee1e54216834f0f0e385482a8eb71ff624d41c8839d0fe504fe09f826c84130c0411782c3044248244f582630636354c51b845507364864a3d8a0d04ae19ec3408a290f7a08243cf89471d7a0d144e8826d08620ab44fb834f104d0c06131833f05860c641cd921904da280c1108a2f0636098c19589ed06020e346a98a72871b109c404947b142643fc1de8a5b08f207c445b840112864f646c68a648637098c1a282c3071a28bc13187610eb61d7c402867b0cee27741e389ed042e219c4df8a4f03ba13d41e7839b24320c6c41c43c7867e098a1c6c2c3045e0e6c2d692190442098c3b0875b0ebe2014904834513d619ec33b89d110ce0fc450f883909ea0c6e04395330002003218cc34504c50b0e9c0826384c628cc1178223045229bc4ce84d312ed098e18c8a6f04c60b0c1e34263863229bc2698262863308941158219133a25dc4e18dbb1bd629a42e28a5e827f04dc1f4813e84c7098c161c81f0d8e0302136c43d026e0b0c2174257901a201c51b42358f16095a0acd249095a14ca011c61b26c1005e39b86e7067e008c0ac87c707e21dac2b7831b04da08d400b823706310c6e13594b284db0cfc3738737004605643e3876b0f8609b412b838d01a610449f1426d867e1b9c39b802302b21f1c1f6826d0ed5056639b833f0dce056447687650ade2014000831b071b076c31192aa86370cfc373873702b21d9440e88ed04db15c4106d209041d056639b833f041a18f4373895100461ed43d592090afa1be403f831b0ae21d643ee86fb0f1609b420c815909f6182422d8623041d0c6e2be859d27de16ba106c33f0dce1cdc106854d0ed5083606c80d3067e1b9c4a880230f7e083412bc6232296436a106c33f0dce08342a688ec841b008c3df881d100a0364069833f0dce25443dc87b50f561be49c2952900fe12e400085c109061a0c1c68441041a0c6c150871304ad0e361c6910f2601120e4a886a50d4e16ac154914725c9083615d91e9041a0e34886420d86ba4ddc00a892d0b55008e19f86e724121cdc2be863d251a008c3f1873d0e0613ec15d86f900fe1824311820d0fb61f648cb881d0eb251dc220855b04d20c6ca9a841e841b188c30d83f107da0832011d2090c7a4a342618723067e1cdc011801705a616f424147238c7a1304261928d0dce48243c587d90fa60fc41f683db1036454486d862304191c8640d931e8e3b0354067802529423642389c6e7067e1c4615380410541144e28985e28e1f042c42447058a9a0c8a37fc57f04891bee37194ce8ddb1bf498646db8676442a0c9c0150022064a36cc10b072a067c0b646d78232079a36ac79329160a0a369c80f233e0f743d987270e5a1e2c3eb45dd98563d322dec4610bb90f461e885bc897b188425e436f90360dba016c62500590abe27382ae8d8f10d445e46c1877e538a35ac61b2711132e1a484ca859b0f7416641f98c8207e234ec61b1b2d052e1b9814a8d3318cc9e94419881a1062349c0db16891a362048a188d0b001c6f3425b8466096a331c0b126951976a2f92da87f30fe4a4d45fd889a4d9a2eed4ab2305170e8ab943c8b7b118475445af8c7a4d522d2c43d2a95165e74492be87e71054a9d436187e60d822bbc4311d3515066fc91c88a7f0fa49a3453986924cea29ac3dd29d5106e1f2940e847708eca12441988361062297c80f1185149e31e94c089b3117c4098326816f0acc05b44d3961a03021e7c3f1079d120e1f8818c87bf28bc1d7c3e701810e8e1de834f06ed0e6ea8e822f15250c0611d8445088e284ca8589ec84c70e8c4bb4221844226bc11789be8443086410b8a2e8413201c6c6413f847608d421d838281d317d42fe405b8446016a066c6392785017e1f882d280b708bc4cc9381133900861f487d6803b019433b8237002e007411d823500420f7c0cc83f112a2088437386eb041203341af813f096a098ca9c91f50712070c1d7848300be1f1402d80e9202e420497e907084c708dc11a87cb0f82412480b9063210641c41c9869900763ea2066c06507be0fc44a886e704c60e6c06687cb06010e6e3e28301845e044a066c06504c60f7c1f889510dce08241108237019a070c1da805f045e284a066c06504c60f7c1f889510dce082437580cd10460c04269839b045e280a269c23520be3eec8038373140d120e1118988819b03343eb43df87be) (ReplayFast.packedGroup 6 0x26aa4b4c4bf121e36ec10c89ba897f08ac4b440978c8237e42be862303b6025c86d90cd0b4e07bc3c784010812129401985e301260dfa04bc6410afa04c40a18983012e12fc01249838c8215f431181db0402437401c837f08224b4a4c0c2ad027d21ae37e886a92d32604320822f12ca1e944b785d1097225a2245c0d10915260610c895892fb08b45124977845e28aa4b9c1810f724f124b3c45912c710e429c495f80a6178a4adc09710f9255e40e83471f11254e0bd813702cd25461178a38929b16140c2812f20551cb63968028928b2014011899b101a201c4c689a128f2267a488c48d091e1eeca97490f845e2892423c0230c1a211a483c16503fd1f16246848f136226944dc880d0f891ab60b286ac91ab04e40f893f311a9240622e84bc91fb37ac476c217146123569e68403015a4f940b2802508022336a0581fe918b119c1ef81fe91870594951478188d61e044bc48c18436256245ec8bd048922fe32387a4917b16041fd48b1804645c4538487d86021ffa439c823022521b610889c0908f1854528483d8c5e11443cf815d0f360efc1a791368f6f10e422e82408f4b10e422e823e8f17207436346ad88ba0884818451f8d8e0ea2243c43908ba14e2011c51f107a008c24388bc8a3f147c0fb87b70f16184e2e383fe8a3f121c45f80230f16211c52489b50a3e1ab46fa44878f6e1e9424381d70c2621b42e3862f0afe238401187b70f1626d420381550f361724508933112d121b63c581f707fe1e94423c5c70f6d121e45f808d0f4a1edc3c584870b8e28f2243c7a500461edc3c5848703b2211c0e485c71369211e3db878b0b8e2642243c8470f4a22fc4588023091a123c43688cb0a2a145c37c86fd01364c144cf8983086e0d1c79a8486908f22fc305933c8f4b22fc01187b7107a1e944cb887d108e183c4394847907a008c0e489bd03b24c1404d88bf11621234248848f108e225c28b8873811a29323d2c8730f6e184c45f88b1107a02343d28a4c90e720f421987b70c2622fc45880230c6626f4363808d140229340528125262a21ca45fc81f004522c6011881f116122f6536881714d5008e3db883d00461e2c50e85c7145522c62ae865e90db1244247862f10811ede011886d144a18dc01187b7263521f641e862f0c66265c0e489bc90db48d41e5886c90e7123424780a50c2e145a438c81f0bb11e962468491091e075c05287a490df232c28b486d8ae22982424ca4b1bd625aa41ec635107a187c32d881f109121ae246848f0c2a4db48d64849804618d441e8a350c3e4d7a41ec023107a4e0451a483d909220ac41e4869937236ec4b548499056267a41ec21d041625e46dd89c4844f23ec2ac8226907713d4925857d03c2077c26188398636009425485a6905f20140004023a702008a416c80510530004304481988d612f2011c02311462952011c02304be4e04416481589661a723e7c8150c721ccc37b857100621b2c9e440238f9e20bc40c8023138a084c4bc4819905e1f3c30d88190c3620a49e6914d01361234404883b134a20e4376483b8c2a1234248848f03b218cc42388970a2e20e62ae91c0905f1f3c4178a791012088c4cf920913e6219c4f1914d045225e2417c63b0f9e15c438b40fd887e199405590cd016203f2416c223133d1f3e41687cf0a0220bc2ea85c7107225e4535822327b64f644cf84010c3e461406b82d2907320bc2e385d510361a3c32f822312aa265c41bc54d27b520be3c58a4710361e2c347822313211f3e4168a6103ee088c2b887ce905b20b49c08a60905b20a410b861f0f1627144da85c710364c7c4de4829842e088c4bf4819a6c229e2405c6331081200e25884af0022553a3fdc1290cfd1fce248848f0c5e25346c647a78c3e10fc332805321991e2e3c582230f4d1f5619891d08f9f26543fd89ba8f8b46b437e87bb927a225c28e47b7903628d23d6c77f0fd61be494547a78ada48d49298a348f4b499428b479b89221e7c2da478baaca187c929899e8f1310d48f647818c86200a3bdc2df01791dbe1a883cd282a4dcc01246dd8566100c1ab82f30ede1b6a27dc345048e50da00ec4c10c46076c25c84c30002492c27d84fd003915fe24784911059095e250862102724eec12b901f0b0215fc18c80ad00b21b7427847698dca15cc278475f972e0864642475b80da464a2eed5450bb91d6631d87578d02178a295c52b2a01122e32284f50c4a0fec24584110812178c3a590cc8917076c6cc8608829300940a4814f0156122a3a8c43f03e51d3e20591108de720446c346a3807a01848fe82d3289d090e1b9942d048508d635186f304d9007600e82348e3b007438e4241803a0902369c01d0da5014e00e805280b3007402c4035803a00d203ec01d00f903fe00e80fe81fb007407e40f1803a03c211fc01d047d072600e81c88e97007486f43d5803a0f523a1c01d2acd0d8e00e83628b4b00742d2473f803a557a2cbc01d0b2d1cae00e94ca8e470074979470f803a4c92380c01d0f151a0e00e91da8d030074a50467f803a51ca0b2c01d02c919ee00e952a8cef0074a3443d1803a0f42331c01d0e8516be00e902c8b5b00749414533803a3a22297c01d2895134e00e94528997007433144bd803a506a256c01d26d5120e00e930087f7007492143df803a4ba21e7c01d0a5d)) (q (ReplayFast.packedGroup 6 0x21a21eac023012e266c05580b107aa1ab453385c912e914763088023091a123c37e851d11a6225c444893d235a381c4028787140a1b1c51890f9101227bc53a8d7114e1145604b802313361844246848f219a39e421f8a0513be1e1c37e87bb1c0d051601180971336188c0a28515138240c4518822903de43344ba809b0806100421f93e50c52277c3168a51108e2442316d3f3015a03fc0b288cc8c53008c2ebc8051012044c9ca8a748a2b051404b80231336188c28a82130046025c4cd88fd12e9174e0be80fe8a2b40c451844a183d2050c4c1806d078d05160118097133612840f48145140a04e44ba81430262174c4e083fb048223ec4c1846314ea145453345d38046025c4cd8139042225d22e6c813102e044a28bc81d14e1128601180971336188c25091331461145641e8a14897f29c49e58a748943008c04b899b02720fde1148974812f183404b422d8ace4bfa04bc22d012e25121d4c45d07de1d0c25e422d812e267c04b83a91322172c4cb93cb134217444ca8017130a18ac2be822d094215fc0ec897f1b760fda250c4550c5608b404b89470fea08643cb925b12fd0ea604b848d0ade12e44cb84bf0752138c3278e6a8753025c1d489930ac2128474a44bf812e12e44cb856f0a2a0ea44c98629091a124424784bf0ac23c5442080f310dd145624684e3097e193c85044bf812e128640e83f7845e26321d4c0970b8a2654193c4a10ed108b604b822b12a9085626180fe832317441ff40ff815a02cc0124097897e03fc04b8191042a174c2e68a6309b2296210ac97b12de13642e289708323025c0c8897b12ca25bc2e2897111821ec43c041918ba625f204bc651012e10e46fc848d0c9e08544bd84d9102625c41d4932f0b960ffc4ac89610322058c7f884df1fe508562eb85cd042a08b44de84d9139108b645f8326812f0fdc2eb85cd045a085450e8a2b012e26c21fbc22f12c90c9e524809714d903fe117860d091e124432584bf07ee24d442081d9064e18b43118deb03e2254451089b108124fcc07f43f7864e194430683f71bd607c409c84210fd21dfc9c1822f144228ac84885cb14390fde193822f0c590c9e32786510c9618342468491091e140443585150df225dc3b983f71082232c28b809b279a10bc37a896912d6243c2e28e151402273c193843f28210fde3b9864b0ca2193c4bb860d0a2a1be4435850103b21edc4bc898703b21edc37a865112ba012405584b70d3e0fdc46189ba87ef183432883f70fd21dfc2e28e150f8a04dc46c497993b227944d285c511e2276a3dbd14d1bd608bc4e947738c96194432789770c1a1234248848f12f2026c28b88cb112e21043b987e90efe44ec0ec87b7130f298c4e485c51c2a29b44a98a0a8f6f1234740896b026e36ac2c887b692d71edc70a896a92f3192c328864f12ee183443593cd085e25a448785c51c2a28044788986921f4f344ec8a610932243a4bbc60d0a2a1be44358501091a12442478935127a210444b851701364f34217896912ba3a043db848d1d0218344b58849023207b4407843f13c525ae4078a0892bb4f3437a895c92d3298c505896b13c9257621781d90c1a25744b489a5135625ae21f939f109125a62e2846b27b22804535880f079e1e1c3548eb692bb4f344ec89bb087e0be495181ed056a04d40b249118dfa244246cc3e90711212624684910f0e385441fd1e10b291f165008a090f62203c3e947b7901e2982316c7b70f8a23c441f862d09b226c241fc8f10c7e18342468491091e13645128a2113621894867926b03b2274c4fc88410f6210c43c388d9126a16543f48119100a4cb486647c58f6e295c51c8a630c4a4fcc89a85d1206202b4524812900b20fbc9bf80248f6f1f144908a6d0b8a298a25fc4bf12d21edc41f85c50b9a201c3278849045e2572424cdeb109229824aeca251442453443589d2909337ac424886b103a35b44ec483f8b9a201c4b5864f10d625744bc822f043225944ab895884af15cc12b47b792d217142e6822f043225dc3db89b1107e37ac4ac4977a26a4084512813912c91ede4b485cd0b961714117897712de1edc4b24977815a02cc312816512ee28fc3e2903107de04a402c81d292ef37ac0f88139143a1004a2b914492d3201c3158969149a25dc115822f12e228ac6f5926b14b2385450049778c1a1234248848f126a24ec42088dd03b226f44bb80b3015a08ac1178971145637ac93586ad14b2280408c87870b2925de89a897692d3193c403862b0c1a1244247886b13b629ac4c4896912692626403864f10d6276c21f860d091a123c4c4851701361d440f6862314b2174c70a8971026e28024c4c60d0c56201c3278a6b10d6276c248848f119625a642081d9137a255c4bb4515891a12442478515112e24f43b987ea907f26f42e289ba8f8b28ac2e28a24897f12fc403862b0c1a076c248848f107e37ac0f8914d279a4e0c20084210812026c3bf93d90fd224d442081d90c0e1f1241fc4bf12d2174441f8dbb097208bc50e4869811e0734a05803d004920fe2e88199100e20fc09b925124d610bc04d898907c2073c0ea817f007a00940558219091a21a44d285610dd926269288219136a10bc04d926b026e18343e283e9015601640ea483f900e18ac30684b90922123c4fe89b51c2a076441f49878432) (q (ReplayFast.packedGroup 6 0x96c19e89289093125c2b3933f1091159e24b856710d6088c90488cb26c2187c10b8b129197085c5dd486ba4122e94435820b169921ae30f93611985202e30f88fd087e0b4c86680190ff5159e2b39381092d159e2b38cc304462db22b3c567101621ac661480b892e096c40588a31812312c4338ce49017187c47e843f05a6433400c8cc3042e1fec5dd456784be125e24b846f0ace232c4058b6b041648245dc48cb892e11bc2b38219044a202c9048b129017125c23785671396096a24bc80b1196125c46648cb845e202a24bd209092d202e4658497892e243c40588cd842e2ee2405c90f092e096c679880b04462dac62488cd229a33ac110947b18e643fc64e48cd980e219c466490f845e125a47ec43f29f9232e66082191195159e12d84970ace4f0467948eda6a233ca466c51519c5159e12d88cd044a4f045b644a3897a159c251808309e1233610c88cc91b303fc89a48cd84b623349e08bba919b096c3cec3ef08ba12f409a871b81020752356d3511775198688b8e14892f096c6608c2f043208945d28b4d092e2fa433088cc892f33041128b4d04322e9412d90cf196615846178cc30d5a23648a68cbb219e32cc21f8a2728f645c46418cc527be11341108c5f085a38541a789350ba2250c65487f50fee15bc37287190e3638c43b3907311561c243ce82ab28e2125c83248e1815617bc33f8165022d23661a28cc2919b1454659434188720fbc1a048cba4122e92153c345054d145632293f30c4a122c7ee8515007123061f7845d2652204c03582e38aae536c25e42db85b60b8c20f48bf8bda4612458c8b1014e029459148b197f6028c5b046618d5a219a243c135016219aa12dc48704b619841118a8727222c02437c7e1233103f630f80fc8b9b173425a486b901233da12dc2290cc10086010825a801f0084007479d80421e72400c021100120ce01092ba8f8b1dfc68f46618f8a2b7c243886b0cc2145c54c883304162a1a330c82110662a1c1058a9915e220cc543863b0d8e19849918ac7155202a457b486b8f8a2c02330c43708ba207c3304833a6662c023e2c7c510d620ca436cd1b127e4572435c21d090e21264158b6c908f18443c3951e90671f14419483d865e0ab42bb483b8f1a1e442994833843a2d323e2c4870f8a20cc999883a87a70d0c1e9483b84222eea419c7c504222e923e2c4872722121c0e48cc2890f1f1457f848704523302405c8051012354c67a47f3887e09023e2c487045608bc56f40b7867602da356c8050d5a354c32747bb87be52f23dbc4fd28d51eb63df907e8c9f203466144878f5a33cc32787ad090e2bfc10e8b6a8f5b193c1158b0108ba08944b18a868f3711745e1478188aa46222d6d4610b591dcea3b86cd04d21ef23b4c7ad0fd11d6619994348d5b201c4068cc48c9f193c57f82111771193e10c822b1531192e22f8813175d18b620d84bc8a3f204c28f420788ce081c2f1817107bd18a630f9303219a01142318759011e248a2ebc39d0db90886a2e90fd085e04dc2f780ab02ca088420581170cfd0f4e22c83d3127113ee37384fb0fb5155e32185568b9b00542c445578aae1ea4297457f87d24fc228ec81b1b65145e30e85751ad114560568164864b0e6c19244bf90220652248c1312289123e40f932e80471aa425740218042089401143f78dce1f721eac7b50f5609b20fec2b90d01008e01181fd1462088c01041fd80421864011802103ae0fdc2bf88e107aa25d42478a670416270401181fd14ea117432285e321e205543cd8a14891f008c01083d512ea36ec10589c087ef008c0fe8a750c6627043178a671b7625d41eac21d00410b260bd82c8874720149ca811283fb22c401189c1004623b401185cc828b188441d4097825219da010c023012e266c248848f028a29740fe89c103b218441d18a670b8e17243188a4312ea210449a83d514ea008440287f31c2a285450283dd026e432a1eac023012e07f44e0814514ba0e8c53385c912ea266c49088ec87470e8c011809703fa270410b851714610e8e011809707aa25d425f80218046025c0a28a5d0c2207f44e081d90922123c31983a304c224d44a383f71462109c4048e150fd23684502877f0f2e00821fbc023012e4d341a48a7087ab025c01181fd10d90e8e0ec8491091e202a0fec023012e051452e899b074607f481081ed14a210fc4ef80a70a3907f6011809707aa28c44cd83a3028a297408c83f70802103423581f314ea17c428a8a05026e04bc0a089750cee17240fe8a6701320dfa1fbc1190046025c1ea8a31028a29744cd86110bae2124502813707ed175e011809707aa175c51843d5812e008c4cd83a3028a297422e866b226617b486e945f07aa2014a8a43d58232184401180971336212450280d10e1d0e8e0118097028a29744cd83d5023207ac1d18a3108ba18442468a670b9225d487e939b140a2014424448d88ba19044af86a08747008c04b83f70046025c4cd83d503d604640a28a5d091a124487e8a050c8a43c450a86110f0e165441983a28a2b1844404884887ab008c04b814514ba266c30883d514a2189405980ad2062433473c8a31080610045028629109204844ba816528b218b21eac0970046266c04d814514ba14542f785ed0a3a277c05880ab07aa28c4114897502ca0884100840b022e) (ReplayFast.packedGroup 6 0x26ba4dec4c10e0126ee1f68938901b201c4068bee8e630cfc39894a493731bf45be49af8ef213ec8d38bd128311bc600380848933203424c4539900e2d4a27dc6f109b213ec37889af08ba08ac1128a83087214e457a49af843208ac54a44fb89f626bc4dbc22b157926d610c822b151d13ee4d7822b09f6055c4d8c867155926bea6f86f0935b25c42994991886626424c3d1f9130d096e21f825a83bf077ca9346a38d4649ca3fdc1350ff5267e7dc8fda8eb31d644cf49ab88764df224bc3e5092d26a61f890ca84d70cfc135436f868a0dba491c34512451e2622c87888dff1f8437f432988a20ca2396c80f0e59192e21a864a934f138c81b40338d5200ca16bc42505ad132e17784ca86530574194471f8d721c7a4d2c8b118c51bc611786f093472bec56590ff0d25247e1bf85e28de3506411586f115ca055c550880713411bc6378891e93432b6c4338ab4933f30cc1978bec914f437420688a7007113fe2df879104d90af627f82bc8eb30cc41998bcc8e8f156402d88228de3480c402801d045e1602042c2b301091afe1ae87588baf1f8ca5443059f420c147c643598de21afc3a48746810b09c41ac8085083d0d661ac82730bad104e209811723f1267637a92ee93370924a2049998afa265c8194099856a02624cbc043007e169a4cac63d0bc606141fd4993a0e6133c8324991885a2cf24c6c6712049262e145944e8d5724bc35545478a8e1822353c4c3245d0bde17b86a705e1262625c8000930f00941c880988f6f0ad43db4985900e32e24c1c80718c925fe26d84cf1e0d25f64068807199525ee10c8ba892f3320463f849518f9120e27c848292ef17bc7b7496f8e1625ba4bac4c10b2d25c63c886e10fb925be1a2947492d705ec9ed872b02cd25a621d8d3292cb0cc459a49638afa4fb24b0d2a905e914d63738534815f0624057492d808624b24afc31b0b5102be1fd80ae89f3077ca4f40af89f202bc012495d85ee0bd402591f88d2b10fc8664593a16642c47e690990b261a543b8824292b30cc455e4957848e0d14869495587221d42466c8cd1c7525462f7926c919b4d8c9c144f9919a0092180c4f906010e2e1c587c307051efe3df87c7070d2516225845528c9232e05588ca8ebb1d742bc48ed87f616142a842f9800e0be2466d1f91fbd232e058837e9163385465f48a78be202620bac17f02e90e46055839090d705fc03381cc90b3019c90a47fd866243fa1e6c17f26b1055e32483cd02ae083c9088735844a08649a88b168e2b15f43108d608933201c5d5417582ea00920abc3cd0e2a055c39a84990ef319249124499893208ac10c8807153d1dce4038bc08ed705d409481ce8eb347e420f4157879a1cd4115821902ae007454b47358e2a4d446f58219079a2edc1e681568e2b0f34a0c8219045e10fc0f8815717451ab6261802482af17440ab469b85e20bd434d930a89f7201c58343cd845613ec1e689570c821e946dd8649097255ca33cc43f0c461d4425090cc82df0efc0b744fb89f608bc1e686790b0236944c14679887e035c1e38581897255722bac94d28ba19dc1fd818906fe47e43db44fb89f60f320fcc8fd27b607e492d806d0bde0094047875089f723f404bc17b07e2025ca104497887e4ff21e6d205240608bc11283cd16a112469ec840b02f64f9433b43cd82f60fc40e980810dce0d149ed80d10cfe38fc2a6867b0ab21d9a1b3c3672a450e4605880248577160424841158ef2045212dc3cd048e0d447fc8d9526e6511445340cd9b6e1cd423486e7101e3ffc3fe87a9073900c624b832b04b61ab40188929065613ec3ac80cd10361b9c1f88773125e1f743ed879107220e6c3b585750e2a19e415d87bd08c24e723b9c6e707e224bc3ee87730fb51b3636687bc8eb322c460444fb8eb22542018c6ad092e0cac12d8929006109ae135807b2a090dbe37383f129e500c624b832b0d5a13ec42c881b0c6e15c439b836f00621d6c3b5485989f648244658cc289f7125c42c86ad0656096c9c8886b09f6082c1118ba489f7206c99894ad07e21b9c3ed84fb0fba24bca76943690d72d341988b308d5b1ab424b832b04b621ac9a78cf28d5b096c24b886b128a21ac12d84970d5a2334195845b07d624e447648cd919a2516195934e919b312c1978c088d5b21ac24b825b0d5a23345b584370656444c1058bb8919b1ab4435849704b6233410c8225162523b61128b6c919b10dc19591128d5b096c43588ed04b621ac243890104321ab2435c86b12222334117891092471b9c4078922922321ac48849238f5e1bdc39987a9073a1d92488ccc104322e92435c49710d624444a2914f12460ccc5918225180d25465e4833117d125164918331166208946244923998208945a64911a41224422fcc467056610fc47e8513118a0f7c0b285f921b9144e0b881290a25244624b8911066208bc6244911892e1d6412d886b065633045f4914d197651ec2e88ca9010e0beca8248b18666330a435c4972412216662583311985212622e881d27351eb622e93b28a5f1e3c297856780fa1eb224bc567109221ac24b48499092228c24b4849892e159c4158567092e212442c820b1775216640f825b07de10cc30c81e308ba51bc21b88b119ca21640f3811903aa020425e485990b22214625883d1811243e0738efa90d7)))) (q (q (ReplayFast.packedGroup 6 0xb7a315c2251679127e4038c7a84b7011c12d849e8b5b191421c88af0916521224fc22b15950e2e22e893884b708bc023825b07da08bc02393b904b50b46150871105a10b7e1128b3684b708ac560404785be011c2ab825a85bf011c12d849f04b6011c16f834b1aea01ac2358d0d09790b7e8b8804680fb1e4403e425b808e192c023864708d61f7c0ee920311f64a8ca2f843d2a1e034427d870f03da16b412d945d0476443416f86970e7e0e2c3e68d648b5b170c129876e82671e7c6434047845e011c11281330a730f84480813b0e350c4e1f090fd24d604dc21782210bda030ca424133826614e41f4926b04422614406830d855a0cbca4081798efe1d5a099c5ad16a60fa40bc8157169a17143228b4b0f2604cc18690dc82f318ac1f48b1d16320ab40bc8b3f12d62d346c68947126e0c4c3bf830d04ba12f2186c96b169a102c200853f0b8a2d2a0bcc45506a24f740bc8d5b018a1e5c12c87f521c20c322d6c137087a07c44a98031135217142e58ca6808f08bc1128047045629fc57186490b5a37e45ec45ad89f616fc4a683f500690f8e1fd947e806b190401a4047886a0f8c11587a50f0a16b422e8939086a1914a4285e328be0344387866b008e4684a1547a58f162a2a2d6c45d0b591e1627d848d8c4a40c424681f28f072624303457f8e5e13d437f8533094f0c642539482865b109419692d48acf1a4c6c68b6c827f1c6409f455791f611ac1f48557097a1cac9a9857f0f1a159a383c77f26a61c1a3abce37292e08ea383c23b1c65155e23585570afe04ec40c40c3a4e6075201ac3fb01864da438380348187189410a88da812b07743ef846b0186359447d809525451a6631981630f3e484a1bac34f085222e434c889506e91c86310883883cb07947dd4699916e22e445589370fcd068e2168937034513ce279849311e50b762318756822f100c08b41af9e0606bc7e34095812a0b72340c68112fe270a340c4c909aa135c7844679809a12ca1abd4bb195504b61ab812d26b918a61ee92c08c1f12a429d4553913652e21cfc5c719550ac622590e882b71b8c12582a8823748245df40f1825604ec012402188660d3c08d878306e21e14413839f05620082025c04b01e2056c6fa881f0a9a197a0adc82b02b646aa1e5c61f276d056e30f93b702b620849d1815b07962bc457792530b8e2b9a1e5c15b26660f2c30789d10cf2154c05f8615104215c4904862915722a14553845503ae1bf441e832f055a520444392df10621b1c0f3836b158918a64e88407104211bc92986c70d0205342af84950c523cdc7ac86f52a0212c425791a300063d8c0c986a91ec2431c3f283d72119183e0ad93330c1e0d1c99c460f8ae21c8405f855324a60ffc2af849510063d621e5d3330796274440b878b13990f2e40b869882b72bd41e58031103e2bec307857b02b62c1c31787a503921b1c5458acb1322075c0528787024a4c74429885710ba210446e89410b2a141c3f647a5a67e46aa0adcafb103e117c31c815b275e53843258a8b23562b2c0a680a51bea101c3c380a9024a064c55691fd086e3ce43e184848f37446498e4721952e082c5424699951a082c54f468195462a0457480a9158519e6219843114f9198e6c690d926e9197630f87208c533d9496490a081e303c49c0804a872f125405386ec81fb1bf407e91ac86d3516c8d640fd9f0624f2078caf515c6012c1cb923d04462a2c30f80fd0cca10fc8668abd12b202ac0588629088e03c41b48ad70c2a102c583865d0cc6363458086790aea268a331c427128e253c49b88bb0fd211e43bf83bb077a38cc565444f8cde198a1cbc04b247a2bd4571822315160e5c402865d08d64bb43d98368872f26c49048abc810b2044061404b9606012c042879b009602145818af3155627544028817160a1b1c5648f87014e10c437e8615065e0ab441e84552902221c3c388310c8a2be43d28a8903ae079c1b592de810b012c5818af31536484421c80851aae2aaa042c1d90dfa029c218881d265e4e5c56a8abb089e0ab4065832f107a4b7c440885f1116205c1868b05072e1a62025cb0315e62b840a9920d009627148b88b05010a0cc47c3408593aa2aac5708ad50c2a021456487c51b1a15d457f4085888a109c1de88e908f22be445b86791286530a025cae108c645c4582880913aa2aac21f8085157619143f990dd0bc6517c57c80d103061a041c8945d03da2b2401f804b06622b84404844b11d20eec1a2938a93ab219c7c347c5928e24dca9787c52851247e320891e93a74824906475b8eb6156a4e8c8211ae5273e31d9322939b2abc5668a8d01522bf24e4c46104d20f6c1c694f8938f363401842b9880a0ae48fd49c5901250c24e1d09909a23c3a2a9c0a7014a29f21b4c81101860da430f8552934348244d0465d960e202457145538c8e11ac3ef88fb0aa6197234bc64708d64a8ca2f942a84871a5c12146dd8dba2ce40908b5e8dbb047408f8c688db710e4a8845bd8e6e16f2042c33b08c610fc0ee82b30109096e3ef825a83fb07f47fc436186c2548a042c08510de1c241ce839b28750a9e37382a6810b0cec1598463087e076c36d82f30d1a02ac042841f063e035436e47f388c61fca4ddc45d068626ea4e0d209165926fe2e087d292db0cfc4b649af845e2a8227dc4fb2412) (ReplayFast.packedGroup 6 0x12e417141918106064223bc0830e4d10661f781d2828b020c23b8145045e106425c853a8ac308bc4bd453b87fe12b42e8852e8833020c117847700620b8c29781390b961062297c219174512b609c857d07521ffa222c4452ac1095e4528cbe828b08640a242399b1a1dfc993414588ee08e41178083095a2e8c0a28257174a172c1ff44ad810608bc23b823927e612b42488190895b162c2b584f50c4a236c29d893f0b8a131c38d80308923021c1f889a903a604a403880fe84730864117823888ef020c868439b88ae114c61a412d82e604b211cc083175104f603a81d28107020c90488c10735020e1cd9171027a08e40418ccf073623ec06b80d1063626a2041c239073604f49048759069611ac323808302721cec47d945f279a12f483b80d124e60b2602485ab0f9a1c8a041c239073604f4904834b059200c405f846b0c9212f423b85cb1522020c77b447788d612f447d85790a9e519c3a1413d84720e6c0ee86470dfe11ac297846b027a12f2227c3cf101e1bea1cdc239073600c40bd84c327b6034418d81cd01021242214c34f077a53521d4c1390c4649642d3878f2aa10e6e1cd823907524f34a6281f108064f9420084ad002600f423b43a98a2a0e6e112839b085208e41d48560885308bc58e439b844a113c9e0839b045e2d2443389c087370894214844f045e2c741cd85618b962c7a214c4292782113a1cdc45d073510a601485610852089411c844f045e51ec30684a30b96251c54889370ae61da22b0c2250e61113e11c86490dca113c6f588230e7615841178bec8ac319cc3a0856117251d061178cb68e7707c420086450e5b153486e46e58a2a113e112844e854b021c37582fb0549113e11c8645089e11741f7890128be004c04087228a2717dc86e413d827a12a42d5447787e21c8a128c42308ed08e612885130a2a08e4904851f22e21cb466f8867045e2f9a289c2510f3a094428981650061144e11c86e52412144c396804728f61cec5f38bdd084e0cc423b473b845e219c658472d845e30b2289cc0519c2219c62342398b8a00c41288165a7b605ec04b8015026a21a411c4117a7e6045c0b887bb02c9045e23388c50bc604a428985f7022d1b9628a82508cc319846c644a396a6363459f4477877a0ac2128c22504a10e6e37284a284a309441cd88170052110404ac80f01290e6e227920911810946128874127822da2128c251278251ec1288dbb2412011c396839b1c29094612880310ba212e4548425184a251ec23b4731845e2cda23bc7311b1a251c49b92091c2a011a227c22f16a101f670a844d069e11da014c35f00fa00a43279209283100a6227802887a349ac21794c504a604dc1f483d109fe2a92227c35f0acd00a639d926b1bf201f410c835f089e096c01487570b8a219c5bc4757845e2e82227c73b24d610bc09b843d07d20f440ea9273039e1c3c2df83250e760f441f48137039e1c3c217926b03aa49cc87e85f10c9216fc09b844f298d1d06112822f16951cfe09d808303a91cee03e835f0ace4342398c22f29b10946112822f16a501f61af807d04a2193a03ec35f0ace01f2396c22516e501f610c835f00fa49ac9e0872d04b61c463888bb28e5b080c03ec07d0e4f0864aba4567a412011a20cc9a907fd0e6e49a89430acd0e0e40790fa864b0cfc337873108320e6c1928323081609ec1c143d1826e10f40ed835108c20f4413245af8dce1f6227fc3e90b7e1ec442587410e7616bc27f94b70fb11c6e25c8b9e8e2b01a4a57470f885e49ac12994c5032d0c9619f8324845b13d411645a58c4a0c542d244838c7a13d424143d1a3d20f42366c6cd0fb5193e023864f28311a5e38781ec8c9f0864115807d15390eae33a86710f79037637582a8805300c4014825b008e037432782192aea055c28084fb07561c42327c501278213ea1d5c80507c20eac3b940dd84320372315c4f50ad618f460a84c109330c6446d40dd8052011c24c862b02ae0f8493580dd2ae918ae9e08bb281bb20744b887150b7e15ac25c862b01ba521c25a84c1063214f224cc029008e537c3bc407d86924cda014c0310d2e01f412d8047045e00a432782190931193e38d82190c9d1c6e11782191741193e0ab8b76828b1e0c20e81448a73023c01240298b7e203c3d8872d00521c9c27f826d0dc21f4a24fc80f0a71086e2b5938e80fb011c10d864f100a16fc24f84fb07d225f4014807d1a2d086e023871b1986086c5dd471b808e096c34b897b04362ecc0ab871190ce2df234bc047093d192e04d832c893f5524a0c425b84b6011c10c864b093e37ac5c385c50ba22e2425c8b848c9708641178b828c5715ac1f485bf135a24c229cc3e90e5a345c014872709fd127e10c822516110b7ea6480910ef5096e4da8047845e011c12d82df18224f0460c42df8a720b7c21e81f112a630b4171c5c500610b7e1128b2c84b7096c02389b684b7011c12d878b04562ac212dc047045e08ac55a404784b60b8c117804705be35ec63142df85c6055c12d8047045e4d4462f82df229a171462e42e384b6011c117862b100a192c24f8c630c8e43c4035846b05c5192e12d862b045e011c9e088051aa6260a171c3ef05c518ae12d864b008e1a5c3ce862a8d2f096c9e0864b808e08bc5e7832f055a192c4688c5a8c97011c117825b0a2a)) (q (ReplayFast.packedGroup 6 0x5cc64283dd013e027209ec12d0ba6073a04fc029015a4fcc312809b1862032c1128cc900b22fac1978173190a0f74318809f0252439407f409f855a114c0ec90cd0806100404f80a190c22234a4e81fa813f08640bb8f730586073a04ec029013630c45f582ad065e2e9c22980cb03b210b465a93450dfa520496f878706ca0dac65e81391ee501660148225199230c422980cb0c62076421f81f1219e23f465e8cb500b20cac1f886e7013a21849ba81fb190a0554050809f0ea207b409491f912ba0bc417b87030a620e342e383b5195609eca11409f813e04a41c840a180f609ba04fc43f219a072c2f7807b20460e4204ec0290af605f408c89a9073d0166014843f03e232f430887870af6433c65a8453019618c40ec8a2d02e6321402c81ed023205f4421886103f605540af8161045e04f4050809d1002231c11585eb1082237449a85c70b2a027c423422b8c221e1c284850b045504f61ee813d020d08be3088787045e17ac42088dd126a16542868846845f18443c385050a0608ae41f884682fb18443c38275126e09842ca8507108d05ce22981d9085a058c1a7879f26ea495c430886510c6209c447889f061217f202cc05902e605f41c8405980520f74055809b219e32d421f81f1197a23f41158843039e04a40e9805900ea08ba137c26f2a0908bea238106845718443c38275126e0984423850710a21652112c0291862114c065863103b210b44918beb065e0ab41128827069a0d3c64283dd08ca0eca112c02908a621844469375061e52246424219855a10b4441836682af453465e408384324cfc6198219267e2ea410c933f019608641128759069608ac9e68bed02ae19cc0418cb684571d645f68cbf02ae0ab43c39481196d08968a68cbf0772171c656421980522ef40148c4d005208646f58cc6843300a4065863102262014216821902920fbc1018e15126a217c9ba8ca108b230dc195802908a6076449a894110be222c0fd815507f222cc1568c0a843300a40658113100a05241018e15126a217c9ba83d31941080e0148cec82ef220c1b04157914605260148cc6821f043caac40d58052044a041c6fd268a3e52014c22f0051011e1f48247092e0d143739343280100a611280830052011c11594df1515011e0148083240500a601482030052482406a40298052020ca6f822b0ef20b6c01885c508ba10e41208afa8053020c06a804708ee05dc014822b01061b6c328814909f62b720a4c0830b1617142c080308053020c014865102ae10fc018822b0b8a2b743118da5241e43340a486770fe60554a21806f159e0d3ca6a83bb054d00a6014822b15c905de115808315c50356a0c808381aa05dc22f86510e6a020a0bbc51f01aa08643288083229a05dc9a88bb682ef1944041815705c5035625b956302ed033e23381ff0bc6033c06a85f70bda257a0bbc49b096e1944324820f008e10b4014808302ae00c4306864521e2128c4a389370fd21dfc2e583450dce0fc41b78a910fb212f404386cb03a654140bb87a2896f147c328808302ae14bc018449b96a2147c4bd44999b1a036a081c57d0206126a1cec4f524590bce0ed8737093109ce21f81db03161cdc19d82b308c221bc25b82730de20e7417944998c7a4fdc06c84988ac30ef42ee422d8c4215fc11692c6895319140ee84c3093108b69c7822d0952158224cc62509ea262427c84c10c1203fc2c184988ac300040c844fb89ea189432281dd15c615ac2bf82bb28fe00040c880b30c1d0b6e6dd82da88bf19446bd808280b713d431e89892a5a18aa014c65100b613ec01480cd00b6194427d880f08ee00a412ad42f08161bdc1f487af0f5209542cb405b80b6117c2b044fb89f6016e02d856689f7016c22f822f04322e4202dc4fb22e208bc112845f00b62d4227dc05b08be434211fc33316f9016e117845f0ca208fc31f815709f6020c312941908d64a8c47d945f00b6061407f90210c8615f44ad46438ca2020c1af918f0a9e470a11fc45f0062190c33a846b0a3e23eca2f80d10daa08fc43e843f0db602cc24546db8ca208ac4d089ae8dab117c01886750a3e54f233ac45f0ca25064041852fa29a17142974405880a3f7a28fc6510ae6020a04bc56b101e025a27dc65109f6055c041445f8456117a010c44d0041117e99a845f0a3e194404188172351117e409845f0db6194404191a6812f1ccc37b87af27ce1ea418c40938252077432286770ff6025c04993108a370cbc28d45738ae604a43fd851300320e422b9c8fd097a102c21f81ed11c24332289c645026a04a43fd83fb114d0ea61f881f1027223549e6840103aa432c939851307510c9ea1f8be486030cfc3739404857715cc19382bb00ce03fc8d7830129a1193e1569320896f0cec88d449d82ea4efc01243af87d21b521d4c3a92799092624e83ae82b7056c06e912f049212da323c945186a113464440f1803e0f9407889aa85971154165457f8ad615fa2eec6112719064632281908ba31c9c8eb4445884611122d2cdf90b490b6e21c8784800f001c16d44498cea27221cdc4490735123621c848c84b7096c60b447786be193a121c1dd11d906460ee88bc806f00dc12141458bba000a041c145278205140418deb08ed016602c90e30049020e10c8145278206440418bb68a7712e401841918322) (q (ReplayFast.packedGroup 6 0xda4402815b87e20fda096c0290c2a3214703893512860cfc37392090e6e402c5d38cc92a4a1e7c6c688050259055e014856b0c4a32f442386f911b64e3c3b180b30dc2098a09ec059013a0522061c02900b217e45d38149019a02dc6648cb50c2a030c6428737027a1e1c0ab413d8f3e115c19d842d02ee2014373812d82c60d3c3b286f92a3e24d442f885b26ea509c1d240c380b209cc0a4409d87ba0cfc1ec82690e2616f202cc09d267e027458680590186187c608821716fe147460c40c3813a4cfc04e861f161a01640618db30a3a202c402851517ae219c63640c3813a187c586805901864d845ca40c3842e4d84631409d8052016404e825b24d643f461f85ed0c1604b45c590f1062608840618c2518622f2c627879f22b6109c37e862f101248843fa412d8052085c61893c1189902760148059025a027409e8313109231da09ec92103c64f0404f8029022620145de86930196198a04fc02919f10276096809f013a0fa4935822121fa182c061816102f2109c198815b101204f40bbd45b0fd10586014926b196a0c345f540c387d20884217926b026e030c47d409d8052027c02c8c6102c231e44048573013a2f520b0c02908d614542b98c6b17aa0e8c433409f805204b402c809f087a04dc1f4817710e643340f8842f24d617b42f8809b02c2085c5df8bb1101203f45bd86e71356132c4b4416180521d7c5d38cc9197a032c92b871902c105de0148059025a027c1f48137087a16c40f8842f24d6026c0bb870f268a072c043854107fe05f41988217176a2dec5d882ad0aee1bf49fd417d80521d7c5d38cb5197a058c06584951eed05de02c809f02fa085c0bb80a082fb00a46638177901e0952096c05907ba04b421c932f08b230dc40e8173026e0d448d087bf04ee54220b9c02918ed04b6a3d802900b2027c1a8812d24d605cc10b8bb1177e2024433849716f505ce0148059013e2f1421e813704ca04b487e85f10bda10bc4398cbd1076058660a856f0c2504b621e813707ba0d448d081db1efe10bc93582de813f00a403c8c60813b219c28a8c6a812700a494b40798052432202cc05900f20724405861f0a3a1d646d9880504be024c09693310a2a30cc04e81f102724f342009245298a023c93982c90979027662382511841024e03c861f00b236cc40281c9013a14743ac834b0f0e162c1dc809f000204d4289812907f619dc0498f970386243a096c0790c3e01640e4825f013a04b40b0851d0eb2187c6d988050a3a4cc428a83a902e6094464d417399c2219c6024161825a027402c80790c3e07249988db30a3a20143ac90ff01b504b604e805900f204b430f851d03920ea465f412d80f2187c02c8db3100a385449d88dd126a250c30887870af6162c12f81c9266214541dc809f023216542e389791b1a32ba04fc61f0772145448d90cd248a1a8c89440978802461203cc02900f2025c618812d184a027c627880904a236341998947179624dc8a68e151885027e0148079012e30c4096915b06be54c421680590ae62f2c1998515187e185437e936f100a240a04bc02900f201646f5845d18862484627812d184a4e6c402866080f300a402c80790662027c096809d02e6025c46a8cef1932202412840978662111c0b08029085a328c6748cef181a0d3c09c809682e70274096809f00f201643c385150662056c0b0c80904a204f20adc02919d25244606409f813e45c402c413d805232544338bde80f300a404f8059109215cc5f5832f055a0ea465e8787290201e2096d47b00b1027e0148059025a11bc4398029088e145499492a311f6055406281130662027c40290ff088a22dc445885b115a1e5c83f8719249a33b48a68c0a825b00a402c81e3025a21cc0898deb100a51ec349813d1b1a251c49b8e15040504f60148113100a15cc60688670a2a33a2096c0290a2a248465a80d5100a219c2b98bea813f00a40898805192a219c2b98bde813b15cc02c40798a2a32d2031c4c700f1016604f93910052027c04e8059085a45045c58331027a04e40318809177e1b4c5cd834f229a2dec0b08097855a185437e80a7290220f496f877f110e17a42a985aa80c700a409e8139013a2e2c02c8331013e45345bd88671762025c5df825117360f740968063279904f6014809d17160164198809f176a1e1c09e8809177e056c5bd82ad2902058604b8bb082b700a404e8059013e04f44048923177d04f60148bb50c221e1c2bd8b8b066245044748e15077624ec49e88dd110a04f45bd8867176218942b5815b0b2a171c2498bad0922470a0adc11906da192c0f7413d80522ed41a290cf0b8e2eb42b7808702b5027e04e8059027a02848a68b75171a097c0af914d17822df41288867173a027c5d9413d813a0164050825f02be04f45c6415f90122f0209ec05906620274050842d027a1f5422283bb02be228c388415f85a643945ce413d917224dc70a8bb6814300a45de409f8272027c48d406383aa073c03180fe813f0f7409e409d842e0162041c0291899016602c93910105016604194df0052020c5d38c3103b218c40658453044a332402c8beb065e0ab40b98c8507ba02749e68cbd0af61e1ca408cb50c4a40840f981190806100405086110f0e09d40d1826109e6165204ec02901062e9c61880cb044a332402c8beb065e) (ReplayFast.packedGroup 6 0x82449781798d961ef20abc02904462d0c59d8809005210a41288155066207fc2338b32827f103415a890681a704b404b820f0aae034a09ec0290e71034e014812d01a621cc9e78e6d11fd04e60148b7104463322096d3511af604a604b85d081ff00a48d840d3805210ec069840b0836103404b820f27b623c4439834512ae4ffc88240d3812e450c9ec820e812f044c02c83e5092e04dc0188353085e23f4055839102ea01ec0e5407990122dca02dc059006200cc03c88a300b501e609c857d03e24f34a5a813d080602b409481c7277a019c390405b8052044c03c803317d610c463093f30c4a016401881db02ca2e9c0ec81492796034c664811718620e6c31980cb055a016c4028535190a0d3c04b92f10e32055a02dc13f00b5025e0148c61069e2fac21893f3126a22ac1568c3104d60cfc1f886e702b61dac497949528ee03fc18e896c80670164018812d0c6a187c8e08097006612b204bc11300b200c403c812d0c3e470432e809707720ffc65b86350c3e196c4028bed0aba029c3768495197d04b601480790226016401881db17d6318465a8179025a32f20bcc0290dfa029c423893d112e501c25c8caa825b188c0b19382812f016401893db012e4f6203cc0590062044c03c86350c3e470432d855d100a206c45183b902ca12b410b83ff16fa2ecc1cb8bb68067044c02c803103b64e0c0f893cd1c7612942048523006501e602c803102ca01e49e5816080f304b403c40d9805239d2069c6250a4e03640698483082e127203cc02900f2189427a88730ad6016401884b90c7a076c179805b00020e7427c85830a6608546be407980f204b601482171ce901e6014811300b200c410b807916f62ec40968867171600a41dd83bd12e62e6a0b1c5d7137904f69f981cd204202b40ba40ff8c4a03fc012840503e504d60148beb196a219c61841298c4604e42be93cd132e23343b581cf02fe03fa08dc52d2591045e014923a82270164018800707de1dac9a88487219e37ac9a48343079a207c08983910dea19ac25c8579022e070c77b41178af236ec20c8295022e04141ff80f91eb2133c7b0411780520ffc4c9855f19cd044e21f91f907220bc2003c059006223f400381170c6a187c169865b02fe044c3e3935681df3e3c0779058822f00a400380590062045c3d88873067619ec47e818b02361f1c3e494a28237016401881750ed6074c0338024822f0164018800711fa044e0c58e3f0d59001e2b9800680d3202487f400780b200c403487b90f6211b408b867b0f561ed447e90cf087e07c40ed85970226544c1ae811b119e12e425880068237544c8d9811a82270fc447e805900621edc0ba80690f72073c0e9807b0225045e02c803100d21ec403684c305a501b6014887280d30164018843f03b607e403495130d4e01b43a881ed236617cc4a88181038a04a49e5846d022d04a602c803103f201a4353866502c20522034c059006223f421f87b702ea0b644a890cd098601a208dd22f05f21afa003c6e30f8e1f0c3b680070d5d045e20f87770b5d044e21f81db026a04a403486050d7d01a609a8129130d016602c8069008e10f488f404780b24824014804700d22c34217926b013a0fa402c8137087a0f440ea8873018749cc192409d87d20d54a044047805201a41f48059161a04dc0ed93f1085e43f4a2e80ab0bda17c42f9809d008e21ca04ec2b308d2158c8808d2f234a0bac124406980b202749da809d0c3e4d84061806900b2482406dc2171729030e04e861f26c2318c034c09d00b24ed404e861f26c201a205bc33f07e21b9c0ad9477125e1b32034c09d26b6027445183f1013a201405b80590b6201a490481130186045c06d8217047e094208bc8b1126a250c24c411382724f34a62811681870274061825f0225045e48d81cf04a6065a089ccf10b8e3372066c63b040d01a604e82d300f6027416981d300de01a40aa914d0c3e10fc866811900b20acc40280b704be0cdc18f871508861c6406681e3022618bc3fb8949113e535c06d41138d26158467840cd813a4534402825f199618bc3fb8257128d030e1dc809c816f02749ad83dd00b2118404e85b1016e04e40f881cf08060ee49d540b7813a20141dc800100b202741ee80b71146187c8e086370b62030c339873d019902de48d9303282e04d409480b6819b027430f805905720f7423085b103b6094c06681d5026a07a4291886f2681033601e852308925132061c63708c2187c0ed843f05660b4c437841f003609c406c85890a8e1d3a05bc02508064e1a04ec02900b2027405b834118c2027402c920900f102de0148c77013b01644e5802900b2030c04e88051012085c08d80292016044a04ec029013a030c216805902c6033408b80b724aa05e45cd8b7b077a0ccc474813d05622ed43bf8bbf027246d42fb838282f3085c06140cd819a085c805920900522e6c5bd8bb106d22efa066c029085a17e40668217177e2e6c5d8861502ee4534a90416380b248240b0c029062d027602c809d005201641d68872827b10b423c88df0bca0dd2096c3330dfa029c16b91ac818700a409e805901862fac0a4812d196a045c5d38029190a0d3c39b900b0ad633240b088050601058689286990776096419f86e705a21d9a096c029190a04b43bf8787197a49642fb83831992))))) (q (q (q (ReplayFast.packedGroup 6 0xea602c83a584162d921d1c249086a082c3d68bb2873f036c0908b68873710e4247414f8afa16140a7405185ce014219ed50112c10a96a2f85a485330e6c5be829904e64cc455682a504522fb2152c0fb07190a66139839b16fa18ec6048be105321a3c32d931b04de18746018bff08660e7c5f686c701b60874052834f024a1e1c556931d12520fbc42b887f06f208f42e38bf5067a0a921cfc27307362df414c868f072d0a665f08c0904e6207c5f68299072f088c1374299900a09cc4088c0f1b1a252444f881f17da112c1cb879f02ba0a642e480db1bf2300a1cdc39b041609ba1cdcc0904220e5e02c8aac871b0874137c26f27022c9a1c5c2cd050218a2067c0d5100a05dca6a877f02aa033a1c4c6191b1a05dc4a3877f10aa1b5c1c4438384be082c189434184f6082c13742d585c6082c13140ab815605d40b341b5867a0d24041819f86860d2419e832b103e2f34046819f036a00c431b9323188a171c2398c3a836b023462080a7274212e46228c3b280e234c44b8889127a0b547038847047a1dfc06d83ed2ad906a630e938e833f2f3437e8c40833b06747d98fed036a3b920cec19f1f8e0674781419f8352067c76e425b84b607040dc8ed484b73b840db8fae83db26e45d941c9964e1bf45b241b1877e0d3c3c3911c835f35cc06a4187865e09ca0c1c34102de096a07dc9bb03061174350899501f600fc01e866a81f703ec1f6838a81f7060c0e49515091a1a8422e89951b76012c23f834906d219cc0d78045097215e407d8077044103ee76580fb1e21060e0188059030654dc8ab89bb030e10e42d686450b860e0c0f64187830600c402c845d0872064c457902f117e178a0c1c45d1ed600c402c8183030e23d401880590306061c46c804b03920e34335839124e60f5c4b383690ce606be0d781bb03623b721c6c45d08720f5c242881d07a615340298187006201640c188d900960e3403a81bb1d8d0e360e480310306061c46c80530a9a19cc1b4805900960e3407d83fb007e3b2a1c6c1bf21150e0e22e94850e96178a1bac437068e50321b7c80501a907ee1078d53045504ee09d812b0c8a1cac6f8867e83e309ac404826883d306e41b3414b8b22052c8b6835282e71fc435c81730f4219b433391790e3d05ce35c8925109e245c48588910e3d036e0b981e9172a07c459e81c918c6036c1148aca83e3036c10e8aca81b705cc0f48b9503f22cf406d822318c5036e0f880db18e207a45ca836f18c636ec63a81730cbe171c0fd436f82e607a45ca81f904462cf20fcc1c90321036e0f48b9502e6036ca5641e983d207e2014c02929ed0d5e0148356809700a4025436b805254921b4c029297d0d9e01488f686cb00a454d436180522aaa1afc02917150d760148aba86a700a42ed43518052177a1a6c0290bc10d060148c24867f00a45a1433b8052315a18fc02919210c760148c84862f00a4668431380522ed2187c02915f10c360148cbc860300a462142f98052335a17bc02917710bce0148b6a85e300a467942e380522ec216fc029174d0b6e0148ae085b300a465a42d7805232aa169c02915910b260148c6e858700a463042b980522b5215ac02916090ace0148b02856300a454442a780522baa13dc02916f509de0148bfc84eb00a45f542738052302a138c029180109be0148b2484d700a45a7426980522dc2132c02916b1098e0148b6284c300a459d425f80522d9a12cc0290ac9095e0148b3284ab00a461842498052339a11fc02916dd08be0148ca0845700a466442258052313a110c02919b108660148cda842b00a461c420780522fca0ffc16321b507ee2b68c6683d300a463b861f03f631d431a865b103e07a20fdc21100b22b2a0f4cc6303d2084c56541f18052207c63b40db83e22e5406d8c631bd607e61058b3c81b7036c0f8c02918ee186c9008837005231dc0188059167a088c40f8c6283d300a40c88c7683cb202465f41e38e12541a0e5c08f29c9068e15995032215064630f90fd00b5056600c84fd02b1062e88a804d10d9041606b80d107f60f1c43e843f04a503863f087e304d9034e096809701a61c2408283cf0271034e070836f07f600a404b812d01c20dbc1a286e701a603cc00f88c30272062c5a78029097a0fec3b6840b02fa4f94402809b156e32f20c5c02904460d14082868d06de025c09680d301e60384404818b097a48240c8846302ae2d9c3fe813e831704141b780e1068a025c8fe84bd02fb100479a410580520dbc04b812d01a603cc07083450df21c2c216810502fa088c1de8b4308c612f20bec029169e32d405284bd07f6102c9f28cbd0f36211a082c029259e47f437c83f1020a088c0c5844b02fa2d0c38e8b32831700a440487eb126a250c228817d1666372c4e3410580522d3c65a80a51e9204142a68f5482fb0cc44934157805230c41118b32827f00a45a18223190903ce014941281df0d1438594e681c30dbc014813f025a4f6c01888fb27ba0d140698097027218bc1f886e702ae32145a78c6108a21e7c215817d100a1fd44a3861910aa24dc0bb8e150efe32f43ec83ab031603bc0f3809b01e603840528ecf1ee232d403d8fdf063503be3bf83f102320dc42d589a903ca0814077418b8efe10ac1f8810501f203b40f3811906e216ac4d48f9b040a3c9a0bec6e707e2) (ReplayFast.packedGroup 6 0x4dc0c08166844b0b6c1128017241508963118bd88437187427a8380840f482409a41f580b2254c01841df885e016a053c0a70146098a0d8c2c1042a028c5aa41af835e06dc0d08ec2835f3cc40d58ec082df05bc40a41898d764c620c2c19b1f9101960328fad035a3eea0c1c215064e028c5a4416f8d3a0134ab4413181b604741cf4121a40e012a05ec61b249502d6a27903c815f085479940398abe092200bd209002d00d61e083c30675005e0b28035009612e401c801701f619040ee8121017a18042088605015e457c09881ff016904c601c80170c8202b446581df09a504860b28035009612e400b80fb0c460482077c0ef04aa115411540ef8896111c11240bd8072005c077813103de00d40ee86410c1213f405e804902ca12e400b8039009603ec2d38120817b00e400b80bd06fe07d42018401277a134a098c0390d2a005a077c039002e1614077843f03ea130c1c840ef82ca00d4025801701f612e42be80b501dd02b621f9518806b04c400b864103ba13d4312856b0306201401a860902de160c10d93e6806b005c31284f5026200e432086010fc2457c05680b306fe077c01a416f82621cbc394856b002e189427a864103ba13e40b78608830704c4254801682df160c18c826d048600d2098c4b9002e03ec113806c816b08a4098403982ca0a9401c84b9016a100400b8641030603ec100816f115e122a0c1c4012a3603ec1bf88af02df048402540b5897202d40b2801701f603bc15340b5816a035400b80fb0e8e4b5a05ac0b5007e01340b786e70d0105be320872c8263095418682d9076609d2090c0ef0452175418640ef84520b5a05ac165054a00e4a8d891e815f00043ef83b905ad00e600b8641028604c41fd8623094200e200bd3e106b611741ba842d015e4b3c05a80ef069e048412f826302de201406a8d5304d2114425c801704ca095c2af8bc3042a09bc37e851a82df04840b7835b03060484057826308ba219c5e1826e8307048411f416fa412095a090c165015e0de2077c165076902d60b2835b06ea02bc02580b5100a0484967842d076a08740d781b104de1bf413140b582de0ed2057c375085a0d6c22e82a502ca077405780d5100a1e0c90480ef0306385449a83b50d420d3c226816f132a0ac40eb83bb26420d841558437068602d20c1c0d5100a1e0c10140ef86ba060c18040af82ca500c07780af079103be1ad845d0c820d1c38594e7049502be1ad845d0c82178c0c2809b03120d6c1ba82a502ca03bc0a680af0ad6500c21684b9289e0d24174820705620b44132420783ae049498e8fbf1dae214c26b820685d30c3c18b82d180520ba20c2c18506b615ac0b2853d134e0d2477b418586b60a940c2856b102e500c0ee821b0b060e7429b82fb079a4fdc3a6835907da0b421e6c35b0ab20d2477b92270eaa16da0c2c7e1030a086e2608318830b17cc22e864111b6086c024924721b903be2b584f50c82077430386ff0982129c07040af82ca0cac19780af071a0d82057c35b08ba0a940b281dd01de1c2c05784d30d1a006c2c281850c0e05342094375854a09840b2821d05a50d6e0b28152849702bc2f14185886e0d6c1ba824b12e902be0c280ae8593047c1644385a642036a10ac0a5014e09ba103c215040e193c18f42a5879a13641e6846b02ca19041c2822902a60a9402543cd82ca0e9422e80fb21ae0d241e6821d05650f3686b8349047d0f2612b821d06b90ed619f821d05710e960b2864103ba054c4a683a5028219dc1fd837f21ba13f4453841103d645ca1d2c16502a639e40368625009608a41da43779bf2054a121c4ab12ed05961f88dcb02f636ec9f093db27b205940e981cf01a2035c208811906361cac01f82430c1615341bb88a30cbe206c40283a50446092421980a503ce21744a089a4874b0e945968b2b165e158459443a596a20cc41d28b3c86ef4f6c1f8817b03a6073c25c872b02ca153408c93d908864f846e58dbb079209ac12b8261067e099419883bd079a0ddc156826f01a604f21bbc3bd069e108c4558893116e0ddc222823f0efe20141fb43cd9c4e394c14d84d51cb10f260b293e11b7604fc0b28dcb1b76055c11193db01a20fc40bd81cf0e56035c18d93d9088636ec161830d069e05241dd83c781a609d21ddc42b03ae0ab405188ab10a64c721dcc80904310ed625c82d70b7e054c9048575087a024c4a6825504ea0ecc16c88af00690ece05386fd27f620f21c2d17102910d5621d83550f1a0e121d6c5ef247d0ea62009410874b2cd434990ff16d10e8e2f8901a8737084402583e107362c34a3e439b84160e6c40f823e8737084402581f701aa2c341cd83e10912082c1d18b6d274215b48ef824907fe550c24a83430ce602fc8b281c91eb50e8e0fb856d07fe171c1e491de8737084402580d5161a085c162c20b16a109261628bb30492084402542c5858a32dc07d8b6504920de610e804a858b0924114804a84930de412482c501b62c341d18b6486f3092416280db161a2d941118cb6858b0924162846f0322088c5b242c5849232dc1628dbb176618d443883a4858b092465b82c5192e4cc45d9839b07490b1667283a9176603ec5b286190856075c22e834f049224a44e793b319be10dc092878717fe028c0f3885310ae217443f894106f2547c1629321033d)) (q (ReplayFast.packedGroup 6 0x36eca37881d053100e614183e902c2002c01c817b041e028c05383b3016105ee86a82d502f6011a01cd54302c2027c05f80390016028c053855f092a1bf47ac875d1eb500e60b08039001606d43c582d502f70ecc1c140398016027c05f867306d215e401c8f6282c3002c04f80bf04de0d0413b81610446157c13a83e1086a4354a3795431eb21d842bc416184ee12541384157a0ae03b47cc414783a6012a09dc1d50366012a096cd89035a096a092c1cd0249047e08f81a1036e3b8a08fcfb103563b6a08ec68109e2002a04cc5ff0b0a026401240ff80ce151405e84c481fb047408f8bd281b30ae41de82d281af1dc401b40c58586244406b822a81770954114835c816348240ab40ab892a002a054d17100f9027605582c124d610bc09b83e900b20bdc0ea927305c6026c04e843d05be02a407e835f09fe0c9403640ab84f604b405d813700b20bdc0ef80b1015502ee13d812d05be11bc10740a981b2127c03e4047836a051c07f400b808e002c16b80a9278e197a054c17b001705fc054881f02b6058410e800a815304a491a857107fe36ec0948083269a00c40b083ef2ae210dc3a9861d017637d4062840702aa4cc4054860b08421b1c195800b03ae48244608901027602040cf84550f3e18bc0ea811903ce214c4a1888b10b61fe42fe8309070905fe041921d0441020e40f808282f7011c9bc82d682c3011c0b083ff01f64dea0b0c07d008e537c16b4149900a0c1a023c3ff008e05940a44047829211bc01880470446002a0adc08d009505260a4822915d905269c0846f07fe088c0a4800b00b2016c17c88f10749052611482a6827708649c08cdc824b0e64025402980520ac41698125061d00a601482c904c102ee0d8891280172d6c0058b4710560992005c46f01760ffc0b2800a81772d5c132813b10122d6c05d8b5c827705245ae813b04c90526237800b04ca0ffc31d90f10152109c5ad851d1036182c11c815a82772d6c05dc0bb27962d5a05dc5b10f9d001e58680068153324c05d8c7d063e0ffc07d8b41043a2b4422e882113a2145c9d694ad17b6322c62980a9191902ee237822904462b445a08191063d01be1f8813b097209fc1d3806f050a04ec14381610d02507c2dc8149002e49a48a8818d1366007c0bd817f096612c435485a90c4602ec77b417fa5963bda0bdc3031d0e135c6964149850a0a1c0b0813b0b721a041d3806f029249a48a889b302ce086c417808c82cf12cc36484b082c30ffc0a4c06f0d9e0e9c9049152827b007c21e85a504a61a5a09dc3a705f60fc48aa4129a9be01f2089d3cb00f903be30f891b219a513c0309244819f054c21e80cf009608a4048920d1cf20504097811302a608a40488e79025e10f40f98391028248340778676822702440f99185298a19dc00b892a819f054c90685a507ea006c33b8017291d032e1cb8274814f097c111830c81470b6411182628143005c018409f842a029c13b4083903a01f60b383f100fa03544098113014204ec0fa813c80fb01f41788059019604f40da809f00fa0bc402c85d10196020c2338161045e03544028d8d128e24dc42a823f028e0ce424080db04e610841a780a3263a18643f4820303ce0dc406740cb813e01f417880590ba2058411780d5100a36344a3823f03ae01b40658161045e444c86a843702f5032e06a880500fa0bc402c823f0c3210cc0b0822f013e36344a389370fd21dfc036847b08fa032c8a18272819721540eb8451055a028c3c0882703ce3a3406d407d80fa005c0654113842e0522065c0a10106085c0a481b508b624e42e8407d80fa032c0bf407d80fa0cc40c381491b7604a203ec09f00fa01b46dd80a10c66035440289810ba209cc089842f026e1dac435839082ff0594050407d80da035417e8017014218f438c807d0ba243f4935842f0be20e6c60a407d900a005c05081d90ba2036c2168161045e37ac089820300fa09ca0bdc0db0f0209ca0b0c16102cf0acc10e8229244a08fc07d814882c305ec0b38149027a07d40b0417b8276059ea3d85d100b230dc1c580308277016c09e40d78d820c7205bd20d061a035c16d4091829202dc048822481df01bc9e740d7802e172448840918c4a0b6402d81df008e04dc21e809d03ea0fa404d8911093e0604928886b03aa0e4401e827524e6009437e843101220c9413a82df06d607642fa85f304aa11b408b93a4816f17b405b831d0187054c878820e816f09ac06188050292083c0a980d70c420ebc161834f05b20e3c21981d707e2034c0ad844f04ea1dfc2d0822b1c0e073c228893502f622ac05b82ad04a9035e0a9814901862014107826b0866182c313830d22e207ec904856b01de09541f8816702fe0ff490480170ad61b9c0698275022e028c103947f02761d8c06b89a90df2131492786cb29a5081e41d815a82ff482412a801712221e7c8b880ef0ad604d40eb86e701a609d408b80a3055a4b7c41386f9128e50720b3c2c3069e0eec4b78274826b005c8b889110c5e08aa061c0c3041e054c09a826b0292059c186817f01460f1a0bfc9110bda43c418e84330c1645c41158d8d02ee251c42a859103cd059e061820f02a6052431080d3040d04d6061835b041d030e112805b03be011c4889251087a04dc312814902ce16fc1f4817f03aa0e4406181348303) (q (ReplayFast.packedGroup 6 0x1d640b28031008a4a8c0b8933100d623ec1fd83f105250116904805700a607e4037920900ae01141f28061100a014c99881f916a203e4031404580a6015c90481f900de014c03088052662015c904817f03f22d440eb8c33190e036c665834f1b1a1864219862f0f3e0b2c4a3894902ee214c413889f05fe0e841b8804480df088c03b40618b62482402b875900a607e4195933107e201846d9824708760d54078861d00de1f6c37586df0d360a2caaa91531a1a19da037d4cd286d018e3ac8247190e332c219838880c336cc30e94ad266218ec1f8806107561aac37586df0f7a19f438695552032178c0e986a302f901861f88db30c3a52b431d87db0fae1bac36f86e30f2a19f438695552032178c0e780d1258a05f202bd3b100a701f4195934f2412034c08b404581f2079a017c22b0f3e0c72015c7d101190036006802b055200ac803800d1dd2014c7ec80570356018480a90ef072a00bc10d84e511ca000c875866925661b640b68ffd1f6e042407b80eb00e63cfc7be80450a7100be006802f1dd10186015800d1dd20a7c0318fb700de0184125406f801a00ac06e4063801a00ac14f8ee900a63f640d5811903a2012c06e8061801a3ba43428de503b207ec00190090a52148495e88fe80570034774802b035a4034017c1fb20120764001929900dd00ae0298fd9001a3ba40d58061001a3ba40178fb70056014c7ec8057035640340458062805f003477480531fb206ac060900d035a040426f9009005e1a2c0e090ef0436239c89c82190a0207ae1f8804a83830304806800d1dd2014c7ec81ab035a040426f9009040e1f0c8094101801a040477440c1801a3ba43428de5018207640fd824b0006402434f804d0a4212d42a492488183003477480531fb206ac030c4e12012081c0604053801a3ba4030900903f6014c80684e502010186029900d001a3ba434f806103b2000c102806f8a9a3cfc06f8f7c80c300347748053201a13ac080405380c2014c4864061801a0b94774405391ae01840298501001a3ba40d684df04b101860298501001a3ba40d6900900de00bc34591bb22460862029c00d0da20184804811d00de46ec412890d1f6e49dc0068ee900a6401c0e0855500aa15347be4053801a014c774406f8da2003408e86b3049d01860068ee9035a01842d18fb700de3ff42a1808ba4ee24348a4406f801a3ba40d684df0da201bc1544061801a1b4480986890552003477481ad09be01bc7fe86b72872243493b85431f6e014e0e281bd00950036029853b0019014e00684e304b6018480381eb1fb201bc7fe85b10116014c35d825280a7096c001800d2012014c79f84e916424032029c1eb1fb20184803825b0b62022c0298fb7053a209480641eb801a13a480684e320121a2c0309007050a3ff435b825b0006021ca1c8905121243ac426820324de14040ae804a80c3096c2d8808b00c2000c00686851bca13a42718559201a4024808868b03d21acc59094391f6e3cfc484803f011e213401281110aa2080c0f5850129c9096e273800c837318d415f400d8d0a3794033825b0006152c808800d0ad215347be80ff2012078c80690010b620a7414490071ffa0c8c185818910f645840dc808903320b341a9858d0b1e02ac8098fb7183e1f040e1899e837300fc0408fb7034306e402540ff808603fa006c25b0006152c033800d098a15340d093f700f906860d0900d04b623bc00141a180ce003426285b104b6000c2a5901103c6402402184ed201e01f42b580090112162c0cc835322c6143a006c25b0006019c36186cf201a3ff40f1800d20123f6402184ed201e1a1c0d084cd200d00360f1900900861b440338de5001a1b3c12f8088801b0cd40218067001a1aa43a240ff8966002433880fe84bf071c150425b8d0a379407a813d20121b1480642598406000a080c1010005081e2c68e0f2256081a129c5592021093e2a59010849706b40fd900d02264022122c6350c36196c2be95690b4e1aa43e6813b09c612cc80189970275090e30f8059263e00c211fcbb7047e537c5d1423f88de0c4c11182291622064454b423992a24c7a10fc20b043d027e111809e845f027c10b8b0e844f2d2c10b8b10844b010c258861b049d088607a90a4843f088c5d140a184a2028210dc4c706a1086626391ce840f131c1a64203898e0962005c4dd001507ee268800a83c7133c00541df8abe002a0ecc4d7001507362e7800a8363171c00541ad89b6002a09ec4d50015006e00d813c83431adc10f4105891604120cfd2c906790036070800c831b0664454418980ba06220c3c74922cd06061a281e281e3006c078417f9852191a08ac5bb022905ee02684b3096a16641228001100a0d8c80184f50fc6167c34187d282c3187c48d803f11d5044e34f867881eb132400540d981ea044a01ac03501b104de308861904bd032e7e08005208a41e483486bd104902c62ea800a81472d441058ba8813f2e841058b48813b088c10b8b1680ef25945a8404780ee002a01cc07d278200e402381371cf2024410b809c808f016415280308073011c0658047041e02c402380a30dfa4b3c01c809f065e0ab4433924f100a0dbc3bf83e92915011e01c83e102c205ec16a8047065e0ab44339481100a1dfca4580d482f70f8422e80390e7e12f20b0c4350682) (ReplayFast.packedGroup 6 0x6ce25f801283471bcc00941798f4e004a0b5c6b50025057e347801282bb1a740094153aad2004a0a4d3230025050e91a8012811b02340094141961a004a09fd31f002504e69d08012826b4c6c009412fa726004a094d33d0025049e4948012822b497c0094111a43e004a082d1c1002503ce900801281df1c5c00940eb8c6a004a06ec6370025034e30d801281a318e400940cf9036004a065c63b002503162b68012818315a400940bb9022004a05cc65f002502de32d80128167196400940ad8cae004a054c6550025029e32980128147187c00940a18c3a004a04fc8a30025027668d80128123004c30085f30bf610743028090812b08740e440938ae2004a048c65b2aca042200cc019009501f603e94631dcd01f60db81ab1f6901862a5870480b7068c3824035839a00c2017c15f175100660df8018803f5594009401b802617ec0a48000803306f4abc4017a326004481c40138252005c00c82290446024402d8012803300d4111806103ea004a00bc07d005e203c40280190b1608ac00d8093006a005c030401b80c201f4017880f0456201404a805b002f004c00d831d00fa006400b80311b1a251c49b81270df2007c16c91ad078d025600d807d101e20140488017018900be04a8035005e08a4048403580fa0ddc00c402f812a024403e809d002e00c400d831d22e208ac01a82c3069e05ac38c802f04ea0d143748356805f01f404e8017006245c4115801b063a025404882c306522284471889d069e11440ae802f026a054c05182552a46179c2da409da41a025603e86e707e200643ed892f0df6018400d83cf002e05e2048c0eb01220d9403e801b01520ad415c82db101202541b08333019e0284169409580fa02441b280a9056a0b6c404801900961c2c00f409181d607dc906408f997e4e041864079997e2b7403c821d169501e69c8830c80db01e45a84069a162078c84e4065815600b604f822e800f001c3ac802c80b306b40fd90a680af015c74281ad1a4d015e0ec813d1a5500f60b2804a805b00f402b802c807b00f402bc61f0c6e196c40f8190807b187c0ed804b0162073401889990012019c9728089289e02b4ab58409007215c48ba85450ce6019495e82852aee032a01cc03901ea078c8394039a0ca04f4833402d80ce400402592e501de0224a27829d051255ac0328403080249a42e083b08037025400d401f83ba19142b5822c803751ec00d8013003e0874075401f8072006e00d896308c603ec1ed806d003e012c15d82410c8a100c9d585e2803f006c231824100360f6c231840326e6191486e810501a2050c43e803d0365006e03e89150033006400f801b05a608a4161401f803600b416d830d00c2007c9f085c9006100b6030801f003607740a9822900960c5431284f50c8a15ac16e88af016600b42048d0903dd007e02c80610036007c90480bb04520cc415a830f00d20ae200fc0b70037006402d806100b2029c09c805b0026088c07980d304ea00e409f8451069e48241dd82548033018400d803900c2005c047801b02a60f9402b80c10026088c048806103ba191427a856b07e6027430480dd0032007c0888587017226a433785cd2385006627a864503ba19fc33b83e300324c449fa893281bb005412e878d0b11023e00d80570182004c111809102a601840ee80590c8a059427a83f3011e182404ec411081218b2047d399022a044436588f880af006c0a980d300c1006e03080570036033c02b82db013a04bc0a0843d012207cc231876f27c2037400c808f1256515200dc06100ae08a402590cf062a006c3b780ce80b303640189171102e083c02c920c80c3018490642038b364aba0fec521009a4924aa041f985360a2419041df83be09220f8c1c9041607b20f3c1a70095070684381fb1e0505b68ba955482af055c82b86a301f23d4a0add08503f63c0209bc401265500ee7828f211e463c34778818900760df2095d06d20d1045e0fd8ed08213201432a8828801b003414d8eea8203040478581e31e2d04060fd81ad214503de5f686fd049100a607b81990052206c09840fd81fa09ba07bc0f7095e1aa400495010dba011c0ef8b151e2903de0cc80290ae204c2061c0c32142076478640c381ea07ec78a4095923201f2009c12902a6083c009826f01a601f2009c12900260cfc10780398c8a030a009c01302520832009c2570252083c03e82c1002609842208095025209ac19981f104d2094407b40138252054c1f8820f00fa0b041358039020207c4134801705e636344a389370212004c008808104ba1c8c3bf8137285104266c689471106109411d84bd0802103429f813702ee1dfc8fa8387047a04ac395832d0cfe026c7ef4101901e25c41e740f7802e0bca075d4df01ab01f4451804a81531fbc07580a91022056a054c0a901d648341b2881701aa085c40982da815302a407540f18ab20cd441a40a9815223ec025861d049a153c04240eb960e03ac40d82b481d7012c04682b481bb118c1ef88c521ba17ec0fe40c18072054a01ac035063a0efc16140a384fa274a04ec22902a6024473c408b8fba436c089869c80ef3b240d68f6080e73c640f18f0c80df3ca40f18f2a80d701640184063813a028a030c20f00af025c02d926b0071014e10f8226808b01149c08052808b014c02b832b2412)))) (q (q (ReplayFast.packedGroup 6 0x65c4ce8788814f02741f7822b066a074a04ec09d09ca050a04ec6c3004a555420c4025813a049c041813f0536028403f820d041e4d2433980250009027603283ef03a6170411540818146457a004c095001101fe04980cf017101ce0998cca807b027c01e800880ab01540d681fb1ce1015669581e31a4500ae060804a801f044c09d400d83fa044a002c005001a124c080400d8d86001424980e5001e00ac00680551a6205b40398ee50fa2074c0f34073801a04a202ac00d01ba02dc002800d0d8600ac249800f01ca20143e88001038205b40dd8146801b00ac2a68005022e039c015854d000a045c05180930926003c07683c51df20a2c05f91930686034c051920700960594006402b800a00ac07a8f10805707ec002400f814203049c7400581ca00140398055001e028406e80c109ea02740d4804901021a7c361954102f6492c3ad9555005615fc0ce81d101a9003e002800f00ab3a7473b869f06c5003e039800501ca01fc2a280bb006e015426080bd001e468c02d816d01521f4a02ac0e5006e45bc2a6854b11fe200c00b8069014d003e072803722de15342a280bd023644548d18f671fa240d47d390bf1fea042c0db823100aa0dcc00740bb80fe02ec03940d783a61f243e8821e817715340738f9e80ff01fc03981d9213501fe039800501ca01fc05d80bd2346020203fc073000a01fc05dc0170101029e81a8fa7217a414485f8fd1031243b4292407f8be201cc00280e500fe02060ec90ae80ff468c08981fe80e700140728f0b1e2e34c434f8073095e12cc06980112326492c2a2810480e71b0c34f8d3101ca037427a809d02f6012476e84b50c9a162c0dc919d1de600c4aaa8f1b039a00ac77282211e05001607281ad1e1634c409e8f11000a3c6c0608037804603742a2919c800b04f47888d3101ca00dc0028549066a3b94060916f1dde151402d8803249200c476e81cd00bd016e0608545066a02f488a8124806f04f47888771018204f47888d3101ca45bc777805b0b1600dc76e806981ba1514924405ba2de3bbc88a8edd0b2200da016c0eb01a615f40164059895e19e425981250276089c1ed819280830164039402d821202da00ac859289e00540b0400b819e002a00cc673052a0a6c34d400b803202a4053800b125a263433986f9100a00042a68067076e151401684f912aa009c19a816d03ba1054207807f28a20a5c14083b0804f029c041820123fd006600581df131a019c1db820500964b9400c87c71f8900660058067131a0edc102808925ca012c0ef892d0032009c3e68fc48033077c0058067131a0edc10292e500961f447e2400b808204ec984800b023a061c09d930902b607cc08e80dd0eb608140df804a801702a4020867301062014000801900b6002c4c6808080b701044c680a90032201400081dd02d901460e6804a8033074c00c4041a60e2634339808301761be440280010fa2010405380a900d2153402880d7040203dc17382ed05de0b841bd807f04f2016c1ed810e81ef1f4402080a7131a01a42a688050002020c054867300a2035c100812b11fe03dc3a882eb054504ae2a280a9014e020c4028001098613e44aa80f787e247fa06bc1c5010305b40c6804a80a31be4092955502da07740f081db00fe47fc0ba8d4300a101a63e880410f9a14ac352816f006207340f54041823a00f4a80402780d2009c020803f0102000c02580b10b26078c84f80d71f9502560698998807b034c0824025804a025401e81ec813707b410980f68133088c5b4406f81ba04d2032c02d010e020404f81670962168c09c880502b100b60b28007840a024c003400b812e018a003c205000e002c0c880630017021c07581ef02924f040418127068606d409f8281014215342a58673001607c48288fa7061642f2012c20b0391002e05f91df04920854055806f00160c2c7a2400b83c63d72003c29b010e1b9c093800b004a059404f8007005a02ac02981390f960572012c29b05120184102400d80ca014a005c29b024e1b9c144829d052a081404380750332002c3e087cb043e04fc0e1854b0a9a01840508157004a00347c88fbd208241bc1b6805d236d009623880ed060a30ca005c2050536049c37380d9053a0094005822502ca153404c8fa301da41c204cc475058a00ba005c0eb05361be403f8205010e01ec2a28109010201d4368855d0016232443a86e7013e19cc12485190136153404c40258dc61b7c102808700f60204012829b024e1b9c14e86e3040a1f5c1ea873d0a9651243ac812b20e1009607080eb0152151427c802503c204242c1826d0a960af2115c0830fb508861b884f682b3054c0ae80eb098612e418d800102b205ba10cc57d043101a6034813d0441056e0ad80f503b23bfa102c205017205940a180cf00c5004e7c981e31f21001e0038012835306a4009415782ae004a084c1090025089e1228012844b090c009421f8472004a015c02b002503fe07f801284370894009408b8116004a10ccf75002506e60dc8012818f031c009420f8796004a106c473002505860b08012840f226400940e981d2004a0b3c1670025081690b801282df05bc00940bd817a004a0fbc91d00250216042801283eb0eb400941f38746004a0c5c18b0025033606680128323064400941ef90e2004a0dec5d90025) (q (ReplayFast.packedGroup 6 0x1dfc5f689471292252c42a889f108a008408c813b00ea041c06488b5002a036a020c07f0076027c0098003014e01141bc8b50807701fc04f80030446085c114804b0076011458b403b80fe007c04f8217044600a40978003007601049048b16808301fc10b8223162e01fc1118b3500fe08a40258165006251ec11180010d261854213886704a205dc137870701b500ee03f822316e500a603f809f0491000e06e803b003e000c06080ee800700ec0148017000500a60ed81150a8a00a201dc09f0076005c0258211047e03ec11480788077007c00b809f006f02c4025403391f602142a781f6802b075c00a402d80e2523a015c0d3011500a60168114804b034c0b1402380fe0352010c6191afd007603f829880371dd41014017804a064200ac1230041004e03f801302d215340a1401381ba020c0de80252355004601981d2801b01fc124400b804a01fc0ca834b0eb2089405f80131d8a353c06887df018a002c0d68f4b1e9e003401b91a302a6005a005c0bf0eb20d2c00981fb1d89002600091a300461f72002c1350f2900061f8809f0002000e0288030800303ac1f88001002a000c14b89a70522019c0fa944f040e4b9404080b90096513c04480cf0016077c05a81450719000e00a800107ce0fc4075802b023a015c001804d029e001405180d30299001641680ac8007000c000802b002a03ac1f383f100d6015c08e80eb01b2012c0b3801b009212bc0cf8181066e077c91b811f0ab605e40148008800700040158057023a00541f383f1003a012c00d802325924454a8080050006077c067803b137e013c02e4003823a1df4075800300ee047c16785b90102004200dc0d30036492a00ec00100c9005600081f2802303f4004c0471db5000600080e907e203040088009002a024402d40118002005419a80110f860fc4060804b01260fb406c815d004d005600080eb037a005401580010fa6130406083e707e20fb400e80410d520162020c0c10096024c06c80410432009e058803e803b400c0a6805501a6175c3804015805600043e983f10182130c1f383ed052e0a44157828500c24b9404a8093002a486c17a8759049201ec05740018a9a130c06083e707e20fb440287c70f9a02a40058001003a017c14b8015062245d4013405f80be001200ec01d0205017e075854509f20304025854d0986024c0c69175024a3f740a689550135013e28881ae807f0794678402b87e21f440158031011a0142015c0eb0dce0fb43e8802b016e028c903402b8fa2021c0254011805602e400880bd0332013c14b803f0332019ca27819b1f8603e479d404f833202e4008804f007f00fc42c404f817a06940c2402b81720044019802a8023004401dc0c30076013c85a81d91e31013e0d6813d1e2900ee00b80eb02d602b405091a2802f023400b40118076004405e804f0196010400080c100fa00dc8b78069019a06b47788f2300be3b7a066d0c32076017c7e940cb9a7a06b4752407d8182016c401404f8076004402080bd019616cc01880eb251a013c295811b000a01f4060802280fb032c2d98041031601f2065cf25035a431203ec07d035a3c8c7788edf046e052a03ed0c320763da47e982cf029500ee0088041000202f403e9003039a06ac0188d3d00b61f4a008c0bd034e00ec00880c10196465201dc0bd01be069c06b81fb019a153476980bd11fe464c77a80c10a9600c40e685b300963c9411287c90f820a2c01d8ecd01c60a3c77e40df818240e206bc0bd1e1a15340d58fa30182012c11280d723260a2c06f8f5e81af02f478681ab019b0304065c0d7009502f60668ff3018203347f980c5017a3fdc0668ff31bbe37840f181ad1fe203fc77340bd819a3fcc07284ef01ba032c05e40e5819a3fcc0628ee71bbe37840fd8ff12346005c06992aa819b157405c40bd817a21644d3803f1fe23ed40f18ff7053a03040d08fee817b377c6f08ee703f606b47f88ff7001a01f401540b38d8605b2043c0a1027d01ee09880d480cb028407580b280bb00e404982488087201401ec0dd037900e640280b88027021c009855d019600f42ae80388027021c00980c107e2032c04b803d0179004e1f880cb012e019400980bd008612cc33883b68027004c04b8043058e086c30180fe8027152c2a6806501960edc35888ff24ea00c404b81990066071c073805d002601ec0f180cc80bb419c83d8f9320fa410c82d9079072608cc02e830b04ce21dc43c891701c9039e03f898c81cb1a4437788330f321c92066d067208241ac8378189072643ac0b9890520e2143c00590688197032c0328030819716c480040bda0ca41cc82c81e91f7d025e0e1803280f7415c82d83671f7501c6038807f032e03cc0668111246e0fec2ce4033813e01ec012807f00c60504019407b813e3f7406585e3080201ec0518097230901ee7ee81cb010e01ec03f80250196360c2f1800b02ca00c405e834b051a0ea205ec07b00160fc40e780cb1b06178ca3d817d05f616c480083f10542263c93a87d881770094053c07f00c501ee032808724ea02e4032807b232a082204ec1b1011d0096012814280d702840594025818a0094093829b00d50096035802507d649d4115406b824e0094035809d013e029c00f80c5018e17cc2fa80d3023a11fc25d81d503a60434026890102a2) (ReplayFast.packedGroup 4 0x20140218013005e013c00280010fb60a5417a808d007a262c0039000800b2014008804300021f5c3ed86e3011a039c024802d008a08d415b81f9003210ec0024019900a023414d86e3005a0adc0228013005e00644cd80410076005c42c404f900a010c00087db011a004c200804f0032010400b818e8083082c020404f900a00043ed8295053604da021c0010fb602349ea81a3052a100420681871a09004602180108067000c4028033007a013a008c039066a0004009801123fd013e05d801323fd00ce0018033009900e60628038809b004c402815f0446010200fc00d0dfa007a00ec3330039001606e8004804f01fc013403f80fe00fa00cc07f0031012603f9306805f01fc017404780fe077a022c07f2465010603f806c8077037460a402d80fe1c32014c07f0ce5008606e8608803f01fc5f6401580fe0d2a001c01300fe000c06980a300c600840148015003d00a603f80a301420482010c07f01a6028c04c8cbe803f059401881b1018a007c4d48097225d007e1f8947b002205c44d4804d0059005601981f701b2014c06281b10061000e03f80030026018c03f803b0026000c5a8807f2412010401d8029013e007c0ef8001025e004c30b80a5043a012c008816528f60554018817f0866332c6198073190e05dc31788670fea))) (q (ReplayFast.packedGroup 3 0x240118013007e00e405840098046201406380d90069001640280c70026001404e8030800b20140638013011e023401b801301b22014063808d0012005c0c180bf001a00a401f80ab003e3d6a000c003100a02340098033000a0774007801102ca000401b807880030004046802500550046402806f100a004c0188011036200fa008c08501e23592007c039000500160018805018e000c402808d000200443ed86e3000a2c2c007400580060014003c01701750016000880500221f6c37186df01c200143eb808d0026012c05c818d0a8a152c0d1802701a600940598021003604b2002c805002200043ed829b0022) (q (ReplayFast.packedGroup 1 0xc40280c70002000c402808d0012005c0028047001a0854005804d000d002e0468017017e004c06c81b30016007400a8f4c801b2014046805c8013) (ReplayFast.packedGroup 0 0x1880500de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35166 : (runProg 6 (evenMask 217) (s35166,get4 s35166 0) p35166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h80 h84 h99 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,Z7493,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4447,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6397,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3527,Z7686,(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),Z4911,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1653 u80 80),Z5656,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),Z6565,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3773,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1152,(R Z5043 u56 56),Z1152,Z1152⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨Z2763,Z6831,Z2763,Z2763⟩⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6128,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2952 62),Z7085,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3310,Z7525,(R u65 Z29 65)⟩,⟨(R u16 Z790 16),Z4519,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1500,Z5525,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6445,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z260 8),Z3578,Z7747,(R u8 Z260 8)⟩,⟨(R u84 Z1037 84),Z4955,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1749,(R Z5698 u56 56),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6664,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1196,Z5093,Z1196,Z1196⟩,⟨Z1951,Z5988,Z1951,Z1951⟩,⟨(R Z2809 u56 56),Z6880,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u44 Z569 44),Z4187,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1382,Z5259,Z1382,Z1382⟩,⟨Z2181,Z6182,Z2181,Z2181⟩,⟨(R Z3021 u60 60),Z7133,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,Z7568,(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z4570,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1552 u126 126),(R Z5555 u56 56),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2421 109),Z6480,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z298,Z3633,Z7835,Z298⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5738,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2603 113),Z6714,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,⟨Z1236,Z5128,Z1236,Z1236⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨Z2831,Z6951,Z2831,Z2831⟩⟩,⟨⟨(R u44 Z585 44),Z4235,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1419,(R Z5309 u56 56),Z1419,Z1419⟩,⟨(R u99 Z2235 99),Z6228,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z3080 124),Z7233,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7641,(R u65 Z115 65)⟩,⟨(R Z958 u20 20),(R Z4659 u56 56),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6520,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3718,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨(R u99 Z1847 99),Z5801,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u124 Z2665 124),Z6768,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z530,Z4075,Z530,Z530⟩,⟨Z1309,Z5159,Z1309,Z1309⟩,⟨(R u8 Z2045 8),Z6082,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2886,Z7010,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4354 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,(R Z5450 u56 56),Z1451,Z1451⟩,⟨(R (R u44 Z2268 44) u60 60),Z6292,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7319,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u62 Z3268 62),Z7502,(R u1 Z7 1)⟩,⟨(R u16 Z778 16),(R Z4455 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1488 93),(R Z5495 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3534,Z7696,(R Z189 u72 72)⟩,⟨(R u84 Z1025 84),Z4916,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1657 u80 80),Z5662,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2524 49),Z6610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3795,Z406,Z406⟩,⟨Z1161,Z5059,Z1161,Z1161⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨(R Z2133 u97 97),Z6140,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2970 u60 60),Z7093,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z7540,(R u1 Z36 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4530,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6450,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3586,Z7761,Z267⟩,⟨(R u84 Z1041 84),Z4960,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z3855,Z486,Z486⟩,⟨Z1200,Z5102,Z1200,Z1200⟩,⟨Z1961,Z6000,Z1961,Z1961⟩,⟨(R u103 Z2816 103),Z6891,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z573,Z4202,Z573,Z573⟩,⟨Z1396,(R Z5264 u56 56),Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z6192,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3026 124),Z7165,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z7577,(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4587,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z5572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6488,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z303 8),Z3653,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨(R u44 Z1829 44),Z5746,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2614 113),Z6723,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨(R u84 Z1245 84),Z5139,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6048,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2867,Z6971,Z2867,Z2867⟩⟩,⟨⟨Z605,Z4251,Z605,Z605⟩,⟨(R (R Z1438 u20 20) u60 60),Z5425,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),Z6244,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3087 124),Z7247,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7647,(R u65 Z125 65)⟩,⟨(R u84 Z967 84),(R Z4678 u56 56),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5618,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z6532,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3729,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1135,Z5014,Z1135,Z1135⟩,⟨(R u99 Z1854 99),Z5810,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u84 Z2673 84),Z6794,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z534,Z4083,Z534,Z534⟩,⟨Z1316,(R Z5174 u56 56),Z1316,Z1316⟩,⟨(R u103 Z2058 103),Z6094,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2890,Z7026,Z2890,Z2890⟩⟩,⟨⟨Z714,Z4375,Z714,Z714⟩,⟨(R u124 Z1455 124),Z5458,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2310 45),Z6360,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7341,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3296 124),Z7508,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4475,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6420,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3547,Z7725,(R u65 Z226 65)⟩,⟨(R u84 Z1029 84),Z4926,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5667,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,Z5066,Z1180,Z1180⟩,⟨Z1940,Z5968,Z1940,Z1940⟩,⟨Z2783,Z6858,Z2783,Z2783⟩⟩,⟨⟨Z561,Z4151,Z561,Z561⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨(R u44 Z2152 44),Z6154,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2987 124),Z7108,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,Z7544,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5537,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2395 45),Z6461,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z290,Z3595,Z7805,Z290⟩,⟨(R u29 Z1057 29),Z4966,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1760 u97 97),Z5718,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,⟨(R u8 Z1209 8),Z5109,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1967,Z6012,Z1967,Z1967⟩,⟨Z2820,Z6901,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z577 16),Z4211,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R u124 Z3031 124),Z7180,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z87,Z3430,Z7618,Z87⟩,⟨(R u84 Z925 84),Z4603,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1566 29),(R Z5583 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6496,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u103 Z341 103),Z3677,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1116,Z4992,Z1116,Z1116⟩,⟨(R u44 Z1833 44),Z5769,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2628,Z6743,Z2628,Z2628⟩⟩,⟨⟨Z510,Z3935,Z510,Z510⟩,⟨(R u93 Z1281 93),(R Z5144 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6056,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2875,Z6981,Z2875,Z2875⟩⟩,⟨⟨(R Z615 u108 108),Z4326,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1443 124),Z5434,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2253 44),Z6256,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3096 124),Z7278,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3495,Z7651,(R u99 (R u65 Z129 65) 99)⟩,⟨Z979,(R Z4695 u56 56),Z979,Z979⟩,⟨(R u16 Z1623 16),(R Z5634 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3735,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1142,Z5023,Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R Z5849 u56 56),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),Z6805,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z539,Z4099,Z539,Z539⟩,⟨Z1323,Z5186,Z1323,Z1323⟩,⟨(R u103 Z2064 103),Z6102,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2895 49),Z7041,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4406 u56 56),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5464,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2315 109),Z6372,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3216,Z7361,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,Z7514,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z786 8) 16),(R Z4499 u56 56),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1496 93),(R Z5517 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6434,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z244,Z3570,Z7742,Z244⟩,⟨(R u84 Z1033 84),Z4931,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1733,Z5688,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6628,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1190,Z5088,Z1190,Z1190⟩,⟨Z1947,Z5980,Z1947,Z1947⟩,⟨Z2787,Z6873,Z2787,Z2787⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨Z2171,Z6166,Z2171,Z2171⟩,⟨Z3011,Z7118,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,Z7555,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4551,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5546,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6472,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3615,Z7811,(R Z294 u72 72)⟩,⟨(R u93 Z1082 93),Z4972,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5724,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2586 49),Z6706,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨Z1229,Z5118,Z1229,Z1229⟩,⟨Z1971,Z6020,Z1971,Z1971⟩,⟨(R u103 Z2827 103),Z6914,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u44 Z581 44),Z4219,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1412,Z5298,Z1412,Z1412⟩,⟨(R u99 Z2230 99),Z6216,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z3035 124),Z7207,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7635,(R u1 Z91 1)⟩,⟨Z936,Z4651,Z936,Z936⟩,⟨(R u93 Z1580 93),(R Z5594 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6509,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z3707,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1121,Z5002,Z1121,Z1121⟩,⟨Z1837,(R Z5779 u56 56),Z1837,Z1837⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6753,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,⟨(R u93 Z1293 93),Z5152,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6064,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2880,Z6993,Z2880,Z2880⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4343,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),Z5442,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6280,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7308,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3501,Z7673,(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4719 u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1628,Z5646,Z1628,Z1628⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3756,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1146,Z5037,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5865 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6824,Z2734,Z2734⟩⟩,⟨⟨Z544,(R Z4107 u56 56),Z544,Z544⟩,⟨Z1332,Z5215,Z1332,Z1332⟩,⟨(R Z2082 u72 72),Z6118,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2933 113),Z7067,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4427,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3237 u61 61),Z7390,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z7495,(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z4450,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5490 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6398,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3528,Z7687,Z182⟩,⟨(R u84 Z1022 84),Z4912,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1654,Z5657,Z1654,Z1654⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6568,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3774,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1154,(R Z5047 u56 56),Z1154,Z1154⟩,⟨Z1925,Z5946,Z1925,Z1925⟩,⟨Z2764,Z6834,Z2764,Z2764⟩⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,⟨Z1354,Z5224,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6130,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),Z7087,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u126 126),Z7527,(R u65 Z31 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4526,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1501 29),Z5526,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6446,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3581,Z7754,(R u8 Z261 8)⟩,⟨(R u84 Z1038 84),Z4956,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1751,Z5701,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z476,Z3850,Z476,Z476⟩,⟨Z1197,Z5096,Z1197,Z1197⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R (R Z2810 u39 39) u56 56),Z6882,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4194,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R Z3022 u60 60),Z7136,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,Z7572,(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z4571,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,Z5567,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6482,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3635,Z7841,(R Z299 u72 72)⟩,⟨Z1096,Z4981,Z1096,Z1096⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5739 u56 56),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6715,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z503,Z3880,Z503,Z503⟩,⟨(R u84 Z1238 84),Z5133,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨(R u103 Z2832 103),Z6958,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z593,(R Z4238 u56 56),Z593,Z593⟩,⟨Z1425,Z5418,Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z6230,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3082 124),Z7237,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7642,(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z4671,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5604 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6524,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3722,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1132,(R Z5008 u56 56),Z1132,Z1132⟩,⟨(R u99 Z1848 99),Z5802,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6771,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,⟨Z1310,Z5160,Z1310,Z1310⟩,⟨(R u8 Z2048 8),Z6084,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2887,Z7011,Z2887,Z2887⟩⟩,⟨⟨Z671,(R Z4355 u56 56),Z671,Z671⟩,⟨(R u124 Z1452 124),Z5454,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6352,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7320,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3274,Z7504,(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4467,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1489 93),(R Z5499 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3536,Z7707,Z194⟩,⟨(R u84 Z1026 84),(R Z4917 u56 56),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1658 u80 80),Z5663,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2525 49),Z6612,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨Z1934,Z5960,Z1934,Z1934⟩,⟨Z2776,Z6843,Z2776,Z2776⟩⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R u124 Z2975 124),Z7094,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z7541,(R u1 Z37 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4531,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1506 29),Z5532,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6452,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z281,Z3589,Z7765,Z281⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3856,Z488,Z488⟩,⟨Z1201,Z5103,Z1201,Z1201⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨Z2817,Z6895,Z2817,Z2817⟩⟩,⟨⟨(R u44 Z574 44),Z4203,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6193,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3028 124),Z7171,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,Z7587,(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4595,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),(R Z5573 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6489,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u8 Z308 8),Z3671,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1108,(R Z4987 u56 56),Z1108,Z1108⟩,⟨Z1830,(R Z5749 u56 56),Z1830,Z1830⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6726,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,⟨(R Z1251 u72 72),Z5141,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6050,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2868,Z6972,Z2868,Z2868⟩⟩,⟨⟨(R Z612 u80 80),Z4314,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5426,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2247 44),Z6246,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3089 124),Z7249,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7648,(R u65 Z126 65)⟩,⟨(R u84 Z968 84),(R Z4679 u56 56),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1595 93),Z5620,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6537,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3730,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨Z1856,Z5838,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6796,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z535,Z4087,Z535,Z535⟩,⟨Z1317,Z5178,Z1317,Z1317⟩,⟨(R u103 Z2059 103),Z6096,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2891,Z7029,Z2891,Z2891⟩⟩,⟨⟨Z715,Z4378,Z715,Z715⟩,⟨(R u84 Z1456 84),Z5459,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6362,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7342,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3297 124),Z7509,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z4494,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1493 93),Z5511,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3563,Z7726,(R u65 Z227 65)⟩,⟨(R u84 Z1030 84),Z4927,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,(R Z5668 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6624,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1181,Z5067,Z1181,Z1181⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R Z2784 u126 126),Z6860,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z562,Z4155,Z562,Z562⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u124 Z2988 124),Z7112,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z7545,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4538 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5538 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2398 45),Z6462,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z291,Z3596,Z7806,Z291⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u97 97),Z5719,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),Z6700,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨(R u8 Z1215 8),Z5110,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R u103 Z2821 103),Z6905,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4214,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1409,(R Z5281 u56 56),Z1409,Z1409⟩,⟨(R u44 Z2199 44),Z6210,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3032 124),Z7183,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7625,Z88⟩,⟨Z926,(R Z4606 u56 56),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5588,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6501,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z342 103),Z3679,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1117,Z4996,Z1117,Z1117⟩,⟨Z1834,(R Z5770 u56 56),Z1834,Z1834⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6747,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z511,Z4050,Z511,Z511⟩,⟨(R u93 Z1286 93),Z5147,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z6058,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2876,Z6982,Z2876,Z2876⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4327,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1444 84),Z5436,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2255 44),Z6264,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7282,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3496,Z7661,(R u99 (R u65 Z130 65) 99)⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨Z1624,Z5638,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3737,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1143,Z5024,Z1143,Z1143⟩,⟨Z1871,(R Z5853 u56 56),Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,⟨Z1327,(R Z5189 u56 56),Z1327,Z1327⟩,⟨Z2068,Z6108,Z2068,Z2068⟩,⟨(R u113 Z2921 113),Z7042,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4407 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),Z5468,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3233 u61 61),Z7376,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3307 124),Z7520,(R u65 Z25 65)⟩,⟨(R u16 Z787 16),Z4514,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3572,Z7743,Z247⟩,⟨(R u84 Z1034 84),Z4932,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1735,(R Z5689 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6654,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z465,Z3825,Z465,Z465⟩,⟨Z1191,Z5089,Z1191,Z1191⟩,⟨Z1948,Z5982,Z1948,Z1948⟩,⟨Z2802,Z6875,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z566 16),Z4171,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1378,Z5253,Z1378,Z1378⟩,⟨Z2172,Z6168,Z2172,Z2172⟩,⟨Z3012,Z7120,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z7556,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4554,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5547 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6474,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3619,Z7816,(R Z295 u72 72)⟩,⟨(R u93 Z1083 93),Z4974,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5732,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2588 49),Z6708,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨Z1231,Z5122,Z1231,Z1231⟩,⟨Z1972,Z6024,Z1972,Z1972⟩,⟨Z2828,Z6916,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z582 16),Z4227,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1413,(R Z5299 u56 56),Z1413,Z1413⟩,⟨Z2231,Z6218,Z2231,Z2231⟩,⟨Z3038,Z7227,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z7637,(R u1 Z99 1)⟩,⟨Z953,Z4654,Z953,Z953⟩,⟨(R u93 Z1581 93),Z5599,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6512,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z346 103),Z3708,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1122,Z5003,Z1122,Z1122⟩,⟨(R u44 Z1838 44),Z5782,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6756,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,⟨(R u93 Z1299 93),(R Z5153 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2027 103),Z6070,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2881,Z6996,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4347,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5444,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6284,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7309,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3503,Z7674,(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),Z4904,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1641,(R Z5649 u56 56),Z1641,Z1641⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3763,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1147,(R Z5038 u56 56),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5906,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2743 62),Z6826,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,⟨Z1347,Z5217,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4430,Z750,Z750⟩,⟨(R u29 Z1474 29),Z5475,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,Z7396,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,Z7500,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4451,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z5493,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6400,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3531,Z7689,(R u84 Z183 84)⟩,⟨(R u84 Z1023 84),Z4914,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,Z6606,Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3793,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1155,Z5050,Z1155,Z1155⟩,⟨Z1927,Z5954,Z1927,Z1927⟩,⟨Z2770,Z6838,Z2770,Z2770⟩⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6132,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2964 62),Z7089,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3318,Z7529,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4527,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6448,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3582,Z7756,(R u8 Z262 8)⟩,⟨(R u84 Z1039 84),Z4957,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1753,(R Z5704 u56 56),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6670,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,Z3853,Z478,Z478⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨(R Z2813 u39 39),Z6883,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 Z571 16),Z4195,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1386,Z5262,Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z6186,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3023 u60 60),Z7151,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z7573,(R u65 Z66 65)⟩,⟨Z908,(R Z4574 u56 56),Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5568 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6484,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z300,Z3639,Z7842,Z300⟩,⟨Z1102,Z4984,Z1102,Z1102⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5742,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2605 113),Z6719,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨(R u84 Z1240 84),(R Z5134 u56 56),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6036,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2833 103),Z6961,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z594,(R Z4239 u56 56),Z594,Z594⟩,⟨(R Z1434 u20 20),Z5422,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u44 Z2243 44),Z6232,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3083 124),Z7240,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7644,(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z4674,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),Z5607,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z6528,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3725,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1133,Z5011,Z1133,Z1133⟩,⟨(R u99 Z1850 99),(R Z5803 u56 56),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u124 Z2671 124),Z6774,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z532,Z4079,Z532,Z532⟩,⟨Z1311,(R Z5161 u56 56),Z1311,Z1311⟩,⟨(R (R Z2051 u39 39) u56 56),Z6086,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2888,Z7015,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z682 16),Z4367,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1453 84),Z5455,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),Z6354,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3169 62),Z7331,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u62 Z3280 62),Z7506,(R u1 Z11 1)⟩,⟨(R u16 Z780 16),Z4470,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1490 93),Z5502,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6412,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,Z7709,(R u1 Z195 1)⟩,⟨(R u84 Z1027 84),Z4920,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5665,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6614,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1169,Z5063,Z1169,Z1169⟩,⟨Z1936,Z5962,Z1936,Z1936⟩,⟨(R Z2781 u126 126),Z6847,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z559,Z4147,Z559,Z559⟩,⟨Z1359,(R Z5231 u56 56),Z1359,Z1359⟩,⟨(R u44 Z2150 44),Z6150,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2976 124),Z7097,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,Z7542,(R u1 Z38 1)⟩,⟨(R u16 Z796 16),Z4533,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5535,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),Z6454,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3591,Z7767,Z282⟩,⟨(R u29 Z1044 29),(R Z4962 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1758,(R Z5713 u56 56),Z1758,Z1758⟩,⟨(R u113 Z2558 113),Z6688,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3857,Z489,Z489⟩,⟨Z1203,Z5104,Z1203,Z1203⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨Z2818,Z6896,Z2818,Z2818⟩⟩,⟨⟨(R u44 Z575 44),Z4206,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1406,Z5272,Z1406,Z1406⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨(R u124 Z3029 124),Z7176,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,Z7596,(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4599,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),(R Z5577 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2452 44),Z6490,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z326 u39 39),Z3672,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1111,Z4990,Z1111,Z1111⟩,⟨Z1831,Z5754,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6730,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z508,Z3885,Z508,Z508⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6052,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2870,Z6974,Z2870,Z2870⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4315,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1441 84),(R Z5427 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2249 44),Z6248,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3091 124),Z7266,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3491,Z7649,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z969 84),Z4691,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1604,(R Z5621 u56 56),Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6538,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3732,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1139,(R Z5017 u56 56),Z1139,Z1139⟩,⟨Z1857,(R Z5843 u56 56),Z1857,Z1857⟩,⟨Z2681,Z6798,Z2681,Z2681⟩⟩,⟨⟨Z536,Z4094,Z536,Z536⟩,⟨Z1321,(R Z5179 u56 56),Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z6098,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2892,Z7035,Z2892,Z2892⟩⟩,⟨⟨(R Z718 u80 80),Z4402,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5460 u56 56),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2313 109),Z6364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7348,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,Z7510,(R u65 Z21 65)⟩,⟨(R u16 Z784 16),Z4495,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1494 93),Z5514,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6430,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,Z7729,(R u65 Z232 65)⟩,⟨(R u84 Z1031 84),Z4928,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6625,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1182,Z5068,Z1182,Z1182⟩,⟨Z1945,Z5976,Z1945,Z1945⟩,⟨(R Z2785 u126 126),Z6862,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z563,Z4163,Z563,Z563⟩,⟨Z1370,(R Z5243 u56 56),Z1370,Z1370⟩,⟨Z2161,Z6160,Z2161,Z2161⟩,⟨(R Z2997 u126 126),Z7113,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7552,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4539 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6464,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z292,Z3613,Z7807,Z292⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u97 97),Z5720,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),Z6704,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5111 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1969,Z6016,Z1969,Z1969⟩,⟨Z2822,Z6907,Z2822,Z2822⟩⟩,⟨⟨Z579,Z4215,Z579,Z579⟩,⟨Z1410,Z5293,Z1410,Z1410⟩,⟨(R Z2215 u35 35),Z6212,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u124 Z3033 124),Z7187,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7631,(R u1 Z89 1)⟩,⟨Z927,(R Z4607 u56 56),Z927,Z927⟩,⟨(R u29 Z1568 29),Z5591,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,Z6502,Z2475,Z2475⟩⟩,⟨⟨Z343,Z3691,Z343,Z343⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨(R u44 Z1835 44),Z5773,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6748,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,⟨(R u93 Z1287 93),Z5148,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6060,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2877,Z6984,Z2877,Z2877⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4330,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1445,Z5438,Z1445,Z1445⟩,⟨(R u44 Z2257 44),Z6272,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3100 124),Z7285,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7662,Z141⟩,⟨Z988,Z4707,Z988,Z988⟩,⟨(R u16 Z1625 16),(R Z5639 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3738,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1144,(R Z5025 u56 56),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5856,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),Z6817,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,⟨Z1329,Z5208,Z1329,Z1329⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,⟨(R u113 Z2927 113),Z7054,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z722,Z4422,Z722,Z722⟩,⟨(R u29 Z1470 29),(R Z5469 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u61 61),Z7383,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3308 124),Z7521,(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4515,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1498 93),Z5522,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6440,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3574,Z7745,(R u8 Z251 8)⟩,⟨(R u84 Z1035 84),(R Z4933 u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,⟨Z2805,Z6876,Z2805,Z2805⟩⟩,⟨⟨Z567,(R Z4174 u56 56),Z567,Z567⟩,⟨Z1380,(R Z5254 u56 56),Z1380,Z1380⟩,⟨Z2179,Z6172,Z2179,Z2179⟩,⟨Z3017,Z7127,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z7559,(R u65 Z62 65)⟩,⟨Z883,Z4555,Z883,Z883⟩,⟨(R u93 Z1532 93),Z5550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6476,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3620,Z7833,(R Z296 u72 72)⟩,⟨(R u93 Z1088 93),(R Z4975 u56 56),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1799 99),Z5733,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2590 49),Z6709,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,⟨(R u84 Z1232 84),(R Z5123 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1973,Z6026,Z1973,Z1973⟩,⟨(R u103 Z2829 103),Z6931,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4231,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1414,(R Z5303 u56 56),Z1414,Z1414⟩,⟨(R u99 Z2232 99),Z6220,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3051,Z7228,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,Z7638,(R u1 Z100 1)⟩,⟨Z954,Z4655,Z954,Z954⟩,⟨(R u93 Z1582 93),Z5601,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6514,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3710,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1124,Z5005,Z1124,Z1124⟩,⟨(R Z1841 u35 35),(R Z5785 u56 56),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,⟨Z1304,Z5156,Z1304,Z1304⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨Z2882,Z6997,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4350,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1449 124),Z5447,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6288,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7312,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z176,Z3505,Z7676,Z176⟩,⟨(R u84 Z1019 84),Z4906,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1647,Z5653,Z1647,Z1647⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3765,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1148,Z5041,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5930,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2754 62),Z6828,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,⟨Z1348,(R Z5218 u56 56),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6122,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z7083,Z2942,Z2942⟩⟩,⟨⟨Z767,Z4431,Z767,Z767⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,Z7489,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 Z3267 62),Z7501,(R u1 Z6 1)⟩,⟨Z776,(R Z4454 u56 56),Z776,Z776⟩,⟨(R u93 Z1487 93),Z5494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6402,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3533,Z7692,(R u84 Z187 84)⟩,⟨(R u84 Z1024 84),Z4915,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1656 u80 80),(R Z5659 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2523 49),Z6608,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3794,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1158,(R Z5053 u56 56),Z1158,Z1158⟩,⟨Z1930,Z5956,Z1930,Z1930⟩,⟨Z2772,Z6840,Z2772,Z2772⟩⟩,⟨⟨Z555,Z4138,Z555,Z555⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6138,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2965 62),Z7092,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z7530,Z35⟩,⟨(R u16 Z793 16),Z4529,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5528 u56 56),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2381 u126 126),Z6449,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z263 8),Z3585,Z7758,(R u8 Z263 8)⟩,⟨(R u84 Z1040 84),Z4959,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6672,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,⟨Z1199,(R Z5098 u56 56),Z1199,Z1199⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨Z2815,Z6890,Z2815,Z2815⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4198,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨(R Z2184 u108 108),Z6188,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3024 u60 60),Z7158,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,Z7576,(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R Z4575 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z5571,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6486,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3641,Z7846,(R u8 Z302 8)⟩,⟨Z1106,Z4985,Z1106,Z1106⟩,⟨Z1818,(R Z5743 u56 56),Z1818,Z1818⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6720,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z505,Z3882,Z505,Z505⟩,⟨Z1242,Z5138,Z1242,Z1242⟩,⟨(R u103 Z2006 103),Z6046,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2835,Z6970,Z2835,Z2835⟩⟩,⟨⟨Z599,Z4250,Z599,Z599⟩,⟨(R (R Z1437 u20 20) u60 60),Z5424,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z6240,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3085 124),Z7243,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3465,Z7646,(R u99 (R u65 Z118 65) 99)⟩,⟨Z962,Z4675,Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z5613 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6530,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3726,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1134,Z5012,Z1134,Z1134⟩,⟨(R u99 Z1851 99),(R Z5807 u56 56),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6778,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z533,Z4082,Z533,Z533⟩,⟨Z1315,Z5173,Z1315,Z1315⟩,⟨(R u103 Z2057 103),Z6088,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2889,Z7022,Z2889,Z2889⟩⟩,⟨⟨Z696,Z4374,Z696,Z696⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5457,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2308 45),Z6356,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7332,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3295 124),Z7507,(R u1 Z18 1)⟩,⟨(R u16 Z781 16),Z4474,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1491 93),(R Z5505 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6418,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,Z7711,(R u65 Z221 65)⟩,⟨(R u84 Z1028 84),Z4923,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6616,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1172,Z5064,Z1172,Z1172⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,⟨(R Z2782 u126 126),Z6857,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z560,Z4150,Z560,Z560⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨(R u44 Z2151 44),Z6152,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2986 124),Z7107,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7543,(R u1 Z39 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4534,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6456,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z283,Z3594,Z7803,Z283⟩,⟨(R u29 Z1051 29),Z4965,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1759 u97 97),Z5716,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2574,Z6692,Z2574,Z2574⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨(R u8 Z1204 8),Z5108,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u103 Z2819 103),Z6900,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4210,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1407,(R Z5273 u56 56),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z6202,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3030 124),Z7177,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3428,Z7611,(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z4602,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z5580,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6492,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z340,Z3675,Z340,Z340⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨(R u44 Z1832 44),(R Z5757 u56 56),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6736,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z509,Z3886,Z509,Z509⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2013 103),Z6054,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2874,Z6976,Z2874,Z2874⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4319,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1442,Z5432,Z1442,Z1442⟩,⟨(R u44 Z2251 44),Z6252,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3093 124),Z7271,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z7650,(R u65 Z128 65)⟩,⟨(R u84 Z970 84),(R Z4694 u56 56),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6540,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3733,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1140,Z5022,Z1140,Z1140⟩,⟨Z1863,Z5846,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z537,Z4095,Z537,Z537⟩,⟨Z1322,(R Z5183 u56 56),Z1322,Z1322⟩,⟨(R u103 Z2062 103),Z6100,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2893,Z7039,Z2893,Z2893⟩⟩,⟨⟨(R Z719 u80 80),Z4403,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1458 124),Z5463,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),Z6370,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7352,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,Z7511,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z785 8) 16),(R Z4498 u56 56),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,Z7731,(R u65 Z233 65)⟩,⟨(R u84 Z1032 84),Z4930,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1729,(R Z5676 u56 56),Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z6626,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,⟨Z1184,(R Z5069 u56 56),Z1184,Z1184⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨(R Z2786 u126 126),Z6869,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z564,Z4167,Z564,Z564⟩,⟨Z1374,Z5247,Z1374,Z1374⟩,⟨Z2170,Z6164,Z2170,Z2170⟩,⟨Z2999,Z7115,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7553,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4550,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5544,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6470,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z293,Z3614,Z7810,Z293⟩,⟨(R u93 Z1077 93),Z4969,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u97 97),(R Z5721 u56 56),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),Z6705,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3874,Z497,Z497⟩,⟨(R u84 Z1228 84),Z5116,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1970,Z6018,Z1970,Z1970⟩,⟨(R u103 Z2823 103),Z6909,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u44 Z580 44),Z4218,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1411,(R Z5294 u56 56),Z1411,Z1411⟩,⟨(R u99 Z2229 99),Z6214,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z3034 124),Z7203,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7633,(R u1 Z90 1)⟩,⟨Z934,Z4619,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5593,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2482 u108 108),Z6504,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u103 Z344 103),Z3694,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1119,(R Z4998 u56 56),Z1119,Z1119⟩,⟨(R u44 Z1836 44),Z5774,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6752,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,⟨(R u93 Z1292 93),Z5151,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6062,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2878,Z6991,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4334,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1446 124),(R Z5439 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2260 44),Z6276,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7291,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3500,Z7666,(R u8 Z159 8)⟩,⟨(R u84 Z1016 84),(R Z4718 u56 56),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u16 Z1626 16),(R Z5643 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2510 113),Z6552,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3739,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1145,Z5036,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5859 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6821,Z2731,Z2731⟩⟩,⟨⟨Z543,(R Z4106 u56 56),Z543,Z543⟩,⟨Z1330,Z5211,Z1330,Z1330⟩,⟨Z2073,Z6116,Z2073,Z2073⟩,⟨(R u113 Z2928 113),Z7058,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨(R u29 Z1471 29),Z5472,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3235 u61 61),Z7387,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3309 124),Z7523,(R u65 Z28 65)⟩,⟨(R u16 Z789 16),Z4518,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1499 93),Z5523,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6444,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3575,Z7746,Z255⟩,⟨(R u84 Z1036 84),Z4936,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1737,(R Z5694 u56 56),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3843,Z472,Z472⟩,⟨Z1195,Z5092,Z1195,Z1195⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨(R (R Z2808 u39 39) u56 56),Z6877,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z568,(R Z4175 u56 56),Z568,Z568⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨Z3018,Z7132,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7567,(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z4563,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),Z5554,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6478,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3632,Z7834,(R Z297 u72 72)⟩,⟨Z1091,Z4979,Z1091,Z1091⟩,⟨(R u99 Z1800 99),(R Z5734 u56 56),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2602 113),Z6712,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3878,Z501,Z501⟩,⟨(R u84 Z1234 84),Z5127,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,Z6028,Z1974,Z1974⟩,⟨(R u103 Z2830 103),Z6947,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4234,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1416,Z5306,Z1416,Z1416⟩,⟨(R u99 Z2233 99),Z6224,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z3079 124),Z7230,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7640,(R u1 Z102 1)⟩,⟨(R Z957 u20 20),(R Z4658 u56 56),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5602,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6516,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z354 8),Z3715,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1127,Z5006,Z1127,Z1127⟩,⟨(R u99 Z1845 99),(R Z5798 u56 56),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6763,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,⟨Z1307,Z5158,Z1307,Z1307⟩,⟨(R u8 Z2043 8),Z6080,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2884,Z7000,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5449,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6290,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7318,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3506,Z7680,(R u84 Z177 84)⟩,⟨(R u84 Z1020 84),Z4910,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1650,Z5654,Z1650,Z1650⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3767,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1149,Z5042,Z1149,Z1149⟩,⟨(R u109 Z1917 109),Z5938,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),Z6829,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,⟨Z1349,Z5222,Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6124,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩,⟨⟨(R Z771 u80 80),Z4442,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5477 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35166 ok35166)
