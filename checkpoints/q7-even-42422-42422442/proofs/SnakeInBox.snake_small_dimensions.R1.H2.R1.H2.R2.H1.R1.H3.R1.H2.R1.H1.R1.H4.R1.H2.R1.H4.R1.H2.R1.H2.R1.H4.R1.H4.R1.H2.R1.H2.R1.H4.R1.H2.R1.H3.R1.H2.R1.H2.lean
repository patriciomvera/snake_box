import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s41857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 140753058881640) (lf 57349)) (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 1117002670025932872) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1067481769849749676) (lf 117661971955796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 3449251) (lf 9076734911060837531662) (lf 2885804043)) (node (lf 135801968418983) (lf 7822203192758487072784) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843413) (lf 7822338316140471222316) (lf 1843413) (lf 1843413)) (node (lf 69826975162423) (lf 698136016963354636) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9731956877) (lf 109962437656643) (lf 9076897076931306881104) (lf 9731956877)) (node (lf 8523341855) (lf 6641602572536254922782) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 9371954891426951331886) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445872513900345000124) (lf 138005084798996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517145063557) (lf 954862082686738484) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614661) (lf 8265105202209998159902) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 9371954895824997842998) (lf 7449927751) (lf 7449927751)) (node (lf 3277079) (lf 138002668585016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3539285) (lf 1130538762775740532) (lf 1138823)) (node (lf 1071961176664260750) (lf 16643981379) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008921229187940496) (lf 15033761888) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718383) (lf 9372062999808240975958) (lf 17114718383) (lf 17114718383))) (node (node (lf 5167751181) (lf 711647908310794256) (lf 140753058463766) (lf 5167751181)) (node (lf 499763) (lf 7379517363785671557136) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 9298167914032467279916) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 1130533258238197772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650327059) (lf 878300894926897196) (lf 30238650327059) (lf 30238650327059)) (node (lf 565315) (lf 7822203200455068467230) (lf 565315) (lf 565315)) (node (lf 827459) (lf 7822284277342989189172) (lf 827459) (lf 827459)) (node (lf 141304359002337) (lf 130852286480406) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 96218610196615) (lf 954870335600754742) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 810742502201393196) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 9298077853035035983936) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 1130517868833275972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 107756703383560) (lf 4630618117)) (node (lf 16308936883) (lf 7822131135164449013776) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 7895990184446622285868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528305913909) (lf 10402037768) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17043571204107) (lf 1008913528579162128) (lf 936856480001851448) (lf 17043571204107)) (node (lf 2056371) (lf 7896107262643771342864) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 7379517380278345973806) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583224) (lf 891797947900542990) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 156136825651220) (lf 1116987273641295907) (lf 156136825651220) (lf 156136825651220)) (node (lf 112713432342661) (lf 7084369466302363254814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 117659824472116) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1062939682415673380) (lf 3187075) (lf 3187075))) (node (node (lf 127554691580068) (lf 1008911876090232867) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871693) (lf 1008901985317683246) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 138551351017536) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309873) (lf 1044943975603830854) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 1108013059601661960) (lf 2617434119)) (node (lf 103366241173668) (lf 6641602564839673528336) (lf 103366241173668) (lf 103366241173668)) (node (lf 16577650899) (lf 7896026213243641315372) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461525) (lf 138002668584968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96217938911367) (lf 918841536971112478) (lf 1153035866970128452) (lf 96217938911367)) (node (lf 12953559221) (lf 9298275985030361579536) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 109962840309806) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 137999715434516) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 918829986596020270) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 9371810767442782191646) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 9150449851752004452406) (lf 15906709733) (lf 15906709733)) (node (lf 3260681) (lf 1130531060959739942) (lf 3260681) (lf 3260681))) (node (node (lf 3020201997) (lf 954875284275494988) (lf 3020201997) (lf 3020201997)) (node (lf 14027415751) (lf 963870387090407478) (lf 14027415751) (lf 14027415751)) (node (lf 68726792429645) (lf 8265096220299510841420) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506491) (lf 1130533262801600592) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 1099008061853302892) (lf 90119)) (node (lf 7449468967) (lf 14362894422) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 1008918477992099916) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 136353669906516) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3391869) (lf 936838887815544852) (lf 11476787339)) (node (lf 135252682399922) (lf 9297942718657935556624) (lf 135252682399922) (lf 135252682399922)) (node (lf 16711950537) (lf 9150503889449974857772) (lf 16711950537) (lf 16711950537)) (node (lf 113039213249465437307715638) (lf 738675560435449868) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 114358941237388) (lf 117660831776854) (lf 1153055660595642472) (lf 114358941237388)) (node (lf 17114341567) (lf 7527046288075924013086) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 9298276001523035996206) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 90170355646486) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 9371909846634584522782) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 9372062982216054931510) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 138004547862584) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3359067) (lf 639588113840177160) (lf 1204363)) (node (lf 3154485265) (lf 17046683683) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 16644374648) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 9298276029010826690656) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 774708755769425936) (lf 7674728330355460833316) (lf 112711552835723)) (node (lf 11585104751533025017898) (lf 9150404794865009737744) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 139649520484396) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 1107970729880502284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832447049751) (lf 918828887084204067) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 9150368773764572102686) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 9371810779537410097204) (lf 942147) (lf 942147)) (node (lf 141304358772929) (lf 17181925398) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127004935774343) (lf 12214255651) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388921925) (lf 954857690277511212) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621353597059760200) (lf 9298113881832055013440) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162407) (lf 1130533261996294212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 891820483057057800) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 9371657637358869921808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832804037) (lf 7084360466799689891884) (lf 14832804037) (lf 14832804037)) (node (lf 112434528969722038816768052) (lf 90170355646472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 25840603750407) (lf 1116999919636250640) (lf 140751447654456) (lf 25840603750407)) (node (lf 9224227824150015983770) (lf 112159850332176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 100067235512366) (lf 761941) (lf 761941)) (node (lf 16712130805) (lf 1130531059349127182) (lf 16712130805) (lf 16712130805))) (node (node (lf 34636696838159) (lf 1144008871808172067) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670172896167502018) (lf 100066161770526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9298167918430513791028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 1107975678689460260) (lf 3260675) (lf 3260675))) (node (node (lf 1400875) (lf 1135012667535654947) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 864790095776448564) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 9372081002112122585152) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 1071965573368102982) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 7674485122781442850828) (lf 13355835527)) (node (lf 1098981675319574692) (lf 7527046280379342618640) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 9297978762848117375020) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 129752774836232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6420178585566483398790) (lf 10603749406) (lf 1153055658179723332) (lf 6420178585566483398790)) (node (lf 16980091061) (lf 783718704742776862) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 9150503890549486485550) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347548) (lf 107762541953044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351843) (lf 1008901980485435427) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 109963377180726) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 1130534359494672422) (lf 3195149) (lf 3195149))) (node (node (lf 59926403915789) (lf 13690830915) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027382927) (lf 1135007172930797622) (lf 14027382927) (lf 14027382927)) (node (lf 13429788191944845590572) (lf 8265105227498765598796) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408193) (lf 1107999867945271376) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 1130538762238869612) (lf 286739)) (node (lf 61026049777679) (lf 1144031966183538774) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060496) (lf 1144026466813460556) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1648378493627318318) (lf 9372081013107238862932) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1140957195) (lf 3539325) (lf 936838887815544854) (lf 1140957195)) (node (lf 35737953558581) (lf 7379508356586416799760) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867253227720) (lf 116559775957036) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204444672231) (lf 137998104985612) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5570224147) (lf 136350717116483) (lf 1153056760375722092) (lf 5570224147)) (node (lf 12819226783) (lf 94568603549726) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 7379517383576880857140) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 107762541953046) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 9371954882630858309662) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 109964048269376) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 138005084799032) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 140747017928712) (lf 7158066364012550996100)) (node (lf 167130062766124) (lf 1144052856904466556) (lf 167130062766124) (lf 167130062766124)) (node (lf 8929188018558074372242) (lf 1144050656069271672) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 139654620758136) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 819734300642795536) (lf 8781587017975575740452) (lf 112711552835717)) (node (lf 1548443) (lf 7527136352371890192400) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 7527082325669036064814) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 85221680791566) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777044238822162438) (lf 954870334929666092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1613893) (lf 7084360459103108497438) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9150485879449511854132) (lf 1990885) (lf 1990885)) (node (lf 141303956119745) (lf 882795697320525860) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 127005875298439) (lf 1135014320695902262) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388872717) (lf 1135001675372658732) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 9150548936441364922432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 1130537660042870852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3260777) (lf 140750642249736) (lf 1105927)) (node (lf 64324987412501) (lf 900812294115098640) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 8264952087519248678956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 8254849032) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96216999387275) (lf 107213659291678) (lf 140753998102584) (lf 96216999387275)) (node (lf 532541) (lf 9298113855443775946768) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 7379562416274619760686) (lf 15101305037) (lf 15101305037)) (node (lf 141303956283625) (lf 1130534357884059662) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 999903581552459918) (lf 819750793317302307) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9372062981116543303732) (lf 7047258181) (lf 7047258181)) (node (lf 3416479) (lf 137999849816102) (lf 3416479) (lf 3416479))) (node (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1008905283852566580) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960523) (lf 9298113886230101524552) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 1107994370387132486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3162487) (lf 9076734909961325903884) (lf 1188959098322862084)) (node (lf 31339772698647) (lf 9150359758868735950864) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868629) (lf 8265006130714777223212) (lf 16711868629) (lf 16711868629)) (node (lf 2023543) (lf 134150821412872) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1144021518340046878) (lf 1153035867104346182) (lf 44531361898509)) (node (lf 4362592303) (lf 900812295054622750) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 9371900848231422787630) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 138002668584980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 112160789856286) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 9371864823832450269238) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 1130538757541249062) (lf 3244303) (lf 3244303))) (node (node (lf 130304812884133) (lf 1144026468625399884) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 1008911880922333248) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639725) (lf 9150593979034708475980) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 1062977065811017832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1130537662861443182) (lf 1138821)) (node (lf 131404458745999) (lf 15033983072) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 14362673238) (lf 14027432081) (lf 14027432081)) (node (lf 16040943791) (lf 9371954913417183887446) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020038157) (lf 3441023) (lf 140750642249750) (lf 3020038157)) (node (lf 1405158271937331252) (lf 9150395787665754980368) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778323) (lf 117659287601196) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 936833944040112140) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3556941829) (lf 783720897659125804) (lf 3556941829) (lf 3556941829)) (node (lf 1441187619047702584) (lf 6641611579735509680158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2105569) (lf 9297978767246163886132) (lf 2105569) (lf 2105569)) (node (lf 9445881521099733975230) (lf 114359611818006) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144907794593103878) (lf 864791188510081078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996939) (lf 9298275992726942973982) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 7896125303430559924288) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 17181925432) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 114354578178056) (lf 2483101701)) (node (lf 3691421747) (lf 6715326490739862650896) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 7084333445201925619756) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 85221546491912) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 918828891648401546) (lf 900827137522073616) (lf 9076861023945032040484) (lf 918828891648401546)) (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 9150395804158429397038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 85221681070094) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 98966650126366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9150503893848021368884) (lf 1990887) (lf 1990887)) (node (lf 1157564759124213952) (lf 936838890701586468) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322021408760414342) (lf 954868679756480547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 900815594260594734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 9150593972437638709312) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326251) (lf 140750642700356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 140750776483848) (lf 4764803079)) (node (lf 64324987297813) (lf 11275468816) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 9371756731943835041836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028053) (lf 108862053597192) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671497359) (lf 878300893987373086) (lf 1153030369411907652) (lf 10671497359)) (node (lf 8389107765) (lf 9298167898639304491024) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 8265006131814288850990) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284712) (lf 140747891392526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1581201) (lf 900815587817930787) (lf 1581201) (lf 1581201)) (node (lf 98531217821732469624815622) (lf 8265006123018195828766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7822284278442500816950) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 1130512369261789222) (lf 3383707) (lf 3383707))) (node (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1144013272673927220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 136352864600136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 140754334302278) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989885118226438) (lf 3309943) (lf 7674584203072756809742) (lf 1188989885118226438)) (node (lf 65424633159703) (lf 6715398548333900709904) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868617) (lf 9371810775139363586092) (lf 16711868617) (lf 16711868617)) (node (lf 66528440148023) (lf 138005219033096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1140957193) (lf 98967321337908) (lf 1153055658313941062) (lf 1140957193)) (node (lf 4228309023) (lf 11275583518) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 9371909855430677545006) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653501) (lf 138004547862548) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 116558836432926) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 117659958689846) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 138001863180344) (lf 3277077) (lf 3277077))) (node (node (lf 1062944631225090188) (lf 14227767363) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065159878) (lf 1144019869743693888) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130307497500845) (lf 139651667968076) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260741) (lf 1099005862830047336) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 140754334580840) (lf 90117)) (node (lf 3154468903) (lf 1144030866671910996) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770662473870) (lf 1135017068535447624) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135037413930401964) (lf 123159530176596) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5033287691) (lf 3187075) (lf 1153035863346249742) (lf 5033287691)) (node (lf 135802505322663) (lf 7895990169053459496976) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711852233) (lf 7896125292435443646508) (lf 16711852233) (lf 16711852233)) (node (lf 69826975031351) (lf 85221546557452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697059469) (lf 109964250382408) (lf 1153055658985029712) (lf 114908697059469)) (node (lf 12953575607) (lf 6715389548831227346974) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 136351119769646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513899808129212) (lf 135250333057044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229469349) (lf 963869282075697204) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 117658348077086) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 136351656640566) (lf 7449927719) (lf 7449927719)) (node (lf 3293463) (lf 127553751547960) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3359063) (lf 140754334679156) (lf 1204359)) (node (lf 1071961176664227982) (lf 16644595832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1117015864165466208) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 136354475212896) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 1108015258624950294) (lf 81000834017446539126980612)) (node (lf 1007677) (lf 7527091316375616405520) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 9371954890327439704108) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 1071941932861472780) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371475) (lf 819749693805658147) (lf 47830836371475) (lf 47830836371475)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 827427) (lf 7896071253637961613364) (lf 827427) (lf 827427)) (node (lf 141304359002305) (lf 138004682096662) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005338443943) (lf 963870381587324982) (lf 127005338443943) (lf 127005338443943)) (node (lf 1925323) (lf 819749701456150572) (lf 1925323) (lf 1925323)) (node (lf 66527500738633) (lf 9371864829330008408128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260709) (lf 1044942876092203076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 114354578456584) (lf 2483200005)) (node (lf 12282388627) (lf 86871082516496) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 95669054717996) (lf 14295916741) (lf 14295916741)) (node (lf 68727329300533) (lf 16844488712) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 17043571204103) (lf 9663963152) (lf 1044942872669356088) (lf 17043571204103)) (node (lf 1400987) (lf 8265042144118633463824) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 7527091332868290822190) (lf 794717) (lf 794717)) (node (lf 1693419988264484920) (lf 1130512367651176462) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 156136825651212) (lf 1116999921515298860) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111478853765) (lf 7527091324072197799966) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 9371909858729212428340) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1071946881670430756) (lf 3195139) (lf 3195139))) (node (node (lf 127554691580068) (lf 12885426211) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301381) (lf 11678318638) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 139650862661696) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195187) (lf 1130531063107223622) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 140753058463752) (lf 4764917767)) (node (lf 1098981675319574692) (lf 6715389541134645952528) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038151) (lf 8264961094718503436332) (lf 14967038151) (lf 14967038151)) (node (lf 139104664461493) (lf 127553751547912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480967) (lf 954870333990141982) (lf 9076843027138708570180) (lf 10671480967)) (node (lf 12953559213) (lf 9372062961325334003728) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 9298059828740921819182) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 91269867290644) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 918841538044854318) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 7822320294045380313118) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 9298023804341949300790) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 1062940781927301158) (lf 3293449) (lf 3293449))) (node (node (lf 7315234853) (lf 963882483530252364) (lf 7315234853) (lf 7315234853)) (node (lf 16040730827) (lf 1008906383364194358) (lf 16040730827) (lf 16040730827)) (node (lf 68726792429613) (lf 116561923440716) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522875) (lf 1071971070926241872) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3457353) (lf 1130537662727225452) (lf 155655)) (node (lf 7449600047) (lf 1117010363385823299) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395921) (lf 13691584588) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 138552693194836) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624270987) (lf 3416479) (lf 140751447654420) (lf 13624270987)) (node (lf 135252212596902) (lf 9371729694952907980816) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843401) (lf 9298077842039919706156) (lf 1843401) (lf 1843401)) (node (lf 140204444672243) (lf 747682759690207244) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675923) (lf 123158389915744) (lf 1153056760107286632) (lf 1543675923)) (node (lf 12819292335) (lf 7822194193255813709854) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 9372062977818008420398) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902529086) (lf 91269867290646) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692565637) (lf 12080021539) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 123155906297886) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 9372080996614564446262) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 130852286480440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3391835) (lf 936825693675814920) (lf 1335435)) (node (lf 4362461201) (lf 17047249022) (lf 4362461201) (lf 4362461201)) (node (lf 14295916691) (lf 16912810108) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 9372063005305799114848) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 878297594512916496) (lf 7674737337554715590692) (lf 95117487743109)) (node (lf 1564861) (lf 9297978747454954586128) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 9298276000423524368428) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 140747891376140) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10256632915856606773254) (lf 918828892922937388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7527172400960118521908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751841) (lf 747687708499165220) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 100617059360903) (lf 13087719478) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 1008900885806055468) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 9371900858127027437632) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 1071964473856475204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 936856480001851400) (lf 13221601413)) (node (lf 1482805) (lf 774711504548495376) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 7379508371979579588652) (lf 16443482325) (lf 16443482325)) (node (lf 112434676543674628493180980) (lf 91269867290632) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 81604190059559036492267526) (lf 1135014318145765392) (lf 140753058463800) (lf 81604190059559036492267526)) (node (lf 1548349) (lf 9371864802941729341456) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9150404811357684154414) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300009) (lf 1062934733740933134) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288063580368977934) (lf 1144008871808360492) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 7822338331541218279556) (lf 9150404802561591132190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 136351522422836) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 140748495478820) (lf 3293443) (lf 3293443))) (node (node (lf 3154485291) (lf 1144019866924613667) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 900818892795478068) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 112163608428616) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 1130534361642156102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 7674584201973245181964) (lf 13356032135)) (node (lf 134153036538020) (lf 7822194185559232315408) (lf 134153036538020) (lf 134153036538020)) (node (lf 1108007568553951430) (lf 9371765739143089799212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 138004547862536) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1187857) (lf 13087522846) (lf 8560226107782356140102) (lf 1187857)) (node (lf 16980091053) (lf 810740302507048990) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 9371864819434403758126) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 138001863180308) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368227) (lf 11677319203) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 7822338308443889827870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 9150485880549023481910) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 1098969578946330662) (lf 3244301) (lf 3244301))) (node (node (lf 95119232770189) (lf 13691805772) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845521) (lf 1144014372185554998) (lf 16040845521) (lf 16040845521)) (node (lf 13429720636300764741676) (lf 117661435084876) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3440961) (lf 1130538760359821392) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 140753327317100) (lf 548883)) (node (lf 96218744414351) (lf 15033172003) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791027728) (lf 14228455508) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13503584176538450182190) (lf 123159664394326) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3020005387) (lf 3359103) (lf 891803990382395414) (lf 3020005387)) (node (lf 66524279136309) (lf 7527082309176361648144) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 9150539918246993887276) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 882790748511567884) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 115460667555987) (lf 139651064332414) (lf 1153056760912593012) (lf 115460667555987)) (node (lf 17114325167) (lf 9150359766565317345310) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 8264961099116549947444) (lf 17248821469) (lf 17248821469)) (node (lf 141304358953199) (lf 138001863180310) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113556504708) (lf 1144013269854871604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 136350046027806) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 9150485886046581620800) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 135250333057080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3408225) (lf 91262015422472) (lf 1089541)) (node (lf 167128854790160) (lf 6346391609265000529936) (lf 167128854790160) (lf 167128854790160)) (node (lf 1744981) (lf 1144052855092527228) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 139654889193596) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 878301992559493136) (lf 9002947946860493013028) (lf 774698310208405636)) (node (lf 2056381) (lf 7822284257551779889168) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 7822230230848925761582) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 738675560569667598) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044239291965446) (lf 963864884028997667) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412161093) (lf 7379508364282998194206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9298059832039456702516) (lf 1876163) (lf 1876163)) (node (lf 1157564759124410592) (lf 891802896575283236) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 6715398561535624495238) (lf 1144014369366499382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 1144008874627416108) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 9298122889031309770816) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326247) (lf 1107993270875504708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 936857579513495560) (lf 1006706695)) (node (lf 31339638464533) (lf 918826692624613392) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 98967589650476) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 16844783624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 878296495940796446) (lf 7674737355146901635140) (lf 9731956875)) (node (lf 8389140541) (lf 9371900831738748370960) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 7527136368864564609070) (lf 16980386013) (lf 16980386013)) (node (lf 17249018101) (lf 1098963530759962638) (lf 17249018101) (lf 17249018101))) (node (node (lf 1302673) (lf 819750794189783086) (lf 1302673) (lf 1302673)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9372080995515052818484) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 882796796832153638) (lf 3449251) (lf 3449251))) (node (node (lf 15772000427) (lf 963880284506996808) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 12080971828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 9371900862525073948744) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 1130538759688732742) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3211639) (lf 1153035863212032012) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 9297933711458680799248) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761493) (lf 105564659515436) (lf 1761493) (lf 1761493)) (node (lf 69827109511283) (lf 134148673929224) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1140973577) (lf 94569275613228) (lf 9076843028238220197958) (lf 1140973577)) (node (lf 4362592287) (lf 918826693564137502) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 8265105211006091182126) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 127553751547924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773132750418740527108) (lf 1144009971319988270) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 9150503881753393463326) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 116560447045686) (lf 15369543845) (lf 15369543845)) (node (lf 3326223) (lf 140748629696550) (lf 3326223) (lf 3326223))) (node (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 12886278208) (lf 16040681615) (lf 16040681615)) (node (lf 130307900154029) (lf 9298167931624653324364) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178821) (lf 1130533264412213352) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1108016360619688046) (lf 1204357)) (node (lf 855780147877691534) (lf 1117015863829921888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027399313) (lf 1117010366607327318) (lf 14027399313) (lf 14027399313)) (node (lf 17114718439) (lf 136353804124246) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167521805) (lf 3506559) (lf 1044949469739221014) (lf 5167521805)) (node (lf 1405189058262908980) (lf 9297969740255699828752) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12765696389844770111562) (lf 9371909854331165917228) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 1044920335097200652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704425477) (lf 878297596391964716) (lf 5704425477) (lf 5704425477)) (node (lf 17248559295) (lf 6715398556030482104350) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 9371765743541136310324) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099197104318) (lf 127553751547926) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10847144912192639614982) (lf 900819985864613942) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328511995280900106) (lf 9372062969021915398174) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 8265060184905422045248) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 891820488761327684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 127550328324104) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 7084261372214724771856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 7379481350381815316524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415221) (lf 137998104625160) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 918828891447050372) (lf 918813493921341456) (lf 1153029267886997542) (lf 918828891447050372)) (node (lf 2056383) (lf 9371810759746200797200) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 9297969756748374245422) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 137998239203342) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4093812749) (lf 11544059948) (lf 4093812749) (lf 4093812749)) (node (lf 97926681115941660810297348) (lf 9150395795362336374814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 8265096207105371308084) (lf 1892547) (lf 1892547)) (node (lf 1157564758855778496) (lf 1130517866685792292) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 918829992770109486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835670185) (lf 9298167925027583557696) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178801) (lf 140754334285892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1044949469739221000) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 1116985076229275664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996332616565440534) (lf 7084369473998944649260) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028021) (lf 108859906113544) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745239183) (lf 878301993499017246) (lf 8560226106682844512324) (lf 11745239183)) (node (lf 499757) (lf 136349106503696) (lf 499757) (lf 499757)) (node (lf 1135030266232471756) (lf 105564793733166) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1024123) (lf 140754333843470) (lf 1024123) (lf 1024123))) (node (node (lf 1843345) (lf 900815593925050414) (lf 1843345) (lf 1843345)) (node (lf 12027736550504384708614) (lf 105563719991326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 7896071254737473241142) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 936839992360697894) (lf 3178761) (lf 3178761))) (node (node (lf 3020251149) (lf 1117002671837872200) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898132620) (lf 900819992307105846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 138551887888456) (lf 1941613) (lf 1941613)) (node (lf 3309881) (lf 1044949473161969744) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188989885118226436) (lf 3342711) (lf 936826793187803150) (lf 1188989885118226436)) (node (lf 93694038668630720082395158) (lf 7084333429808762830864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761481) (lf 7527172396562072010796) (lf 1761481) (lf 1761481)) (node (lf 69826975260759) (lf 17181138952) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361882121) (lf 105564391079971) (lf 9076843033735778336848) (lf 44531361882121)) (node (lf 8523341879) (lf 1116985077168799774) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 123156980039726) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 130852286480404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 9150539910550412492830) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 123157516910646) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 108862053597240) (lf 3326229) (lf 3326229))) (node (node (lf 1062952877763674252) (lf 14228676692) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 999913480043151502) (lf 918844286421270600) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127393965) (lf 9298276018015710412876) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 1130537662458789992) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 1071986464089030764) (lf 286725)) (node (lf 3154468879) (lf 1008923977362178134) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 954875282463555660) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 9150593983432754987092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 3219847) (lf 9076861011850404134926) (lf 9597722763)) (node (lf 104465887019174) (lf 95667175669776) (lf 104465887019174) (lf 104465887019174)) (node (lf 1745097) (lf 8265060173910305767468) (lf 1745097) (lf 1745097)) (node (lf 113039213253971786519593014) (lf 137998104690700) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14026940559) (lf 112163273637964) (lf 1153056758496673872) (lf 14026940559)) (node (lf 12953575599) (lf 7084324430306089467934) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 138550143057966) (lf 193520556818512) (lf 193520556818512)) (node (lf 9335178535360133824700) (lf 138005219033108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130181) (lf 963877534721294388) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147973) (lf 9150548917749667250206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 138550679928886) (lf 7986798663) (lf 7986798663)) (node (lf 3326231) (lf 138004279394360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3424599) (lf 140753998143606) (lf 1335431)) (node (lf 8781505959233624260750) (lf 16912449603) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 1135030262674980960) (lf 5704933395) (lf 5704933395)) (node (lf 1990771) (lf 138553498501216) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 92369916657680) (lf 7674593222366639472676) (lf 95117487743115)) (node (lf 516147) (lf 7822239221555506102288) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 136350985551916) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 1098963530625744908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327047) (lf 864785690750451747) (lf 30238650327047) (lf 30238650327047)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 843843) (lf 8265006135112823734324) (lf 843843) (lf 843843)) (node (lf 141304358969569) (lf 135250333057046) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100616656707719) (lf 963877534855512118) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663115) (lf 900814494748966956) (lf 1663115) (lf 1663115)) (node (lf 13282196222757368004680) (lf 8265096213702441074752) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309861) (lf 1130531062973005892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 127550328602632) (lf 4630683653)) (node (lf 16308953267) (lf 9150296708473952649232) (lf 16308953267) (lf 16308953267)) (node (lf 16443416787) (lf 9297942734051098345516) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 10402054152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603766799) (lf 9664225296) (lf 140750642249784) (lf 25840603766799)) (node (lf 2056363) (lf 109960827043856) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 7822239238048180518958) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 936833944174329870) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1279072875734794252) (lf 1135001672419213347) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 117111747289221) (lf 7822239229252087496734) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 123157382692916) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1098968479434702884) (lf 3219847) (lf 3219847))) (node (node (lf 15570641062) (lf 12885450816) (lf 15570641062) (lf 15570641062)) (node (lf 130306155323589) (lf 1135002774884286510) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129196200) (lf 9298276011418640646208) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277107) (lf 1062958374113345606) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3309935) (lf 1108015258624950280) (lf 4765048839)) (node (lf 134153036538034) (lf 7084324422609508073488) (lf 134153036538034) (lf 134153036538034)) (node (lf 16577716439) (lf 100067101294636) (lf 16577716439) (lf 16577716439)) (node (lf 139104664330421) (lf 127551604064264) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222791) (lf 963877533244899358) (lf 1153049061109858372) (lf 11745222791)) (node (lf 16980123837) (lf 9372080975723843518480) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 7822338317239982850094) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 10402332692) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 954870335063883822) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 109961766567966) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 9371810780636921724982) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1130533259983028262) (lf 3326217) (lf 3326217))) (node (node (lf 7315365933) (lf 1008918477656555596) (lf 7315365933) (lf 7315365933)) (node (lf 14966988999) (lf 12215189558) (lf 14966988999) (lf 14966988999)) (node (lf 68726792233005) (lf 9298113888429124780108) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 1098992668690514000) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 1108015261108060268) (lf 548871)) (node (lf 7449468943) (lf 1135024766928781398) (lf 7449468943) (lf 7449468943)) (node (lf 53331750363153) (lf 1117004869049188428) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291503) (lf 139652204838996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 1108015258624950292) (lf 7453250302387237781643)) (node (lf 135252682399910) (lf 6715425569931664982032) (lf 135252682399910) (lf 135252682399910)) (node (lf 2040033) (lf 9371864818334892130348) (lf 2040033) (lf 2040033)) (node (lf 136905775538391) (lf 1130494775330652172) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3422724115) (lf 1376419) (lf 9076870070726705397868) (lf 3422724115)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 9372080992216517935150) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902398014) (lf 137999849668630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113757855906) (lf 13087703092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 9150593953745941037086) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 7822320312737077985344) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 138004682096696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3440987) (lf 140746883694600) (lf 1597579)) (node (lf 4362444817) (lf 1135043458626453624) (lf 4362444817) (lf 4362444817)) (node (lf 16309215443) (lf 17047027838) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 9372081019704308629600) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787525) (lf 810727102260609040) (lf 8560226089090658467876) (lf 112709673787525)) (node (lf 1548467) (lf 9371765723749927010320) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 9372062976718496792620) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 140754333827084) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10256777031044682629126) (lf 918841537910636588) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1663171) (lf 9371729702649489375262) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7822320306140008218676) (lf 1892581) (lf 1892581)) (node (lf 141304224751809) (lf 90170355810340) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127005875364007) (lf 1116992771199623222) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 11544100908) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361843598311496) (lf 8265105220901695832128) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3227943) (lf 1130534361507938372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 1044942872669356040) (lf 13221798021)) (node (lf 31339638579221) (lf 783718703803252752) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443416773) (lf 7527082324569524437036) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028083) (lf 137999849668616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961376916589078724614) (lf 1143993478645571600) (lf 1108015258624950328) (lf 9961376916589078724614)) (node (lf 4362575925) (lf 116557896908816) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 9297978763947629002798) (lf 761933) (lf 761933)) (node (lf 17249018103) (lf 1130533258372415502) (lf 17249018103) (lf 17249018103))) (node (node (lf 1288081174635470870) (lf 1144021519279570988) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412634141899923931268) (lf 9297978755151535980574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 138550545711156) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 140754334023716) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 1144019866924638272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 918833291304992820) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742795) (lf 9298077857433082495048) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 1098987171132375110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 108862792384647) (lf 3277173) (lf 9076536751577721241612) (lf 108862792384647)) (node (lf 1499191) (lf 8264916043329066860560) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 7527136367765052981292) (lf 15101255893) (lf 15101255893)) (node (lf 9150688575524852891828) (lf 130852286480392) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9346855575561) (lf 1116999920575774750) (lf 9002947965552190685254) (lf 9346855575561)) (node (lf 1564735) (lf 819747501761806366) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 116559910174766) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675216444) (lf 108862053597204) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400995) (lf 11677491246) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8265060179407863906358) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 1130537658029604902) (lf 3162383) (lf 3162383))) (node (node (lf 130303739125925) (lf 1117004870861127756) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730767) (lf 900825489865244736) (lf 16040730767) (lf 16040730767)) (node (lf 13429788191944845393964) (lf 9371909871923351961676) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506497) (lf 140751448268880) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 140754334613612) (lf 77978150488493595035746308)) (node (lf 105015105872015) (lf 15033720928) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1135023665605214292) (lf 14027432137) (lf 14027432137)) (node (lf 17114718443) (lf 9150593984532266614870) (lf 17114718443) (lf 17114718443))) (node (node (lf 5167489035) (lf 3383707) (lf 936856480001851414) (lf 5167489035)) (node (lf 66524816023607) (lf 7822230214356251344912) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 9371900847131911159852) (lf 761939) (lf 761939)) (node (lf 140204444672183) (lf 891797947766325260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3556941843) (lf 783720896249823267) (lf 3556941843) (lf 3556941843)) (node (lf 17114325151) (lf 9297933719155262193694) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 100067638165556) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106334) (lf 108862053597206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 138549069316126) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 9298059838636526469184) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 138005219033144) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3440993) (lf 107756703105032) (lf 872488965)) (node (lf 167130062749712) (lf 6420178585559972954128) (lf 167130062749712) (lf 167130062749712)) (node (lf 64327135158293) (lf 6641611587432091074604) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 10402881544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918813498284261508) (lf 864770297587589136) (lf 9076734923155465437220) (lf 918813498284261508)) (node (lf 1564851) (lf 105562780467216) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8264952088618760306734) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 747682759824424974) (lf 2039929) (lf 2039929))) (node (node (lf 1302683) (lf 1008900880973791267) (lf 1302683) (lf 1302683)) (node (lf 97926681115943860034904130) (lf 7896017198347805163550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 9371846808334429126708) (lf 1876131) (lf 1876131)) (node (lf 1157564759124410560) (lf 1130512369127571492) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486322024707362447522) (lf 1144021519950659638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 810743601713020974) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 9371909865326282195008) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195179) (lf 1130538759554515012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1044943972181000200) (lf 1543577607)) (node (lf 64325255864357) (lf 954855489643642896) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 9150395803058917769260) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 107762541953032) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96216999387271) (lf 783713199668355102) (lf 8560181070686570725444) (lf 96216999387271)) (node (lf 4094074925) (lf 117657408552976) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 7822284274044454305838) (lf 14832804045) (lf 14832804045)) (node (lf 16712114409) (lf 1130537656418992142) (lf 16712114409) (lf 16712114409))) (node (node (lf 1581215) (lf 878301994572759086) (lf 1581215) (lf 1581215)) (node (lf 12027664485213765386246) (lf 7822284265248361283614) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 7379562420672666271798) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 1130511269750145062) (lf 3514795) (lf 3514795))) (node (node (lf 11745452171) (lf 13422362659) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 1116991674909655092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 117661166649416) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 140750777180230) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9076861010750892507148) (lf 9740205138888510980100)) (node (lf 65424767508503) (lf 9371720687753653223440) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711950551) (lf 9150449846254446313516) (lf 16711950551) (lf 16711950551)) (node (lf 69827109511255) (lf 138005084798984) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361898505) (lf 95668787241006) (lf 1153049061244076102) (lf 44531361898505)) (node (lf 8523358271) (lf 963862689837924382) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 117659421818926) (lf 2089183) (lf 2089183)) (node (lf 141304224719069) (lf 138004279394324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348923200854310916) (lf 1144021519413788718) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 9298077834343338311710) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 9298113876334496874550) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 140754334040102) (lf 3178773) (lf 3178773))) (node (node (lf 846771849111306380) (lf 963886881576763476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 1116998271979421760) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590605) (lf 136353133035596) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 1071984265065775208) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1130538762373087342) (lf 1335429)) (node (lf 1071961176664260774) (lf 1117015865977405536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 1135024765116842070) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 138552827412566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3020005381) (lf 3539327) (lf 1098992666072973334) (lf 3020005381)) (node (lf 1405189058732695606) (lf 9371756716550672252944) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827037) (lf 123156845821996) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1130531059214909452) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 810742494416699427) (lf 5704687637) (lf 5704687637)) (node (lf 17248559293) (lf 7084333437505344225310) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 7379562419573154644020) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 138004279394326) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 900827140072210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679563) (lf 9372080983420424912926) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 112163071557696) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 1130512371275055172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 936838887815544840) (lf 1409392645)) (node (lf 12282405043) (lf 7379409277394614468624) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 7527055302971760164908) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867093) (lf 85221680726024) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891648401540) (lf 954870333050617872) (lf 1153035864956862502) (lf 918828891648401540)) (node (lf 1466539) (lf 7527172381168909221904) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 9371756733043346669614) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 882790748645785614) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6241296397) (lf 11543273516) (lf 6241296397) (lf 6241296397)) (node (lf 97926681115943859833552900) (lf 9297969747952281223198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 116560312827956) (lf 1892515) (lf 1892515)) (node (lf 1157563659344150720) (lf 1044925283906158628) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 128104447402149) (lf 963875879145439267) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 954858789789138990) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 9371954901322555981888) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211569) (lf 936857584546742342) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 1107999865461932040) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1144006673993547792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 7527091331768779194412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 138001997414408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671480971) (lf 878307491057238046) (lf 9002947964452679057476) (lf 10671480971)) (node (lf 8389107757) (lf 138548129792016) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9298023799943902789678) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 16844505108) (lf 1040507) (lf 1040507))) (node (node (lf 1843393) (lf 900815587818102830) (lf 1843393) (lf 1843393)) (node (lf 14430052551) (lf 9150449838557864919070) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 8265006136212335362102) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 1130517866820010022) (lf 3211529) (lf 3211529))) (node (node (lf 7315234859) (lf 1135017070347386952) (lf 7315234859) (lf 7315234859)) (node (lf 8707854107422429315212) (lf 918834390816620598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 139651399532616) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 1130531063778312272) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1153029266276384782) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 7379481334988652527632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040023) (lf 7822320301741961707564) (lf 2040023) (lf 2040023)) (node (lf 69826975260727) (lf 17180876808) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5435957261) (lf 105564391104576) (lf 1153049061915164752) (lf 5435957261)) (node (lf 4228243487) (lf 1134999475678314526) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 9150593962542034059310) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131228) (lf 138004682096660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552453) (lf 900818886352986164) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 9298113863140357341214) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9150593966940080570422) (lf 7047274535) (lf 7047274535)) (node (lf 3162391) (lf 138001997414456) (lf 3162391) (lf 3162391))) (node (node (lf 8707709974640019669132) (lf 1117009263874179139) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 954873083440300104) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1135037413930598604) (lf 9372062994310682837068) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342661) (lf 1108013062084804712) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 1130534364192292972) (lf 548869)) (node (lf 3154436111) (lf 14362001443) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 963882481718313036) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413527748780) (lf 9298167936022699835476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624254603) (lf 3375485) (lf 9076870019049658892302) (lf 13624254603)) (node (lf 1107989974220161190) (lf 9150368766067990708240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040021) (lf 112161729380396) (lf 2040021) (lf 2040021)) (node (lf 113038991888536552793096246) (lf 85221546573836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14026940557) (lf 116561320149076) (lf 9076861061328427384936) (lf 14026940557)) (node (lf 12953575583) (lf 7379472335485979164702) (lf 12953575583) (lf 12953575583)) (node (lf 193520556802128) (lf 139649654702126) (lf 193520556802128) (lf 193520556802128)) (node (lf 2089087) (lf 17181925396) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1008905279020367907) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 9298122870339612098590) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 139650191573046) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 129752774836280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3539287) (lf 140754334695542) (lf 1597575)) (node (lf 4362461229) (lf 16913031292) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 1144037461929738336) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 139653010145376) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787531) (lf 774698303698001936) (lf 936838887815708708) (lf 112709673787531)) (node (lf 1007679) (lf 100065222246416) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 138550008840236) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 1130537656284774412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836371463) (lf 878307491996762156) (lf 47830836371463) (lf 47830836371463)) (node (lf 680003) (lf 95668115193886) (lf 680003) (lf 680003)) (node (lf 843811) (lf 105565196386356) (lf 843811) (lf 843811)) (node (lf 141304358969537) (lf 138005219033110) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005875314855) (lf 1008913531129298998) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 918828893258481708) (lf 1679437) (lf 1679437)) (node (lf 1621361843598311524) (lf 116561118134336) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326245) (lf 1062957274601717828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 130849266139144) (lf 4630814725)) (node (lf 16308920467) (lf 9297870661063897497616) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9371729710346070769708) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582389300) (lf 16844505096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 25840603750411) (lf 13087408144) (lf 1044949469739221048) (lf 25840603750411)) (node (lf 2056347) (lf 9371846788543219826704) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 7896026214343152943150) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1044920335231418382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 8264961087021922041886) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 9150593965840568942644) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1130537657895387172) (lf 3227907) (lf 3227907))) (node (node (lf 15570641060) (lf 13087801408) (lf 15570641060) (lf 15570641060)) (node (lf 114912724033677) (lf 1144009974139043886) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020815994978472) (lf 9372062987713613070400) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309875) (lf 1130533262130511942) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 140753863868424) (lf 11208351879)) (node (lf 134152566751396) (lf 7379472327789397770256) (lf 134152566751396) (lf 134152566751396)) (node (lf 16577650887) (lf 9150404810258172526636) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513108) (lf 138004279394312) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745353871) (lf 1008913529518686238) (lf 9076861041537218084932) (lf 11745353871)) (node (lf 12685058221) (lf 774711505488019486) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 112161863598126) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 16844783636) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 963877534318641198) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 9298059819944828796958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 7896107283534492270646) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 1071947981182058534) (lf 3178765) (lf 3178765))) (node (node (lf 7315234829) (lf 1008918479804039244) (lf 7315234829) (lf 7315234829)) (node (lf 16040730823) (lf 1116992774421282870) (lf 16040730823) (lf 16040730823)) (node (lf 13429788191944845590604) (lf 9371900864724097204300) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375425) (lf 1130537660848177232) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 1108015258960576620) (lf 155659)) (node (lf 61026049810447) (lf 1144031961552699459) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513254010118275088) (lf 1135019267558703180) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13503584176538450182190) (lf 9372062998708729348180) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 3506557) (lf 140753863868436) (lf 1155085)) (node (lf 1107989974220161190) (lf 7084360451406527102992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040009) (lf 8265096202707324796972) (lf 2040009) (lf 2040009)) (node (lf 136905775538359) (lf 85221546852364) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3422740499) (lf 1597608) (lf 9076897092324469669996) (lf 3422740499)) (node (lf 17114325175) (lf 8264916051025648255006) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 7084369478396991160372) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544365527102) (lf 16844783638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412490009117514285188) (lf 1116999922052169780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 9298167906335885885470) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 7896107289032050409536) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 134150821412920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3318163) (lf 936826793187459080) (lf 1597587)) (node (lf 1369129474180087824) (lf 1144050653250650179) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 14430134419) (lf 1135043456814514296) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 138555109113976) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552868493) (lf 878300893047848976) (lf 8707800041680603316260) (lf 112711552868493)) (node (lf 1548459) (lf 7379562399781945344016) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9372080991117006307372) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 85221680775182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777044239291965458) (lf 954857684640038947) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1728707) (lf 6715425577628246376478) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 109963242962996) (lf 1925349) (lf 1925349)) (node (lf 141304224555201) (lf 137999715598372) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338427527) (lf 1116999922186387510) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 1116987276863143980) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621361843598295112) (lf 117660629778496) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3260711) (lf 1098986071620747332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 107763146522757) (lf 3228009) (lf 1107993268392067080) (lf 107763146522757)) (node (lf 64325255864371) (lf 819747500822282256) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 7896017206044386557996) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320629) (lf 10402332680) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961448974183116652550) (lf 1144021517400522768) (lf 140753863868472) (lf 9961448974183116652550)) (node (lf 4362575917) (lf 9150539902853831098384) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 9371765740242601426990) (lf 1024093) (lf 1024093)) (node (lf 16712130793) (lf 1071941932995690510) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288081174635470862) (lf 878300895061114926) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670170696942895236) (lf 9371765731446508404766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 139650057355316) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 91269867438118) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 918844280247222307) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 954862088324022324) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 116561655005256) (lf 7315742763) (lf 7315742763)) (node (lf 3506485) (lf 1130537660177088582) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40133315338247) (lf 3309941) (lf 1062926485121597452) (lf 40133315338247)) (node (lf 31339772796951) (lf 94567664025616) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430150857) (lf 7822284272944942678060) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 138004682096648) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1140973581) (lf 1135014319085289502) (lf 9076734941847163109446) (lf 1140973581)) (node (lf 4362592311) (lf 864783498035593246) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 9298113871936450363438) (lf 1827031) (lf 1827031)) (node (lf 14020088513050138345532) (lf 114359611818004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 8265060166213724373022) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 112162400469046) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 1107976778201088038) (lf 3211535) (lf 3211535))) (node (node (lf 103915460010125) (lf 1135019269370642508) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681671) (lf 963875884648546368) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639757) (lf 123158993305676) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 140754334384208) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1099009161364930670) (lf 1106053)) (node (lf 131403384938639) (lf 15033172035) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 1008923975550238806) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 9298167937122211463254) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957189) (lf 3408255) (lf 1044942872669356054) (lf 1140957189)) (node (lf 66524816023605) (lf 98965710602256) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 8265105209906579554348) (lf 761931) (lf 761931)) (node (lf 136905775440055) (lf 1130512367516958732) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704425491) (lf 783720904101576748) (lf 5704425491) (lf 5704425491)) (node (lf 1581121) (lf 9371720695450234617886) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 9150404814656219037748) (lf 1843409) (lf 1843409)) (node (lf 9445881521099734106302) (lf 138001997414422) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10846928735012479320070) (lf 864791188308672547) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7181279307) (lf 139648580960286) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 7822338327135587500096) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 17180876856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 108856348950536) (lf 1409359877)) (node (lf 1466419) (lf 6641539514444890226704) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 6715398563727063498796) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 85221547401228) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 900799095143424016) (lf 1153035864822644772) (lf 7527046280383705464964)) (node (lf 1564843) (lf 9150449830861283524624) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 98967723868206) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 1130494775464869902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 8264952079822667284510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 112162266251316) (lf 1925351) (lf 1925351)) (node (lf 9482770506747171569856) (lf 936838892849070116) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8486285992611741450374) (lf 918839882200645667) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 864786797241565230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 123158187999296) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309867) (lf 140750642962500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 1107994367903711240) (lf 2617319431)) (node (lf 64325255864341) (lf 1008898685172187152) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 9297969755648862617644) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 138001863180296) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 878297595452440606) (lf 9076689904751377694788) (lf 9731956871)) (node (lf 499765) (lf 123154966773776) (lf 499765) (lf 499765)) (node (lf 16980353237) (lf 7896071250339426730030) (lf 16980353237) (lf 16980353237)) (node (lf 17249018089) (lf 1107970730014720014) (lf 17249018089) (lf 17249018089))) (node (node (lf 1843359) (lf 878307492130979886) (lf 1843359) (lf 1843359)) (node (lf 12027736542807803314182) (lf 7896071241543333707806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 7527136373262611120182) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 891803996086911014) (lf 3547567) (lf 3547567))) (node (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 1135006073419169844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 123158724870216) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 140750776918086) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188989884648439812) (lf 3277175) (lf 1153055654421626892) (lf 1188989884648439812)) (node (lf 65424633258007) (lf 6641611572038928285712) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843415) (lf 9298023798844391161900) (lf 1843415) (lf 1843415)) (node (lf 69827109511223) (lf 135250333057032) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5435957263) (lf 98967321215011) (lf 9076861042636729712710) (lf 5435957263)) (node (lf 4228309039) (lf 1008898686111711262) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 9150548926545760272430) (lf 1826975) (lf 1826975)) (node (lf 141304224653533) (lf 129752774836244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348927598900822020) (lf 819754092724666420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 9371864810638310735902) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8265105215404137693238) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 107762541953080) (lf 3195157) (lf 3195157))) (node (node (lf 1062952877763674276) (lf 1008922877850550356) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 1135012670488936512) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590573) (lf 138552156323916) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 1130534363923857512) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 140754334629998) (lf 1597573)) (node (lf 1071952929991475342) (lf 1144037463741677664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724066449) (lf 1144031964371599446) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911023) (lf 139652339056726) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167489029) (lf 107214463729699) (lf 140751447654422) (lf 5167489029)) (node (lf 516157) (lf 7084369458605781860368) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9150593961442522431532) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 1062934733606715404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 810742495423397932) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140750441922748) (lf 7379481342685233922078) (lf 140750441922748) (lf 140750441922748)) (node (lf 876645) (lf 7527136372163099492404) (lf 876645) (lf 876645)) (node (lf 141304359002361) (lf 129752774836246) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 100617059377319) (lf 954863182198366262) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 783720904437121068) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 9150503900445091135552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 936856485035114564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 891803990382395400) (lf 2483134469)) (node (lf 12148170899) (lf 7526983229984559317008) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 7822203208151649861676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867061) (lf 137998238859272) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 963877532305375248) (lf 9076861025044543668262) (lf 1171471)) (node (lf 1466523) (lf 7822320286348798918672) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7084369475098456277038) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264583272) (lf 1130511268139532302) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825323532) (lf 13087637548) (lf 156136825323532) (lf 156136825323532)) (node (lf 117111747322053) (lf 9371756724247253647390) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 8265105214304626065460) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1130531060825522212) (lf 3162371) (lf 3162371))) (node (node (lf 11342758052) (lf 963875879145463872) (lf 11342758052) (lf 11342758052)) (node (lf 130305886871749) (lf 963865989043896366) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425576) (lf 136352327729216) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 1130517868967493702) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 140751447654408) (lf 4764852231)) (node (lf 134702322573477) (lf 6420241635954756255760) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134471) (lf 7822239236948668891180) (lf 14430134471) (lf 14430134471)) (node (lf 136905641074869) (lf 114359611817992) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745222795) (lf 900827138461597726) (lf 9076734940747651481668) (lf 11745222795)) (node (lf 1024061) (lf 139647641436176) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 9371810776238875213870) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 90170355646484) (lf 2072827) (lf 2072827))) (node (node (lf 123158188507280) (lf 918829986595848227) (lf 123158188507280) (lf 123158188507280)) (node (lf 15503794375) (lf 9298023791147809767454) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 105565330604086) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 1044926383417786406) (lf 3227913) (lf 3227913))) (node (node (lf 59926403964941) (lf 1144024269602144328) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 954863187835650102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 9372081006510169096264) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391803) (lf 1062963871671484496) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 8560226076996030562318) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 7527055287578597376016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101239497) (lf 109962706092076) (lf 15101239497) (lf 15101239497)) (node (lf 69826975162455) (lf 17181925384) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5435957257) (lf 109962437656611) (lf 9076861048134287851600) (lf 5435957257)) (node (lf 8523341871) (lf 1144006674933071902) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 9298167915131978907694) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131196) (lf 134150821412884) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 918841538447507508) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532526851584983048) (lf 9371900839435329765406) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986864231) (lf 9298167919530025418806) (lf 7986864231) (lf 7986864231)) (node (lf 3211543) (lf 114359611818040) (lf 3211543) (lf 3211543))) (node (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065159822) (lf 13423149128) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135037413930598572) (lf 9372081008709192351820) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162439) (lf 1130538761970434152) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p41857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16403c92998eca1f94404921ea52f1b2c85b526ba4d61eca92cc2710d7a095c8f19258a52b005c013856f089a0d3a949d27b00ed4a46441928f8eb601da946c82f0f614a2e2c9871324664a2629f8622a50f16ac942c86d250747bc42552818412066293fc5ff24fb14fc333527b8eca1f94404886ca4f3095c08f52778e2642da93ac32306a949ce35586170a911f5684890b504ea114c81e80550faa00cc438c04b211241ac08581310f02218c3b080f900e11f562779091216a09d4229832b1e763cdc22f847d08e611dc1a5834f073a15bc2b284b9216642b426c86270d7215e4343887111061f5414e83170e7a42da938c6290ade1522933d26524ce04c2894c329225149be01d8076a4db09e492c526b8fca21542d35269807200d48355267a4ae2012932c58508ae0d62931d25100b24986429925f80ee0a36417876285170a2c15a828ca4bb158c36a85c2a3cb05848f2525982c6496292dc7ad0ee321d43b852598afa01840cd525790c61e02135c18104cf09ac1568266a2eb01ac8ba51838626460a92ac38f0aca16f2337c695238119ae1ce83fa8c0f19bc298866a8c07181c2978602a4a710041fc808b01d149462bd85aaa49f15cc0c9524d810a02ca925c6290cd1492618683110375491e1858284a48b151c01852438a5a14bc31152418fca21520f4c8830ffe21b20bac161007e07a40ba523f8c5248ca91ec08501d102de04280b68d6318a433646ad8d5a14e4358523b82d6166c0dd5239860a461a91bc89d0fc70aa43f887e2a46b09fc44c87d391021f4a919c5930e261aaa918c1f703fe074405a522f810a02d2916c139016948ae2148634a4532214435522782da074401852258e26188a902c86d240a01e2904c0592411488e139819aa44300942a4521f8b1221b619183568c970c8c032835882f315740bc864b0f46218c436521d847a0b2290dc2b1058607d290cc16b0b2e152290bc19b242b1fbc3ad4a95a42a2a6c31e8a94a42b18fc3208ad0a42701d43cfc79f242322143ae484f909e1efe43a87bea41f16a40cc920d8fde212a905c8830f7548261918357240f01d4902c7ff2407220c3ad520186fa0dc472e51ff839e086a8fecf9104a63c028fdc43b23f3223440fc881103d47de31080e907f547d62a486e30c5e12e28f9c3910b7922262c585be8dd3133c374875191121d4443fc8330a011ba626786e88d83223436087538ea621fa8f8c321067147be44187fea3db129425b83d6a3d705840ba46e98db61ba2375c6db05b21baa8f3c6e323cd47a6190855106ee0ce28f3c62b097147961298553008605da8f1c29b0f52220c3ea4089839e022407451e18cca1c028efc4f302a102f627c83150e3502e605c80190179477626a833f07ad476e37084f10d4a1c628ecc6610ca2152224bc2dd0bca1bba1ddc83910761fb21dcc3b9092e0eea8ebc3090e35475622e9169a2d21e5a381c4d90e05474e1d186e509ea185438d82b70bb11d1636f87010e0618a42b485488e8700543a28742a3a31b843458719094e18d28e7c5030e1e47364498830a3970c4c38e51c98aca0d228e3c567037a17028e2c5770b59470e2a98174a3830c3c38b51bf88ce0d9a223c447089e12e28dec4fb02bd46ee044821301d146e612282c8a36f13541ed51b586560e242c78366a36708f414351b1a2d61f5a38ec6e10e391f6643187d8a3570ca48d551af865205a40268030a35b109c25c51ab86a210541a751a98ad60f3c1a451a789aa12e28d2c8850eed468e441885e90df0b840af474d8e9a21ba768ced11d9e12e28d0d16b1099467e2b9804d0699467641787faa2d722143cf47a78c521aba3a7c74f0f4d023609c808c8f2745ac3c9519b8b2a167410e519989a20e7420b83d6a32f05f4018519187d246428c5d18b0f25465630482208eb31e4c3ac91939062140a8c8c3e70441463e37081bb0b2e166c38e518d82d606ea8c5c895106146260739187839e08828c2d16d0a05460e37084f50c421c6a8c0c16b0b3a06ea8bfc7f70ed721d43b547798ef2047a8bec8630ef1216e43a885aa2f718a433351798dbe1c0a8bbc8850fe945d62ce81b8a2e7003400085570bd60ce442d88750fed45c64188823912a208a8b7c789106545b68928832a2d7225444351698ea620928b3c7fb105e1e928b2c15516ed458e26c83dca2c30b8c8a2515f8f9a22043c547178dc21c5a8aec7f5110a21328adc2f505fe33428acc63f05b21bb28abc1cf043945562c685bca2a7073c2fc817f03ed171e29686aa8b8b171429685c6a2a307d41648171046e096a8a7c755111d453604785db2289452e4498886a293449489fc2d7227d451e0b6816f059145160e781faa2872b141168c7ea2831b7c17585fb0e0944ae36d912aa27f1b6c267863f0dd944f68968318a2771fa43c4c88b0f1144e60bd82e703e91f2e44587caa26f0cb419784b8a26b02c40c381fca26708f4898c1cf05ce0b22897c4cf028144b689287e8a257133c37651298ade0d3a41fc79d0fdf220c3d447578eae1fba3a0c741107e14aa893c181038544964458888a2471f9c890c8950f25447e44d879990761e62449c8951125447604781faa2370b9c0fb478f912622543f347558eaa1e3a88cc4c305a20502283c4e305e60532282c5070926141288bc5d9058612e288ac3a307f1) (ReplayFast.packedGroup 6 0x48540cb435583760d54856529f82c64a7a933c6290d513cde2b285631e6e42a290bc56100f51fe628e886c8ef303149044355a07a42ac8488355214e01449518391091e11ec24290a9259e4a8c853832300a21644844810b0ef242d422b827524cd1de684490a7257a485c3fc90b310c6095c21c8778a57b422490b90b30ab610e419d52178ac618a433686670d5e08f4174826086ab424481e90a721560d5495e90a700a24a8c90b92cfa14a4b1603b921525554af60289091258a42942c883232546497403990b30eba1d9444287e50fea202493290b50d9e170c2a5856521524af419d52c58b124a8290bc067242d0d56848903d214e014495180770ec620bc3d892ab214a019c83c80f306a94aae13892ae86ab01448488323207a4a8c03b87650fca202493290b50d9e1d8c41787b10eba22143bb90a72112042c955811f08660d5402884530922055c0ad8a3d02522a8495781a521494aae367858d04ae4aaa0ddc1bb20794afe0b59174a567496c067487990d6189c34388790f654ac634c828aa55742cc2b185bca54f0ca41a7529d90da4a66067877110054a5e3fa888500ca4aaa905d20b0f510a76441877c837742b414e90a703764a8c2c7832b07160d641b390b52122114c02a827500ee1d6c441877d2561084e194804b042506ee85581bb00b21474948d2a3252542de1ce83fe90d7058c43541bba16e1b5c0dd528d8b9617aa919c10b026106ee0dd8055212106ee951807703764acc855521781e641e2901c53b0a7a00c242fc32304f2499495787ffa51a201a0ddc1bb216a016430787ff11061d6c95187db80b201da307c58510d906ee0dd885e86af0cac2b0804b070a084e1e9834c83774a8c30790a701e641e4109805900ee05ac02c83230b1a1d943f288090fb606ec10b90b10b020d5a3edc763105e1f6c3ae88850fea0c8c13692bf254d11962b284648427084c42f51bf89de12e2835c2712121084e109860fa14a015c94c860e9e77487c94887fe9e6f10e485942138426217e8558359865616341c591be842705ac857858d00b2084c0db83590c1f4a8c03b435984021d943f2886701e641e410b90b10b960c762c08610842b1604436421381d603cc07c907920d64a8c857858d242e18c485b805902d63cec79b851906b206ec1008213042e085416490b1063a172c2c0873b0e0e183c03b920310bd485e85b805902d60d640dd929d0d5648cc10088070e0e42c441785cb0b022194307435980b209b40cf9091247a051c03b875b11061df41ac812a853b42b490b829ca4e716442df52178a46147494b90b524e64294853805704e6485a954c7a911061d6c03c52738b2249cc85792c5255242ac1958f3b1e6e0e2c36a8367216613bc22f84710ab642a48e491a9077e12e294bd29725894b3602c886ca5931a2c2a45273a58a155493952c58a964b2496252cb8c5a0b22141c4f50e390a06140828305914b262c7838b0b794b1e28e9208a58b42ac02c851d24094aa628e92a8a5830e142e048798fca21ea3fdc885108214aa344c5850646499422b88070d1220bc43c41b982d606e23a6c74d0ff54ad63ae8072a55b1b5c85b52ab9002487a952c05925490a7685692b5053949ce85986d1216d488e0b1805710d7161c911407b8ba6180203cc079000201ea232c3850b790ce6190803b06750a7614e90a5214e42ac2c480592542424214ed0ad053a42ac95186cf25550a7685390ad0b2205ac14e92ad215601641918561254601d43ae87650ec622143f2882f0fea21ac40487c1258209b40dd91f321520cec19c8433074e4aac100826d1e763cdc23290b324e64a7485b52c383b21802939c53f0c4a18042fe81d90dce08bc148864688cb18a493986af0cce0cbc19684650df612e2960d0ab00b24a8c03a8763105e1f6c3ae88850fea4ab419192a7255549ce31492bb0d5e1aac939846506261c6a953d2a30ac20a6c12592a72166095c84452a78c524a9a956d0ab214e016495180750eca1f9440492ad00b24a8c03a875d110a1fd495fc59125461ad4191856123e642a419d833908660e9c95f90b50d7242cc85b86f324fb49f42fe52bf8b224a8c19185610d6a47cc854833b086642dc95d90b3257b10e484452bb8c521bcc333429da15a4ad414e52b98f121e5295bc1d70591484690887f4a56b424402a807925671d6c441877d0b1e0cac1c5836708ce42d484892b304ea429a959c58f06560e2c1b3909100aa114c958c13106b3042c844429da15e42ac8568059254601d43b1882f0f620d6413692af214a164414e86b50eca1f9440483232122499485a92a90b0242c485b87132566067c2df853125614ace19186230a7e4ac61aa84530d514a9e3368433089a4a9a957c1630b12066a1acc29d0d6a016495180750eca1f9443388090646424493290b506b24ab690f90a4a4ef49dc858429da5460a74955d0b50b0a4822953c33b21510a7695390a500b24a8c03a8763105e1f6c3b287e510ce2024367835904da429c14e83172552160485890b70a321c4c39d52a9a54648221acc59102d60c8c0dd8201216e0d642c090b10e261ab4229835486b30c8c1ac84530d5a1c1c38990b10b96183a953c05925464a9694c8074a54700dc84452a182c609c490bd21700f14a7e1038198a53b0c8c357923308a642c42c08358a537)) (q (ReplayFast.packedGroup 6 0x1b6c378417382c205ca0bbc16102ed0cd61908334866f0c8419b433d86420cf20cec1630339065e0b181968333058c0cc470b8dba1c2a388c6dd0e211c3636e870c8e131b7438447f58db64562376c6db0dd90d6e191835a8ddf1b6c377470f8dba1c3a3f8c6c50fe91e6e3f8879a8f231fc43c847e5907620e23a4c7e50e911dce3f287728ecb1f943b247c5905e1f123a5c82f0e95201e41788068f0720bc3c1481390d2204a405c86910151f3644087cc8fbf222c3ef47c391161f0a24dc89509351f4644a87d08f6f218c3db481990c621da1cdc8750735204643a88188f7322143dc47b5910a1ed23b4c8850ed11f1e44187c68e7f220c39f452b909214aa407c8470a552036422852a8fc3210c295449b9052126a3efc82b09350e6e407839a8f8f20341cd47c590220e6a154c7e105511f0e3ef82a884771f1c11d47b98f8608ea3dbc7c5047507363db81cc8f6b1ed40e647498f72073200ac74900291d1e3a380148e7f1cfc00a474b8e96005293fc6f30ad249fa10ac05f04294a8e03292aea49305ac924524f82d2493a915c6e3245505d62ac8174a43f019490f51df826a477a381c6df0e05475e37091d6a3530ca48d451c9865247228e3c591238d46ee03391ba822704dc08946358dc618d238ac6e10e291c6637087188e371b8438d41b782d606da0dac16b0369064e0b48192832305a40c8418d82d206320c7c169031d06ce0b581b286970ca41a5435186520d422ecc6e50bb11c0636f87008dff1b7c37f46fd8dbe1bf21b3c32b06cd09260b7824888630cbc2184151826a0542382c6df0e0944ae16f912a869b0ca41a6434986520d22420c4f51081476e18791da817b1b8405e518180d646028cfc329233d450626c9140a5030f1c1a65259857a0adc14350a98a3e18420ffc73b0cb21ce20cdc57d02c642a40cd41f983f20abc0ff525189420ffa907c07d019d473e2e985fc842715ac1095133861644ca3d9c7e50f6545d61ce83da90ab164c42a50b582c6082490750b3a41a16a2858c4f1239542b62c985d30a9142ae35d886b215348342d550a7a50a16a2852c4af08d5424627b9089873a0fe283cc43b10662076445881c86770c8419d503d82c6066a79cc2e90591215638986a8905b03b403a47f58ad24aea3eac57b10d91df600180748edb00dc03b476381be00c221bc163250106ee21b847d086e42ac856903d2112123c01b90a70d6a0cac0dd909100aa1d8c1bd90a90eda0d9c2cc859d216a0a2c13a8be48ec70cac0dd80770eca1d8c3f2882f10aa1ec48e2877d216216541b3477d837601ac03490a525aa41e221bd03d037610dc1bd90a906d242ac853877d08ce1f523bed03d037610dc1bd90a906d242ac8569089214e0cac0dd90910eda0d9c2cc859d216a0a2c35d827517cd1db60dd806b252a429492c90b2886f40f485690ab2112429c0dd92ad212200dc0dd805500ee1d943f28855086e42d435d91cf180110de01b81bb00aa01dc3ad88830efa1db43b287e510aa1d7444287f502160d4c79c86710b32494495190a520f205ac8ba8bff00d606dc079826d07060804098812b2152139c19085510676033c21184370106209622c849b104a22044165251837615f43b287630fca20bc42a87b12546494296ac57d253d021e04384b8a55b11ec2338c010d7642d2951c069065606ec1b3838307ee42a485892918aa215dc2d45251a53e41e2855d251215549de2bd9284a4a340f402c81bb06ea15ec9485241a2ba49428e7c1bb070642a42a883690af216a2857c765248216a2856c1bb0b42071a835d2410ec9210631091ca8f5301c40f38763046620bc3e046138f52220c1fac75b00e10d561fa84b8869f03cc038400f801e033a0ddd0ad255a0d5485290a7207a015c1a790ad037601a496b85632166184c85a88592111184e8568561215e14c4853909106aa4294138907900ae0d3c2c784670d521c1c93b81630b0608442e5819b1082184a0ddc355214a429c81e90ad069e163c19581bb06d20d9c229906b239e42cc43c8359216921e602b85870d7221e28e7c34f03760da4856858f06aa158c0df85c28eef13848e74355a5aa40f4856834f00d6424402a90a706b242d413a858f03760da419583672546114c96b854b0aca158c2b090a9216642bc19086270d72004485883f720f203cc038875d110a1ddc1aa9088802315fc00852d7a15a0d3c0dd83690b1e16f242cc2570d724b42254c88510b110061ce84b8869f4b541a743fd87fa12a420052d5a55a42b2969c55b08721922968c27323c621aa967c0cf257b220c3b6486190ea218293cc1e70aae0ed49464f37a41608ca1a7c34f215521c630888418f661f94433478583ce0ed405143558ac642cc2b290a91e6e01141aa434f8f0a0d3c81e47dd89ea44da1a7d0a5214e01940dd8369215a0dbc0df90a90aca170c2c690b5069e42423c2d03d215a164495e81ba8ef722543ee82a88023172c343887310f622143f288410f0a14ac0088130869f09d422b858503760da4856836f254642a419485650ef621c41a747818f02218c3b0477b84ea113493c90b30ef6189c35c87e510f61a1a95ec36f215247ce2b291f2a4f310cc226908921660d560859278837706ec1aa806b00d241e481e8051214a429c8488271257911962c78464a57b058c079820700f2) (q (ReplayFast.packedGroup 6 0x1d743ad916b0fde05dc9c99395272e0f849c45397878611241a4856f211a0964887539387be441c886806b00d24e4a9cad06507be441c1ba90f706fa43fc1b4910d216a0fa49c9d0bf272242129c4c46308be12e29afd06501da4d7a28fc3df220e419428f836906fa0dd41bd90ff21ee439c02583c7271e467c1a5854b0ade42e4219910f00724234851825902164cce9998176a6830e9c8f8451fa71241949a0908500a601dc9a09085221a0f7c88385770eb60a348d188530a3e16a29a0c101268243dc88683df220e0fa487f857720ca03fc562938b26614e4610892d6a71f0e049b0538d8b524e2e429828d00f14e269c09064a68341949c09340a6fb15dc853534187be441c8328059221a15dc94943dfa0ca0f7c07f90ff01f241d422790e700764df41f490f7268244342c0805925254e1e0f4879c889f15941c7936087bf4df48869065202240341ef90f700b2113c9a0836f20ea439c01a908d27121d743ad916b0fde10dc85f8067270e42e40f0817304a643329c4d06520ea00d4038444fa21a0f7c87b844f265e42fa227c44f21ce44341ef90f70b0241949be9011201a019c9c390b9007248229c3c04d26754d86025885e889f44341ef90f70b0241941f8c03b24110f7e83283df00aa428a1efd10d26fa0fa487f80690b1e4194808900d211a00dc038875b0ebe1fbc14e87bf086e42fc1f8836907be0de422990e708be15948518355021604c4224826d254e4634025804d040241d485c81e104650fc68869065211a00dc038875b0fde10dc85f875f10221d748b5937d07d243fc0349011201a0fc4873936120ea113c85c80492675113e2af935321990fc63af88110eba45ac1f490ff00d240448068565070a42ac1f8840f074e47248cf935d237e42e4025844f20ea443c2ae9354a67706f499d435587e20d5221bc583086d4df6842937d21994e1603a9383881e20443af537da0ca4df49c0c03721194df69be907520ca03cc886805326f61d743ad916b0fde47bc9c090bf0b224e0c87b838b238e444485c937f26ea443a9c1d34104294e062c18844a6eb09549ba537f8ac61b442de537da0ca03cc886820d00a600d403e92cf26f701c48325379874e4dde2af91f0a6cb160c01a80ed26c94dd62ae8176a6e716049b8c36f10d94b862af92e0a6df16049b6c03501f648221cfc39f0bb14dae11e8288a36346c414d5333a666047a9a0d06526820dbc02590e6a6d31b4488853678aca439a9b2c21126c701d490a8198a6c3419407c83b1081d4d7e1f49084a59f4b3c3ad535d870a0d329adc59d036d4d06832836906e60dbc9a0535986e216a29abc76701454c1698290bea6ab00fc0f091eaa6a701141298176a6a30184138903ca69f15c40c8534d847a0c2c144534b8466213c2d6534985ce45129a3c567031d4d168b5884d0b5146fe21391bea6871ff43a78176a60f4c1c2d45341a1fe439c2b2885ea67f162c2de533d8abe47ac8b3833aa67716442b381b9036e0644899818ea67315cc0c85337856e07ea99ac573031d4cce8be87a2a41b15f4906533186d20e0c96890e687bf0da41be90ab220d0f661ec84a107bd4cbe2c480650412470a920c55124824aaa996d2eb073a12741fc518f842e463a96dd2db255504ae085812aa65719342a453299062140240bc3a70bf91fe602083b10ff1205628087df10651fe62078817102a45dc8f787f88a3f147c98e529980be0854106929890a308f413048198b3606da343c68710322142993c24524554c960eb8548a647492498d5321822600c298fc4ad096e0fea98ec20d0c214a1e2bd8551250d4c6e27b8150a6334aac1d885aea2ff155c03e804103ce028c8bf91f0a62f162c2b085bea62b0ebc8f445af8b5e103a989c6d124fd4c462b1858d0d8e16fa987c39d07a94c3618782c8a617134c37e520da41a4b52984c6290d8a2152983c84b260b47bc90f53038ba6210a980c54f0d7a16aa955c04125554bfe2ad833aa5fb457419a511791021eb428f9116a5f713dc1868150a5f31f6400a52f7807a1d1e3a380cea3c3081c8f052f59096169a959d2b3032d4a0e43692830b592b06550812915814bce2c686c724cd4bc6553812915a94bbe0b58597037200c41218112a5db14748f847478ee21d1a975c39d07ad16be40887f68b5b16bc28e85aca5d3204420752e780fa1d0a972c56b22e94b8e27c815087430e840464f359e663cd425c52e1876247c23fcc7f923e14b7e2b085c0a5bb1b5422852dba2ba4b42906d20d25a14b669688551008a21348bb833aa5ab017496a52d78afa0662968c5510b514aee2ca83668fff1ffc95152af8dae16f2956c1db049a1f0a955c3b123d14a0602f925aa387470c90f52718a9e1af42d752658b6e1b3c36a86350a91498e25384af07f5496e90f8589040e470a8f0c0cf24b606628e1c8090f6606628c7c597036d222e24e888aa2b345f400a511790c2184285ac59d06cd42ae2c78366912b031c3a1488b89420fea442c4c30a01220e1ba926282f305840bc48818afa42d243cc54d0b5121de2be90aa90eb015c968468980c61a22434c16b231d218e372911690bf0ca4940485980a64b52424c27310f1211e02b8858908b015c94f4843865249c241dc06510bd20e61919264905f0194955482b82c2470a24bc6db092d20a636f91e08de3) (ReplayFast.packedGroup 6 0x138c5b04307860e0c5439d5423873a0f72a10d0db20b60dbc875541f86f20ddc831541da1c241441be90e4a83706840df54198c42087aa0bc31304471a4c2788718843f088c15b821ea82b1a4c4205413833e0a2a6b5c6a5051134c66b58d31052a34426b5c297052235aaa08c19f281f496410e540d8b421afaa05d1252581502631f86411ba1501e2cd81b4a80b13043fa41b380ce06caa01d2bf07f9500618084e90e1d02361d2808ca7ff15b40c752898a724a2291bc6dd0cee08e491b870c8c5f18bc2185195817e46529fec6950e314fee15782ab055a067c10e8713050d1e36270878c892f132c24b53f9834200c29fbc72b27eb196c38053f38ad201ea9f8c3a501a602329f7c1ab248d4f0627293c0a7db0bd438653eb91224b029f4c2d90c8a1bb29f3c17b047e09829e3c4d305d613b4390830f22f21c6438d85f1278d4f6e05593daa7c7073c06d862127c54f960e793e3862608829f0c23d27bf05ec13053dd8b2216f29edc0a500614f662b081f6a7af05ec0df53d58ad64a9a9e9c67105154f4627490fea79f134c38053cd832a09f29e5c7d30f2d4f262cb81b4a78f164c3a253c591261c3a9e1c42b022520863c88820a78319d438653bf83ea15b40c853bd85be133c2ed86eea77705ec9dc86f303ed4ee60bd8262a76f0d8c2a453b58c6e09929d9c067006142fe29890be9a5b18f431f8d2ca76302bc0fd53af86021c3488f814ea75b023c2ed81faa757225c89287f4a7530af40fb53a7856e07da9c0c4c70c7a1bb2960c63d225549ee8a586eca3630c141104445888a12e2883c6830e1943fe17d878d8cee1c321dbc78d076d051608e81448f1b204c3c650f78fea314a866c1f503a617f285fc53f0bf9424e3388288a07f067c10d50378ace0632819d093206e01940319032a06f424c81f8061206d424e02a805700b2424a85cc55f26a942362b292c0a0cb4dd412a91b0a01f158c9cc434f80a60d3a1e8d3530f3e01e21ded0652702403c1de83d107ee43dc83283ed21fe0dcc93d93a6a01f0ef41e883f721ee41941f690ff06e649ec883908d0eba1d6c8b591ef243e21b485f851d037a42e48668039201e05da9d3c0ff00e94e9607f8078a74716240cc4f398cda199c11e8f38a7434d5407c9212a6d314740cc527b877a0f4493d9064a20f0f441de9065220e49ee02c9368a20f0f441de936920ca4e04832910706ea15ec93d807720c94c1601c80f924264e52846c3d1077a0fdc846510d8afa154c2d4508da21a419484690b900720ef41e89111217e015c947930521ed4e662c586d10b7d4dee2768718a60b4c14886c3d1077a41941fb90f706ea441c1de858b221942361e883bd20ca42341b483f721ee0dd4883858b0ace1702846c3bd07a242349b4c3f721ed4d8642985a8a11b41948468037077a0f4488890bf00ae3cea97fc43925fd4c161de83d122224c128c7c573071a4d82888c067231d443e1388298a1cf01f40cb90a3819642160908742a0eb1d6c3f78858912b1d9403c44c587ce0f6a1e8d08520ca014c1e890bf211a00dc86684c521fe03d403890a302571d6c14e87ef0eba058c9a88271021614940cb8895025540461298172898b423483283d1217e00dc8428053077a03cc038875b0fde4a7c2c49074888715cc22143e58aba0964038879f02ed0f461e89107210a0ef42cb84c521ce43341f290b90722471a1f2d00f07c913161e8910720ca42140798053098a443c866906500760ef49bd875d22d64dd485c8567238e06f42478888898b0f448839085077a165c86684c5037a42e41f283d1220e13140de90b9219a403e129908c898b0ef42b184c4904b06f40c8451f8daa16f21f2d065007203cc02980710eba45ac9ba910f0eb647bc0bb851d0abe439c1f2937f22210f968328053070a0da41f244c5a6d22222224c28d00e10f461de939921ee0f9c1de939921ee147c832908500a603cc1e890e7007601d4146885321fe16b42a8875d22ee47c41d483a7067613143af88110eb60a74808900d201e0fbc20984fb0dea209422481592712423485190cd1b5e042c14a8130904b2b141ae8ad48deb137c2118824889310cc84684db0872443c37a911087a30ef49cc90f700d6147c832908501e640448068383216a2b141f383ef271204241e88449273f012c1a5539d81e648221f8c0f307e14e6683283750af6421402980f324f64e629cdc6bd006e220a9ccc07920c9147e1de851f20c94e562a99354a6db15cc0268350a6cf15ec1ba80392663154c1f0510da0ca0da41b793670b8141d61f390f68a3f0df41f390fe87bf14fc297866c877b44341ef91070a3e41d41de933121724d7e2a98577268a4d52416c03500a620b2998d395051a214c1de851f20ea44341ef91070aee419496885a926be439c2a5854f21fe0134887936d089a43dc99892a6a72f015c21b5395877a147c83a9065272703e403c535f877a44341ef91070aee16a4968854b0a9e439c887838d089a110e02692a687cb21b487b43e1a15e01d21dec3df220e428c1de90b90aa60f821ded06506d20f7c883837d21fe0dd487b837b21ce40448068573233e01341de83c3254e110c1f284b887c3147c83a83df220e41941be90ff06ea43dc9af803500aa01c483283df220e0dec873837521ee0df487f83690a3e41d401a9011201a)))) (q (q (ReplayFast.packedGroup 6 0x18361f48fe28bdb3a4c74a837907d23a622f4c1e704661ef4254876924f2028c7cd83e911e5104601984b7095a1294259925b1d1203e411987bd0f821da41468071001201640518f3507660fa40dd423590e217a43068e4901f20ac416181fb03d251442e5925b096e129409c813510c61d743af84a90f7e2044a2a823504663acc17880e9020a0f6c0dd83b308222c242f684c11db3138ca16486381f200cc03880551e1117ae798836f1e6517a62ac860d03d221c4a2885cb24b604e409a81750f42216c3df85eb28aa0ecc2f48e5f10c638f22f4c60d03d221c4a2885cb24b615640ba87a110b617ac1d987bf28aa17a43d280f9046608d4104939701f2496c0f480331db251a6146807100aa3c6276cc2b1058607ec5378105062e1b9c25b84ad05720afc201841b083a42d48c08d6b0e723b629cbc139026a3ad47ad8863820a03a2306c2b1058607ec0f4887128a2496c25284ad096e12cc43180331d1238e42ac91eb0f3a1fbc30693971d1518362e58e890ab200cc8f587a110b617ac8b5884d0f4a0a343ce829d02c2007400f82b1057e51a474d8591231a3a3c3068e9311e60c84a3687410c4a15242b18ea504c60954629546d8b023a541f4891f869e3a02306ce8f1d12058400e801f05620afc2b28e8304c215241298625123e30d43a0857f0c1a3aa434e8c58a8d315dc2d4836906ea3a5485a91811d063a1c229826d00aa48caa2ac20d01de08caa28d25b1e863a8c01981750f421e943b5828d1cda03e49be8fe30766482a9bec4b7095a1294259834f00e23b4402c83e91f91482e051800900e121c60f482b1058607ec25b8137094a04e48d783dd10e23eac7518e6d1df60ed40f380f914d22e9c0c08c4d023a32040ac848718da322414b8f8a90e3129425b8139026e46bc1ee81e905620b0c0fd85cb241651447498e390aae21c474581b70b3a164474a8e9b06de01649be545183ce2eb2905c139026e46bc019818128a2079ca2a8e5501f251a47a982090b06015c119920b033151a609c8137235e06f47d1857728d221e4a35d06b272551a615c82bf06d20dd47cd9459a30242d4a2bc467051151560f383b50aae49e461e8c4d10ba08248ce91f1067a04747718e41037a0dec77954518b9604e409b91af00663a4c71c855710e23a2c0de8e9b06f615dca2888791d3221348bb931490e308242c1805710e206620f4c2b1058607ec09b82b9027207a4a2c816902e246bc29a803128aa51a40f394571d463a2c10e820912dd51a619584a5096e0f7416182b91d3e40147d38fc528d208747b182090142258aa34c581008206f47348ff101f20dbca33c05928c701d483592d0a8ab0ac416181fb28a9516615882c303f6496ca2ac1370272518a92dd25b28aa3a7a92dc1e103ce3d0248bc917041a081c7b34917896e12b425284b31d6a082476844c5827204d420c80e883d30ac416181fb096e04dc15c84a50272516426281e90436519c0b491af00620f7419589171d163a047498e9500ba496c1b78e38922f079ca358916a8cf0ae415882c303f651640f4821b098a12dc09b84a5027251a40f39467122e00c419483dd28d724ac1da8f53040e3af2a34ce8b1d023a2410381e3122d519e15882c303f613140f3893aa8c724fca344535826e04e4a3141e9898a0ac416181fb28b212dc25283ed07b60fdc1f681370272519c0f3892b11e60ecc19491af1eb63ef401881bb0b12019429a8175069a1e741b481e8a8cf0fb409b813928ce3a240f1892b11e60ca4a34c93b0061519e1f68137027205a48d7803111e627aaa32d21500e9518e0c781690a6600c2a30c2f3063124ae09b8139125624b401848f391e60ecc1d78e9291e73a641da8f9e898b0ac416181fb28b204dc09c8e9f1ec6518401881690a6a3d040f088f328c63e9c2628fc50b123a7c0b48f4103c200fc29a946512560d3404d8369241239a2a32ce9f02d23d040f084b7094a0f6c20c83ed115203bc76544c5896e1294a3284c5069951961c281c0a8c70ac416181fb1ec605a47a08e9f03c212dc252833121720f743ce892b0fde0ec47ef946307ce3f12a31c58900ca518aa30c2b1058607eca2c94611d3d518e94f83ed1d9551867b1832b1f8a16241948fa7008239a407c945b86de4822a2cc137027205ac0188329065614cca2c8e9f1f4e3f14020945b1e82063c0de8e691fe203e4a2fc37b28bb15ec904545b86523e9c2af804106563f14734836f28b55166a2c9456a68b4d14415545b80b24e82a2cc1e3127d515e299832b0652515c0f3893ea8af3a4c74a8e890aae063c0de8e391d3600ec1bd80590af649842d44917826e04e448d8917006151560f18e88a8a704e409b91af1d2615dc0b5945100620cac74a836d259a38e2a28c139026e46bc74980331c720dec2d48853051a513e03b834f00b23a041f48e949053135c1748828a89b02840a1544b833e0712a24c4c1227a1bba3f5c7d30fd5511e37285d78bae12e2a22c16d02d6086aa21c4e10dba130c3ef544183aa0882a1fc329065a0f52a1ec6530cc61522a1dc4e10f1a473428054398a7214b433654378986509a3c6c2fb0f1950d62619427286745bc28054318986509ca17d16f0a0550b60a7942ba3161402a14c89322420c04a00814f0c1202fc20150a589de4294201542785b602640a1542589c2) (q (ReplayFast.packedGroup 6 0x1fbc8f787d925fe4024479891f1f8a487c7b181bd0b2206340dc824b1f0e24a6136829b0d6a16fa48fc5670b1e1b541c583590b860ef40de8f6310d63e1a479c0551e3d217607c885c8f8342e43d2828d27260d3c1b783790f8116be74f8033009a496c7a08e691dee03e42d7885d9e3e1f1e02a80708f833b2c7e285cd87d23f7a2d7c75d22d640447c3451f85620afc640811d04c23132224c7a10ed6147c212c07d01de028a11ac4b7094a1092004c2b1058607ec0048e3903ce12dc2528235084b0f6c72f83b3190d08d600482b1058607ec0f482351c6a38e40f38033096e129409a840508920cc41908557076a0f744948b090a2e0fb46428e3d09c6130c27f807d01de20c405187670ed60f9c3fb8e59067a16bc39f8425093617343e3444983d208d40048e39006617a40b0817507ce396419185af07da38f403e84488b5f017c28fc3ed1c791126720879d0e7e042c72243e18ac6147a004c23500120f8474a81e9006604dc09c83e71d3203fc22491af1d2623cc2ab83790b5e47c2224c00907c23a5411a81e900663a242ac84490f4a0a341fb891e87c3002411a81e90066217474080f307c23a6c2c587c106de3a4c8f986d71d551f0601980f307c23a6c02c80750eba1d6c8bb916b0fde29a43e081bd1d16162494f4a699d12156422447c1806604dc09c91af1d263a0c2ab91f125fe23cc3e08ea490bb00cc11783e11d360fb474c837300b201d4904875d0a3a16248b58e8b222206f4224d25b23d63a22117c0ff07da3a62004c23503d200cc07c8009045e217422483e107da3b1a1f0c0590a9a0dd42bd83e08893016407c803314d242bc7d1804d1e7a05d422487a4a15f03e41b7878494d315341ba857b215e20b242ec03307ce3f0442e875d07da0d3c760485d8a9a12dc09b84ad094a12cc09c917722d605d479a91af1f360ed41bd91f0845f002411a81e9006608bc42e83b311e63f6c7de804d0376218e9ca87a5051a0fdc1a78ec490bb08bc25b84a507b6002407c81e7046a07a415882c303f629a4084885d03ce322c63d886307ee0e52645c37d07ee3f02431c04d07ee3ccc7e08411a72a1e941469392845f12dc25283db0012079c0f482b1058607ec643805901f20ecc4798fdb009a4d9c0dd400981f208d40f48033045e15649aa87a5051a10448b9855926aa1e9414687a10ed603e40f3803300e2002402980a30766218a208c22f046a07a41f384110ab24d543d2828d0b1603e40198c8b22e701640384c8b894a0ac4382855926aa1e948ce81e700660b0c0fd8fcd19163b9636b8fd4991712dc25291f307ba3e6c1da833d191218f464544118ab24d543d2828d0f421dac07c81e70066482c2ac8033076610447728369071e0e149d080591f793b961d3844d2391218e762885d87ee3ef2208c3b50ab2162c479841126fe3eda208c36907124e8402c8f9a845f08d42c580f903ce07a401982b1058607ec25b8137094a04e41178411037e46bc2b3818107ba218c42e83b511e63ddc7a9805700e21d6c3f7886b1f661b1c438c3930b7921762c582b1094a3134438917926fe0da47728ee31dd2015c42e4ee5823a12146404871989a21c408e8c81090a1b5499f4871989a0ae415f8ee50daa322433482930c520a1c62e4863894a12dc1ee82b109661c142288863189a322c6408645023a3bfa431c3b51eee3ebc774825718a521762ab91f110af484403a441183ce0ac416181fb175908be0f3823503d20ac416181fb096e04dc25282bf0272215c208822f235e159c81b83dd04ca2e9c9cc83b51f6d08be2c581b7040206e407c81e705620afc4318f4b0ebe403c42e87bf04c62ebc11782971741104611a858b01f2079c0f48033003a007c15f84b3037a45fc759841122e601f4438875d0ed2028c1da8f3124ca49528bfc0f910c61d7c1f683f7102206ec79983b306e6103a8b9c857046a162c07c81e703d200cc759841100fa21c43ae876901460ed4798925510ba18648c6487180660d3a42ec6b504da218c3b087d91dbe0a6c12b8f4b0da23d1242bc857037a3cb242bc23501f204dc09c91111e5a46bc8e383691d723ddc3c2c3b522fd104615882c303f612dc25283db021206ec1d98a68863b21748ce91f0846b08d410081e9006610443c2831d0bd2078c2ac91eb0f3a468c73682010b9618442c082c3057238e472c80fd2322397a18ec2c304021e1415c8e6d0b9638e407e92791cbe215c8c891a3063a39623c2ce6d0f0a38e23d4d16b0f791e160f382330f7a12a48b5927902ea17a672a804d1c91104616182b9046a088410081e9006617a492d84110ab247ac3ce87a123461efc11982c30572080407f80f91d323a8c8c885cb0c22160474a45e985860ae411a821d044208040f482b103f612dc09b84a5027246bc1ee85e901fe03e474c8ea30bda46442e58e950b020164308886d100e21922f4c139026e46bc10080330bd21e1443887a90bdb3a4c1b785ec90e304e409b91af00ea1d743ad875f22ee47bc3df823303ce3a4c741855725fe47c475288f328a63a6c0de85910f830e4c92e478584023a8c7d581e7076a2e9c0c0819f037a313462e8f8b1fea0a4c1bd934a8bd304e409b91af001217a403c875d0ed21f0475187851f551f0602a85cb1d0e3c440f383b522e517a602c80090bda17a47d58fc906f2) (ReplayFast.packedGroup 6 0x3a6493481bb272a51a43d243a980be0da400482c305620ea40fa841306f60dd43d48e891d263a5401c856b078a0d241f48e83089a24ec7408ea500a60f923d4c03501f2227c3d48f43272a1e94146937c922b09645d047a987d2245479887a91d7924561f482b1057e15ac1e28349089a09a448a8edf1d5e1ea60f093950f52515248ac2c305720fa411080f9006a24540f08eb300fa014c10680a1196208bc050811512be25843a14915806a297c8b593951d6601f4029820d122a246461a81150e85297e07c80350eba1ef43e394551d61227e07c8035096e12b425284b31e6a4e543d2828d0f8e3c52209c2b105860ea40fa805f06d2002415f8e391cda39240f093950f421efca2a8e3d07d239641b68e550ad60f141a48e41089a39c4134825918a50ea602f82c3026e0ae409c91af075238e47368e5506da39641f48e3d044203bc1068139026e05a4195803117862a140be8c430142106467344118142297a1d4c139026e46bc0b4837b06ea3a4c7cd832b00620fa477480f9006a3eac16182b904423af403e8053041a25b45e1896b030232dc08a8743045f1d74038405f80be0ea4209822f006a03e42088e3728ba227a71bc41100be0ea4209822f027204dc8d782c305720fa48c893930eb60a343f7829d10a60e1c76b8ecf00a621647b3859d216a114c71b4ed7a52233841068ebc9c6f3b3c77d8f2110b2042c7b3813104da4632480c05300aa3ac244fc139026e46bc7e48f9b28d64a42208c05f0752104c11780f9006a04e409b91af001215b40b485d30822513c190855107da0f9c760807d00a620b43ae875b22ee1fbc95e833b23e2216406783a71eae08043008597036e05f40bd80311dda045c08e889f0e85104602f83a9082608bc07c9472845f04e409b91af1d2610441178ea2882304e409b91af1d2600ec2a88577252210444258e9523de4b32117c03b07ce3a54117945c91ff15ac9cb422f845e24ea209c3a900be0024209803501f223fca3382b1058607d41f3838728b231fc05084191b9523fe2bd805926ce01d414688530b524b442a5854f1e623d141c683c50deb11341a444139d12154c01c84111d2a15ec02c90a688230f9c7518577273216a21d4c05f001251d42088e371d3251dca3c83531d12154c01c934b0eba1d7c14691771022214c2d485770af23a8c76b846725760e0c1fb8e930826103c084833b097a0ea437a8ad48823017c2088901096e129409c8137082246bc1eb80090ada05a402f9475065600c447f85d30c0205f4a2f8a5891ff017ca3a8411027204dc0b4832b006212dc25291af07ae002498c8fab28d615dc8e285a90d6a153c7d788ff17fe12149228fb691ff15b40c0817d0c0214fc29b866d090a11cc1b3441180be104402f947528e6519c15882c303ea16840dd92ab11fe3d0a955c1bb00be51d4a39946727261d748bb92ab1e620e0ca2f8ac4a8cf12dc25684a509663cd49828f0980aa3c52480c03528ea04dc09c91af120229a6a2e8f9a920300d44808fbd0af6519a480ca69255523fe2bb92db1e620e0c01a93931dbe3c240e3875b00aa042c48088ff174a024c39f5319a8d64a4498c8fe2a8f351dc1958137027205a42b691af00623a4c0198e8326961d74146917710a64bfc94892d11d4a3a8c2bc857d0ba63aa47458629243151de09b81391d2a51bc2bd8059235e3a4c01d9462a8eb03fc07c8e98a8e700d4a2e546f9d123a549b3c05926cd51661f4838705860ae415f8221127629f4a2c8916927703cc07c8e8080bf51bc02f8e6d0aee24ec72a8e3928e64b6c72f5473870e0fa473682c3057238f4110820d19c151c625b84ad07f151be49d8e5500be39b472c85772522212c8f7886d00c63912a36c07d01de4a6202fc0091cf624ec72a8e390b4212dc252805f1cbe0f5c1d880fd1b962b241ca945f87ee042202fc04107ce39642bd94531cee15ec2e9855107da4d7c71e86b700be39c443685690de620042fe91772681514e2e985930e260fb43118e3d040201f4077805f25394d7e1f6928700be38f249dce3900120b0c09b82b1027246bc0fa8e4903c24d7c73685d30ad60ca409b81390c0231fc49d83410061514673d86f30bfd513e1f38f9aa733214c146934aa72f0f1403d534ba89e4d2a76bcea91e924c149af805900a6406c7e883f71dad4d2e03c939301fe3a62967d2cf0b2e164c7b752cfa036166c7b3527f8ba6486292acfd11faa1fc47e6434d8ad60d32922c6f305860ac493f86072417061c0fa5203826e04e42a29244a2ff15ac1c6834d878a0d328b9c273133907a61f081e8a15f04dc09c9202990317243a04a698ffa1d949c948718ac221c248fc01d003e158415f84b311e7174c2de92650b8121761b992088f830e4415884a5078a49541f0860303d31b5c3804009801207a473445cd94ce026c63d45af817e4c7a0f4c00905620b0c0fd81e90b5e3e9c74f803301f21f047f8837b10ba517c7e283f7200a15dc96d85cc90bb002415882c303f607a42d78fa700663a7c3e08ff106f603e4765882d0eba1d6c14691770fde214c95592d51fbe3d8c948900510ba0f9c9048fc490bb15e42bd900d1f8a119c1c390b48f833e9c07c87c106de0de47e28fdf07ce0fa48028ecb1e3e01f41068053259e1f1a3e0cfa70f823d042b38ef710ba1d743ad876122ee))) (q (ReplayFast.packedGroup 6 0x4e410e8e6d04122abc8d7838503ea39240f08c3a955f397c71c84b7094a0f5c72a83b119cd297e03d9475031a163c19584b7094a297c7458057155e1d7c1eb85ed00ea1d6c3f784371d463b4e1c58a6c9d5701d490a8436955f297c03d8e9906f21d7c7494a5f94be0cac0c6858f0ebe0da401a807b28ea12dc25283d714da2abc6598f5b06f23d4a659c0570c2610da557cfe306f23eaa536c0090ac20b0c09b82b10272174c30085c103ea05f40b4803094bf01eca3a818d0b1e00242b0832b096e0b0c09b82b1094a0afc25981390ebe0f5c52f85d30c0217f40fa8169006215240be931714c3193431a86cb0e01297e01a858f14be015c03a875d0eb645dc3f784371f563bec97f901707160f8252fcf5b1ea60ec49c180788f83459c970475f831a04dc09c91af0deb163c0df908c831b01ec02f82c3026e0ac409c8e9b1cc63f6c7af80f9031a3fd437a8fa3235e07d479e81c103c2517c52546f5831a3fd402b80f9006a0ec41bc80750eba1d6c8bb87ef23e214744228ed6831b015c07c8035026e04e410484370f5a1ec43df828d046601d40f083791e7a46bc7d1417987d23b1a03dc05f02f2398c0c6807b07d23a6c763807d1fea083402980f9006a033c3b8875f069d063602f81791cc63a6c03d8009026e04e47e0818d1fea3f042c08e6301f200d4a2d8fa2831b15ac8d783c5031a0e3437a418d9de63cf402c80f9006a0f947fc4179831a01ec25b84ad02f2163c2014179831a0b0c03d82b102f207d400485610f8232ca49dce8b1ece3d5ca368eb48f8305a409b813906560e24018817d0b811ba62b082b1094a17042e285370daa1b5c38085fc8bdb00d401d8e92831b04e415882c302f207d403d82b9026a04140748a5f043905e6004807b031a05e42f680f912763a4c75183e900763a5402c836f0b0221b44048765269517b603d8009031a05e43e084150ac2176c16182b91d56087411085910b7a3b4c08283e9238e164415882bf026a105c55785ed0bd60f840f481e104c629b45198a6514e6298427182d105e6512412a86e8955f450c5574ed385620ae436b831e9d5701ec00487c1082a15842628cb30b1e46d423e85bc996712dc256840292332a1455a88ff844e29ba45ccfcd202e085476947c1872600242b086010c0614dc85347418b024822363ceab0eba45ac85c8fb68b933a3c7bd8f771e5a01642af93a0831b15841e286010a6e1f020bcc07b1cda38e400482c3057205e4301818d1c9608742c184c51c7a01f4077853580ba47820c6c07b0012158471c81790c0617fc29b84150b8204e409b80090ac217fc2a18541006206f402741799caa39b42b082c3057205e40c6821d0ac2063472582091cf61bcc72781691caa12942598e710a6a17240c08e4108a210e412b8cb28b9304dc09c896f006114d615882bf04ca40da0c6c2b1057e16440de85bf206e196c13241799cda15847248535031a0e9c30085c90abe07840b086e700820c8415882bf21721e747278e7b0de61b1c73882630e8209542c081791cb20ccc1c48c4a8d8f1bcc73886271cee1b2c43845359c9215d42c8858f1c96396410480652172112641f8198831b157c9aa855f00821e948ce917323e101ee00485d3123223fc29a856100f617fc1d386c7031a22e471c8e491caa078485c803f089122e600485d30ac217fc2c588b922e70da4853c5bd03d30ac425281e89dcb00e401a8e88917300242b0807b082a00242e9856100f617fc363816b0b160ac425282bf096616f477287010d9618d42a483ed083224ec45c4ee58bfe19344ec8548831b162c0de818c8d8f162c15884ad057212944b084150b7a1c7c38086c70e3114d6004891911fe017c74d8e631f4600d407c85351e7a42e42af87a5051a22a49d0882d00b2429a454c36f1dc914d6731856d115214d402c8053214f3f0476bc3f71d8d14d62b6807b074e23fc7d180750eba45dc8f8851d07ce48247e0418d82d20ac415f8535031a38de00f943d04c92466004805f05860ac40fa856d1152246471b8ed71d353b961f38fc09daf04e409b91af1f460f9c7e0832101f200d402c80750eb64af48f7875d07da3b1c904927500fa0334293874302463c6a71bc00905620b0c0fa858b1c6e1b3c4384e378b1600242e984ad057238dc38c86d710e138de2c5896114bf0e4c8e3496185860ae431183ed0435246602f800905620b0c0fa856d11522464731495f9cee514c73d49198b1615b40b485d305720afc259887107261b3c2e091c71cee393c143926522e6392a454c139026e46bc1b483e70752398c2c588638b7a104e36b8e7a87530da41d4836f1f82162c77285bc87530da47d1858b0b7a1b5c7db405f80120b0c09b82b10272017c1d484130f4246bc0fa88fe8f430f9c3b5837b06ea513a3b5ce5906da3952209c0090752174c02f8369058604dc15882bf096604e43d483290ad646bc0fa84131c72392472f81e1007e4e541b880fd0f4239643b5859507ee4aec71e810908ce109445483a70a920d2430286510c69104e09c813700be1ea48d783a906fa0dd474c92690376218c7de43a980be04dc09c83a9082646bc3d4c7a906f60df47cf47a99cbe0ddc72a44138752017c2d084131c7239b47248e5f03c24e541b880fd0f4239643df823304020824725859d038e06da209c37d28ea) (q (ReplayFast.packedGroup 6 0x5940b3896911aa04ec09e84e309fe05243bd883098f70d4c05f806d00bd2af62e982b9057e158498b92190d1e0a22417c1e127fe39223d7c7af01de03cc71c47af81d6017c55e8e391d0251d403480671d2a3a2c7438e8f105e1ebc3d887d9051a3a3c02881350a2e057c18b8e83221e00dc12b80771d4a0da41b792951d252af607c8e3d01f2017c0338e4b02c601a472c83231c8a01447208e4f021600f441787ab01221d0a557c3ed1cd91e0e3c187b12079299e19583f894a73a6c0f08f3c831b063474949cf8d320a22495c4b7095a12942598e9503c23cd23e0cec7040e3d7a291cf2b040e3aca1d4c71f0e010a3e55e80a114cd06360f08f3080f70b0c15c8139026a03a41fb821c80e70d4ca38405f80f601cc72f818d1f7a016449594751d32017c4e784b7095a0fe41fd83a9254a3d6c3e0828f03750ea603d818d00e63ef472f805f139e00241618137056204e41b4836f06823e7c8d781f480e7002402f807b031a273c2b084b7058604dc15884ad027201cc1d3852328ea24ac1fc83fb242e07d48d783a90f82294c1d88f9b14c34a947a94a539d2a4a94745492b826e04e477291af0bd9148e03983a700be01ec0c689cf001212dc1618137056212b409c8e39076239548d781f5155d01ce004805f00f606344e78561096e04dc25684a5027201cc71c8e590a4639248d783d71caa01041b594710ba617f41fd8e7b0de639c42ad91f10fe647bc90f8e4b0f8306f48884523831a01ec25b84ad07f20ac4161817103ea002402f807b031a273c2b085d30b16485c2ff91ed14c20e4428fc1bf0b810d062b0851e80e7002402f807b031a273c2b082c3026e0ac409c807306d20dcc1bc8f9b235e07d41a08fc90a3f174c2c590a70bfd0d0625b84ad0c120fe2039c07b28ea06340398e9500b204dc09c83411d1246bc2f68e93068701d43ae9177258e47c21a0c05900724e12039c05f00f606344e78009096e0b0c15884a5006a148c0b887c103ea01cc1eb8f9b242e4dbc7d5407380f601cc29182b1058605c40fa9475031a0d044958c7b0686147c5298eec86830ca415882c302e207d403d94750012017c0c689cf0ac204dc09c8341006205ac2a185ff14a600d47ab8fd500ae1bcc9d0855d1f990d0615882c302e207d401a807b28ea06341a0834518fa294c776811d00f21e7c0b94a53806a0164147452380f6017c0c689cf001212dc16182b1095a1294259852303ea3cd402c803528ea15849b780751e861d6c2e9921723de3b5a291c073006a01eca3a800900be06344e784b7026e129409c91af07ae148c7cd8a53037a3d5c7bd805714db01d43ae875b22ee1fbc8f8833710d6156c219925494a704e409b8169174e2fec4828031030e3bb45e6811d090a3012291c07b006a51d402c920700b201ec09c8137235e00d4a3a805f031a273c03a875d22ee294c0de852294a712dc03d84a507ae06345298109096e12b490f886d0a3a0fe48f891111ea5148e90f886d25da3d4a039c0730eb647bc3ae81e103b200d403d800900be06344e7856114da148c9b78d2b1e86174c90b8ed78bfe47b4530921f1e552986194858b026e0ac425282bf096604e40b5921900620d0453085bc9a57076425b8137095a129409c91af07ae2abe90b83f88a4745dc0f0813702723ccc8d78f9b064247c42918eed012634aa536c18d14d901ce0c6807314db01647844073806a01eca3a8072939f12dc09b84a502723a6c7318fdb1f8200d4a3a8373064601645368aaf03c23cf48d783d7072a3e8c4e780931de64ad4695d1770e86045c19b4aaf9d36398c7ed8fc128ea29b402c8373006a12dc09b84a502722abc79e8169235e0f5c1ca8fa318f6274401881871de634ac08e807324220cda557c05906e600d41474a6d80b20dcc01a813702720ec47d191af1e7a0a3e96393a0831b01ec02f818d051e398c5368e9b027204dc8d78f3d03c20cac0b580311de651d40198f1b0f8e1d748b590111f0529b602f807b051e3f6c73194751d3604e409b832b031a05ac01880331f460de41d88a6d1e351f061bc87c121710a3e09c8137065606340b5803100f6002416182b1057e12cc2b0828f0ba6486455781bd03ea18042ff91ed0682119485a868d1da7193431a4aaf8ac20cac2e992190b3a12dc25282bf09664afc84693170d1e0f5c31a864d0bf929b602a9384851f0e2c0c691c7031a0a3c09c8137065605ac02780308bd313a49d7428f80f600240c682b1058604e409b91af03ea0a3ca3a8385216a114c195816b006200cc2f48e8306b23aa4743805502161f1c3ad829d026209d474745e9895a12dc1ff85e914bf46043afc2b9057e1bd61ac82888bd3036c1c28139026e46bc2b0859d14de07849578f4a851f04e409b832b02d600c48d783311c7217a40f08e4105620afc727826104a6314a0c6c07b058604dc15c8139031a297c71c8e5f1c9603f437a821d1cda08242c1828f235e392401f81e104661ef43dd916b234642a48f5428f9c96397c71c84b70572129415f83d71caa0ec41ac8e77051e391413c8cc28deb1bd41b4807b031a163c1958a6d0ebe47b237ac07b031a163c19584b7026e129409c8aaf0dea46bc1eb8ed28deb00240c68aaf0ba601ec2b084b705860ac425281f50dea0f5c3004aaf94be392c03d8e39031a0b0c09b82b10572) (ReplayFast.packedGroup 6 0x2e9c7e283e7200a15dc19583c71f4e154409b8139016631ec01883e903b23d8c0b48ecb1e820174108804708910f1e02583c724592e9e0db8ff101e23f7c5da83c71f4e0db40788fdf176a0f1c7d383a7036e3fc473485510af600ec5d391f0976b0b0c1588139016a02e402481f6974f01643f98aafa3de4dc20dbce6901e23f7c004844f1f4e04d401d8aaf036e3d8c02b8ba71f8a0dbc2c4921f15e2482440480eb0f66066410080c5247a3b2a5d3cf6301e23f7c161813705620ae415f813906560fa41f3858f1d964014112821111ea00c4024925d1e823bdc804826904b22ed20dbcaaf01e23f7c16182b90b2206dc8c88aaf01e23f7c004844f1f4e3f141b78bfe955f03c47ef8009089e3e9c01d8ef7155e3d042af8f8726a61e743d291ef051a0d3c76583e907da3f14802805926e52abe0788fdf089e3e9c01d8137027205a402481bd00623d8c19580571f8a0dbc79d4111a52e4dda078caaf1d9639a402980f502223d0401c8c7d00ea1d743ad8f8722d647bc9ba900901e23f14904821524ea16148028453201a4c2480940f182223d047348039155e3b2c07a805318fa01d43ad87ef01e23a7c1618ba700960ca415c8c7b1ec6086c0df92d5040e2ee41c28ff098fb2abc765805301ea04447a0803901e23a7c5d3804b06d20df47f88565254e3bdc22683e5201131ee09b813902d601ac0184ba782223d047d3855f174e03ac73483791dee0f447c34ba7880a04440788e9f05860ac4095c1f702552af62af8047242647aa224c44923d52abe08880f11d3e101416182b103ee0404095c4b7094a04e405c80b300960f52088c0f11d3e101425b8137094a04e40b4804902223d8c0958aaf235e00c47d383d5065648b47e280eb1cd200ec9524aaf9cd204447b18aaf1f8a04ac07f929a955f014409581111ec601a47348ecb1e3e03d45578fa70076081c03a875b0fde065c1388f86955f01a473480511d9603d478f812b02223d8c5578ff10afa4a847c34aaf9e3e3b2c7b182c305720afc1c2821b1f0e0a141038271198104ae0888f63155e014473483731f8a3c7c0348ecb1dee03d401b87c702563e1a557c0f11d3e01240b48137027246bc018832b1f4e0dac7e24111880a12dc256811100ce2aba088c0f11d3e01240b48405096e04dc256813900620cac1fd80f11d3e04e40248405094a12dc09b91af07aa03ee080922c81e3023c0788ecb157a39a407d80f11d961014047800900ae0654034811095cf12149b64abd9ec6019c02f40f19cd202fc20284b7011e12b4078805f155f01ac1fd40f1811e03c420284b7094a0f6c1b9837d06f23f147f88fa70aca4d7400b800881e301f407880531ec63c7c01a882d0eb6081c065c163257a1fbc0cc819701961494090873e9497081c53f495f89d2053a48ac373191523ce3d494631f3d23567f184371eb5228626782df0ddd20be09486831e491fe689183188f7f01ac9ad4785826a057a3b7c31702bd1a26a378e9a8c4b01e48358878846b0dcc9b741119ec63c7c7e28f871fbe16241b992a0807f017c01f8e3d00ce392c7228e4f04e238e40888e6903ce0ac416181fb057e0ae414287af14c6041471c8e6903ce08d2088c05f007e38f40338e4b1c8a0ae415f8e4f050a09c4088813d9c960b0c15c8e6d043a082466441118222017c0c98369072604f22d7c2091e6e10da0c9c561004a009c15f84b30b1623ca09ece5f0222017c01f8e3d1c8a019c72580691cb238e43d78051107639dc2c686cf23e61fe472a411180be00fc71e80691cb2019c72585891c8a38e43d780251cc604441048e6d027a397c1b8883b25b639dc72a85930326174c4218e710a9e4c1a0c9c05f007e38f409e8e5f00ce38e425b82c3056212940fd8e6907b6079c1d981c5174d04f602f803f1c7a019c72587af1c7204441048aae822338f403381c500ce392c02880691cb216240cc87ad0f7e04447348017105e08ca09dd159023d00fe01f8e5900be01ac7258e3900fa1ebc0288e4f040e391413892b28223079c119403f817e12dc256835307f6044463d813b041a39b41918e3900fa1ebc02f801705860ac415f803f037a393c731813d0ae645fc1c6929503f609940c9413d8af60d4c72a876b0f0a39a49af86bb12bd00fe02f8e451c7201447248e41007e07840b0810b0e7e1e748088e4e8223017c72283231c7201f471a87af00a20b0c15881350c4a07d4724816103c200fc09e84050a2e16bc5d58a4b15ce395427184c309fe42e4418879d08321cfc5d381110756126a312c353017e12dc25683fb18f604ec1068e6d04024f243b78e6304da165c02f8e4506a638e43d780270b5e39543b587851cd2174c2b6862324321c1c312869d0d1239da3b7c05f002e009c16182b1268e2af40fd45af9c72017c00b82c305620afc8bf838d252a07ec7348e411ce2079c99a8e4904d2245209dc05f0f5e38e463d8e45027606ac09e80510ede16ba417c1d9105d1dbe722832300fa014420d8419019e1dbc45088d50e86042c72048d5807e0104724919f1ca922861a9852702c24a74724919f238e1dc63b58e628b5f0c8c03e81351c82042c01e80cf0ede1dc43a188030a4e2284458812906b504f61a985ae82770d4c05f84b7095a0fec202805f1c8a0c8c71c807d1c6a1ebc02885171c82042c01e8747026a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a401c05f00a21ebc03a875b0fde4b5c104805f00a215f43d78f2125423e2a344c05f00a21ebc74d8f5f1fea00d475545eb80be005c44f85eb116e3f022f5c3750bd5033605183ed00be028c033818d0f5e1a240668fc11d363d7c01a92a4819b063405186890f5e4aa40c680a30d1220b400485d300be019c0288025004e1ebc15884a5122a15ec904886d0bda00d4401856b1d320334408859314a61d1440b840e922b0634051882d0012017c0338f571e2a49b47e8859314a63f52416c05f00ce03543d781c514b11a2648a8fdb06ea3ef2066ce9b1d0e3a2c75483751075028e0c6805f00a2009c3d780090d1215b44958fc11d823a5403e80350bd620b43ae875b0ed21fbc95e92d51eae3c5406680cf040208347e485d30b2e486405181a50ba6014425b84ad09664a241fd8b1f154217f42358419082a2b0258fc5d3004a009c15884a5160f2ba4529874495d312b415c82bf096618d43798718814700242b6805f004e174c90c8597004a005c3d782bf096606440c781b503b2028c94483a70d3a17f4a1e86348bd70df47de836906f617ac7cd492b80be01443d7892b0af60dd49024aaf8aa247c2495cf1b00123b1c74d805f002e22dca368ff50ba61ebc028803500ea1d6c95e91ef00fa1a242b6818d004a009c15884a5107201b47fe8597243224ac1008a530e8a2a862e984b7095a188c2fe83fb082a1a7434d841915820332529c5d3244924ae0048017116e014401a80750eb64af49074689831a017c02887af00123b9444f80750eba45ac3448fc1125620ac79946898d121ebc7728009031a227ca2e805f038206a43d780511dca00240c6889f00ea1d6c8f7875d22d6009479e8e9b1d8e3c6c85c93a128da20e47d1855d1fea3ff4526d3031ff1227e02f8017113e0dd445bc8b706e63f6a44fcfc1113e3a5245bc37506de45fc7d1474d9d6608547a14689831a4c7c90d87af14b21a245d680a10832302a2a1c6a508d506363d7805f00d601a42a181c1031a042452c418d80be01ac2a181c1057201a4161821b00a2005c00483e7070206347af8f2b1d161d347a9438187020d320c6c05f00a206347fa8f431d463eac3a6c37b26090636772921b00be01443d784370f620a3403a874d04222e7c0c6837b14a5150e02f806b038a150a42fcf5f1ece4a447a947c1870217aa3a6cec706f63af22f5c3c5233d150e02f806900d61ebc2a187c1122e17ac034836107ce042452845eb922e0df41f38f5b040e3b122a1c2b900be01a4161806b043601443d78135149a2ba4084841b08321074202919f17762f042f684cd09c613fc419878909c6133452680710eb6056495e8bb705a20bcc0a1942d012a033a293c41507f5113e16182b900ce08840da434f80920d3a007c00f02610fd63a692d287e33f041b78fa287cb17ac724434f8ada07cc0c740f1879a48b2065c137027215042a18030801303c47ef800901960e4c7f840cb9cd200240788fdf01960e1c7e240cb8af601640658fa7007600241b4928f00b2032c5578fa6819703c47ef80cb1d3e041c1e340cb81e23f7c0048e69006a0e047e28059071e3fc42bd8369252500260788fdf0012005c1a78fa707e2032c76580691f8a39a478f83751fe2113c2b292951d3e4a9c77b900907ca00d4219810b1e82157412c93328197032c78f43e5889e0b0c15882bf03f6099492740cb869e3e9c004801701e23f7c0658e69007200d47a08e9f0ae6217a065c34f1f4e03c47ef80cb01d60f1c3d740cb8a4e0f947b1834f1f4e0024028801701e23f7c73488b71d3e01f410380cb07e922de227885f0ae60702293ce69069e3e9c0788fdf0a4e03ac07683c71d3d149e05f83e51ec60d3c7d38009002e03c47ef82c305620ae410d8207149a041c0fd933524b62e7a1f2c3f1069e3e9c004805101e23f7c033806b1d963f1473483751fe2113c2b28591252a3a7c77b9009006a03b42e081bd07ca3d021f8c34f1f4e002400b80f11fbe0b0c15881351cd20fc4033806b1d963f1478f88b701d6041c0fd8e9f006a20b403e875d0eb647bc55081a10a4e2c7c583822702b22d42550cba5266a496a293c32300a22a843a1852724112a860919274916f00241f8806b1f8a0c8c78f80671d9639a41a78fa700a203c47ef8135078e3a7c01a80ed105a01f451e88b714a21d740d2874302422a821f8ce69069e3e9c00480f11fbe0fc4765810500d20f1c78f8e9f006a31f21f8cf1f017e3d8c734800900a203c47ef806d07e203ac0838e9f040e00d4416807d01961d6a1f8ce69069e3e9c004805101e23f7c1e38e9f26ca0f9c802434f80122e9c734803b00ce3b2c079806b1f8a0d3c028801705860ac409c80750eba45dc8b583f10a3a15ec8f88ff1074e471c7a081f723d602ec92d43f180122e9c0358fc500ce3b2c1a783f11cd12e9e1a780091cd200ec5d38f1f18fb3d8c7348fc500a24b147c34ba79ec639a401d834f001201440788fdf05860ae40348ecb04363c7c10380f300ea29f43ad8107019601f474f434f9cd20dbc01d8fc500123c7c013801718f63d8c0348ecb00a23e1c0dbc20704e20d3c90a8196801300240788fdf020e06dc7f880f11fbe0f1c7d38551174e3f141f3900518fa00cc734837b191647c41d38bb4991703c47ef83c71f4e45dc426929098fb06dc7f880f11fbe) (q (ReplayFast.packedGroup 6 0xe0403a8abd0eba07648bb934101750e0607580ff01e23f6a0c6c009026e04e4194856b00960f4c1a880bb245a07640f980eb1e7a00e40c68f5f02d631ec0188fc100a2019c03a8ec71e361d743ad916b23de47ac10a88390aba3fd47fe92cf1499063601c80eb00ae01d43ae916b23d615742268ff88007028c0048139000606341c08033007600e401b88b71dd202ec34489148703063400180a3078e0e04480832b06a631ec025944f1f3d0e060518003031a0f1c195838118f6012c0248f9f114a03cc306c3e91d790e060518003031a0f1c1c08009026e04e430691af0d1206ec7f18f5b0aa623ca306cf530d62015c75e80f30c1a01d2344c56b271d183648b885e8703002445b801700a201ac034922d0d1203ac1c080751ea641d475e43c7831a000c051800902720cc430683c7002e01440348689079a0f9c07880bb01d607640f98075157a148c42f46898d123d6a1e3c60d031a000c1e3890187ce3d6c02b83e707ee1a2676280f30d110f1e30685510662063400180a30d62245c1e3805310be03cc03a485f8eb60a343f7885325ae217a1e3ceb5078e23ce02b88808d6302fc03d83c701d6040c2bb8f5b00ae23ca306c18d0006028c3588b5101d60cac63d8049001203cc306884d10a645dc8b5828d173e01dc05c890103b20fa441581ba96a30fdc1f38ac181e63b1242cc0f31d5d1ac6001818d27161ac4777929107ce3bea358c003065631ec05180492716063400480790eba45dc8b58b9f25fe1ac42e983e703763f94415856925851ac61958c7b00920b0c15c86b10442071c3df46b1817e183694883c7896e12b425284b30c1a3b420c6c00301460f1c0c6804b0092216407f86b107ee22942a8938b25223d0c77d83d11f15229679885531f5615dc9c646b1809603fc024832b00121ac47988ee91d7a154c02980750eba0a348b5885302ee16a412c85790aee3ebc7d988a51f551ac607f8049003a1ac444fc8950ff91ac6560938b22d6154419d843300124b442d685790d6a227c76f8f0302ee092c3208eff0ad21ac244fc5ad0d6a4b442bc92910aa20cec195800925fe227c7a18f491e8a22962e986290ad2486244fd16b086615442ce832b00120ac4252817707a2092c7c58f8f1f26174c30387f10e89216607f807901460634024804b003a0f1c001828d10a6216444f828d10a61d748bb832b00123d4c42f8ee30ba6165497f92d11ed615e42b48f6f0c52152244fc28d10a6443242ccf311e5620062a8857d0b5106361e380030656028c0048137027231ec0c683a707a603fc40088a500ea1d743ad91770fde47a47988f5302d221640188069113d229609b813900a2015c01881691e55200605183c7031a03fc001832b18f605c40e088a500ea014c4008074914b00241e983a70eba0a348bb885323d244347a94801826e04e4028805700623ad408088a4831b000c1958c7b078e028c09c80bb245a0764075818d10561e94146807500ae014c0808eb4831b48b40758009027202ec0f981d9065631ec79580570afa16bc03a8f430eb60a343f7885310b24b440c643c78006028c004803b006e3ba41c18212831b0fdc44f400381460024001818d006600ec01c8037078e0f4c77443c7827202ec0f98ede831b002409c83c710022d4407580b501e202cc5cf81d903e61ff40c681ba96a320041e3945d16a12e7e1d38aaf116d2d4600481391f7a0f34078810301763b040ec81f300a63ccc03a879f105520061e380ff10021d7403a805100b229a60298b5102023b02400c0ff001212dc25684a5096604e48bb916b100229a48f483a7017607640f9882b28ba3cd2400c0ff001212dc25684a5096604e42b583d306a202ec22681d903e620ac79a8f4500b215ec2a7807520d64d621e3c0090ba6005c0258049173e0f1c1d380ad100245dc5578f9b116e3cc407f9366973f012400b84b7095a129425981d9015620048b5882b1e6a517407980ff1d660fb40dd480196a21d74400807501e603fc3ea8ec107da3ef25a8c139026a016402b80531eae3b0410b80e8878f012402580b901d60f1c560c75d00f10f1e004916b078e3ba4798855302ee180412c85691f5d0f1e8bb800928ba3bb497f8fcd0ad218020c6c74f1055000e051800301d6002407f818d00b215ec1e38fe3079a03c405c8033009207647a18a53a70e20aa1e3c57b00120f1c45b922d017200cc025804903b23cc42a99344878f15ec02c9285252106360048fc91f7a0f3407883c7017200cc0248f9b03b23ccc94891a11055000e051818d02d6000ca2e8fc90aee294c550d38b2521294e004813702723e6c194804b0062200c02893309257076405d491583e606ea45bc3cd07a63e7a001c16b001204dc09c8033000600ec01c8037116e200c94c889f00ce00c41948ee8900712dc25684a5096604e479a88031f3522de09c8fab10063d0a44fc1391d7a3acc401c3d30bd707cc05d418d831a15f405185eb1f92200c416c0332411200e2f58057001204e4a3883cd01e202ec08181f31d9e3d0c01c8689a0ea01d22f5c57d00ae082488b8436831b028c0048f5726ce3cac066c1c5069d028e004805f0f5e005c028818d0146019c06685eb0d123a2c7ab8f67006a4dbc03a8f5b051a214c8bf885e8d13017c0518067019a00240c685eb0d12200c40bc035006e) (ReplayFast.packedGroup 6 0x3a242cc0ff15810d0e02c81bb1e6203fc1a1483f80de06d4004883f06a612dc2568107071d20fe09c80b50bf602ca2e4c0272441151e2c585d30a8a151c90188450c060d3420d80f0836b0d4c03780090006158402f8027004a17240da85d30b1615242938067107e21144b0834c908b174c15884a515d21c4c3a2483f8012000c03783530b9206d429385610ba617f41f6839123d9149e02f80250ac2162c01385d30a9212dc16184ad0572149c10d862307f6105458f85fc8a4f017c01285610b16009c2e98549057e12cc2939317107e18d4327864d104a486c2ff483f804a15842c580270ba6152415884a50d161b2c1a687450e8310542fe458180fa428a293c4b7095a06f490d8527242d06d602c87af00ea1d843ec875b23de1fbc03780090006158416182b90e82088441f8591241214742c08ea327421d340de8825036a092c4948f8a8b93017c1a980030012180c039800900060d4c02f860300b21ebc03a875b0fde01bc0f48741107e164402c80750eb647bc8e3874d0eba45ac1a985c926ea0f8445c483f86a624ec48b93a28e831ebc02f8067254a48242c08f668c070094013856105860ae42e9858b0a9217042de83d10c460d341f681a104350f4625682b9057e12cc345871926fe18d21a6c4b7095a0d34311438f82020fea1a6c0e507f5041625b84ad0a2e1084083810500be064c20141e9871e0d320c6c1f3037d028e1d3892a80df005c02f8049009600cc001800900de028c0c681e90c060f4402c88450e8220fc03b882b0eb647bc3a6483f9f5620fc75e474180663bec42c8740908b3e2c75c883f8b024e72415c55d24be1e921e8cf9b1dda3ccc7608f7b0abe03cc1e846038012000c037818d002e017c25b84ad07f20f340818393105507a62c8801700be012c1b4868910e20f340f48603015620ae28b8420831b000c051859100de005c02f8009096e12b40c6821707f60e4c48f40a3905601bc00b805f0092012c019800900060b0c15c8f531e563d5c02c836f0146162c41f818d1eb6086c06d80ff00ea2af43ae81d922ee4de405c40a3802e017c0258f531eae0dbc0198f67014616049ce8eb4907f005c02f85d30b162584310818c9057015c0ca806f002e017c0198009000620ac374883f0b160634100884510be3f447de858701fe4d8a42fc58923852116004806f00060654415883f002e017c02486cf037e4c5a41fc1950066005c051883f1d824cbc767483f80ae03cc03a875b0fde47bc21b921f1f9120b62c5891e8dd3005c02f8049079a0e4c374482b802e017c024804b06d21a241e686e9837e1ba2344c68906de0de47de46899f360dcc7cf40a385860ae410e805f027204d4a38810301d101be00b805f0006002425b84ad0b1e01bc0ca80a30716247c1ff860d820201ea1c0c4370332161c80d418d803a007c2b082b1094a174c2a48623160e17f405885fe80df000c00b82c305720634037919114bd01be0c6806f0006005c02f8049011e0e04004455d8abe4d4a1c0c58f002e12dc15884ad05720afc1ac838b123e1c741ff82610ebe02fc8c080db070203fc77781bb1fd23c647bf83c784a609d46884381826a2b1c51e8a9109d20c0416b814f0f2a1e240a184c309922b0c2408abe831b01bc001801700be0124025803300123d4c7718f2b0abe028c7ad80ff00f21d748bb916b067604740bb40a38b1e005c02f804907120e02037c0030b1e005c02f804900120da4051806f031a0e060df92de831b000c00b83692156163c02f8049006600242b082c305720afc0c691910b7a273c8c0418d86f23bbc0dd855f1e323dfc3e3879f26a501be1bc836921560024075818d00de3bba0c6c58f019b15841e685bd08ea1082037c06f06f20da4855845303760d642af8fe91e32042c7bf935304ea1e7414e81308147005c02f804b014603fc079860d1f3d028e00b805f00963ba40018369006642ac22983591f663c4402a87c702161d6c14e813104ea3dda001c00905860ae4051800306d2084c066837506fa0dec3d488b71f36063400b803300921e847748f311f560fa411085531d7a014c079807119661d743ad8f5322d60a7485a918102ee114c136811502623c420c6c32b001204e463d80f101763d4c08181d903e615f475e8f31108a00e441f882a819b000c051800906d2084c7d183791fb603340bcc10701e103361bc8fdb06de3f0401d836905860ae400b817911523bcc7fa83e91d8e0884029807119661d6c7af829d216a4604229826d24663c6a001c2c3057204e409a80030d123d7c0c68fc1019a005c1c080eb01fe03cc7ed8ec707da087407443818b1220b2066c0030d123d7c02b80a300120f1c0668f3c831b000c3448f5f00ae028c0c68fa30076002409c855d002e01a41c083c71d8e01d479e875d0eb607cc8bb87ef01764a7c1d392ec8abb0cac00180a3026e04e42ae8f3d0d6305a402480308abb028c001818d1f4605e42ae46898006028c34486b102f303fc07981791fb51ac600180a3031a3e8c344832b18f6012479e855d8abe15747794689831a3e8c01d800902723f0402c86891e7a07cc02480bb07020e9c1a1468980b206347d1803b0012157c779868901d603fc0798fdb1d8e0f341f680b91fea07642c0938723d51a262af855d87a23e0a1e3c18d1f46157c01d80090272))) (q (ReplayFast.packedGroup 6 0x158436a85bf037e07cca2840cb800601cc1c88e550726396401f8369001212dc25683430826032c08283f90c5239ec42a846f0fe104167278e49008e39c49ba87a5233a4bfc72040cb8646000c73b858500060e4472a8009007e0d0c72480470abe16440b583690ac2393c20980cb1cf61bcc07d87fd0e9e157472040fb808e157c9bb833b074e10cc93e40cb9c9e39dc724816105620afc25982631ce218d435c862704aa4dd44c7879d19021522039c0090ac2000c039859110c501ce0048561022201cc00b80510006002409c803f1cda392c10984371caa01bc3d583cd22d602ec0ec81f31c92028e023855f23d501ce001800900be084c03986e900dd01ce004805f0426158400180cb215e429c2fe83cd00df396472f8e6d1caa392c1b5932e8007002403780730146000c07d859106d2158415882b9238e17042de90a70dae0c7c0bc805100ce068408287af1dca486c48c810903d20f943638070820b0da41098689079a04120bcc36900be032c2fe8213079a1a2207dc009000601cc05183690ac203ec088c58b0c060d042e0818d00bd03ee051947100e6028c004800300de07a40cb80fb022205e41b78cb31ead065e07580f10f5d05e66598f5281f73f241b783731f5645fc7f140a380de000c00484b7058612b415c832b18f6028c02f806904360d341ff832b00de31ec00480030b1e01cc1b485610b7a03ec36b8f7281f7000c039832b00de31ec051805f00d2002415c82c304360d3408885610b1e0da42de891700be01443d786cf0c260e02051c32b00de31ec05180690c19028e039836900120cac0378c7b0006163c2b082c3095a0ae410d80a30ba60d3431185bd0dae0d6438c40a3896e12b41ff800900de05e2039c06f0012000c1618137057204e407d811100e60cac63d838907d2086c1f3891712b600c4028817905720b0c10d891712b2257415f87af00ea1d743ad87ef257a028c21b8e8b1d6a3c2c2c082851981028e25b84ad094a12cc7518f671da2439c79040738012000c03780fb022207a40398f9b0146017c3d7805100ea1d6c3f7819700ce3d5c21b83ed1f91065e2568073094a12dc2598009000601bc07d81e91f36028c74a81110f5e017c02880750eba45ac85c8f350ec21f643ad87ef0ac20e147e484371eae16440de8825089e16fc125826d0d6a0a6c7bd40a3801204e41e680f1020602ec0758ec103e6014c0518f3281f712dc256819707f2065c0398009000606d407d83431e6616440b5806f0ac2174c0db8f9b06520f4c2a485470bf906de7de80ff0146014453440fb80e6065c7de80ff036a01bc00481391eae015c07d817103e6200c05d803b1ef60e9c53640fb832e01cc7ab80571f7a03fc0da806f00123ccc0518f9b07a603ec98f40a3807201d43ae917702722af40519376832f06d4037832b18f60cdc306832b00de31ec0cb805700a63ad20cbc2b9065601bc63d82c30436216409c8137066e00c40b49203036a000c0048357036e065c75e8f531e62081c01c895b11ea01d41ae85bb0eb63edc3f78855253e161c7d9419782d2000c0048357065601bc63d803b00ea1d743ad91770fde08540cb83a726ee47c42919368832f01bc1958c7b000600241ab8169042a00ec03a875b0fde0ae4161821b0b1e158409c80bb03b2147c55e835d0a4623d40cc81970b76161c13686af1e91085609c8f2b042a028c55e4337836a000c0048357065601bc63d82c3057204e4028806910b2086c1a68917036e07cc05d83a7071e00ec03a875d0eb645dc3f7833723e20d84219851d262606647b9438f9e223d4c7d58f770b064a821b0c03b23e214742ad81991ed50d36012858f065615842e986230a920d841e885bc836f21641a681b71f3e235401d9464869b04e47a18fab00722af403a81d90eba02ec8bb9378836f04e40db81d901760e9c10a843725d21eb210acf2b1ea600e442b9376836f16bc7958abd1ea506d60db806f00e6017c3d78215036a014401280270012000c2b08e95006a01d43ad87ef263e019c7ab84371f92174c2c585fd0a9221141a6438580be149c30141b780de01cc02f87af042a06d402880270012000c2b082c3057231ec034935d043604242f680750eba0e147458e871d0206dc7474385857e0ae41428135070a3d4c7858eb506420ec403e88bb147e4214551438588ca0e14788838f1d6111967bb8eb9071f0ec4525438585720afc13881b7050a3af41d88aa2842b01440138fbd1d3231ec03480351eb63c6476281b71efd06d68f683a700be009401387af00de0024001856105860ae410a81b50b1e31ec034821b021229f448b85d30c4615241e88464836b017c02887af00e606d210ad1ed074e017c02887af00e6000c1c281b59d2a00d49c24073836a205c03941b58012000c0378073022200e401d8353096e12b40da8f3107a60e3c91641b58012000c0378073007604e40f98343017602cc1e98f532502040475e4111807200ec09c81e90bda3cc41e685ea80e701640378003001204e40da811100e607a41e680f1020602ec07581d903e601d43ad91ef0e9a2af475e82151f5501ce0888072868706f41a74111836a0d4c00480030ac212b42e9883f0bfa17fc1d383cd07a607640f980af068619ac42f887101fe3d6c08888b690e3016455e8a6090bf04e409a821700ce) (q (ReplayFast.packedGroup 6 0x215250aca151432152271ec2410c9e474271cc637225538d618991889bc31a4c8584d6b87461762695c23f006134461739131228e09042a4434d85ba133c1a6895a998318dc1344a6d8d4629b2659c4af07f1322e10e8c09044132068a39325059131f617982ef168d31ee024924c9813019c0dc4bb784820b225d3c0c5029d052e094814a974b06dc6f04b9f8a6214b43574a67865a299a5a8c1b718112c7e19f83d4960f08b464e4ac385ce08ac6108cfb02f62402560c4f9062a1c7255ec61d0a9129b634e854894d3074c1cf4a61882a0f6252fc6951081294e3ab8318949b139c0a74a4b8f1206da51ec41522e9263e30b839e92c304a4273814c92bb060c0e3495b899e509a49dc549123e06b4143492b847a220a494c2bd03f91fee31c87fa923f1a3c34b8548922f05ec0e3491589de0ffa480c1cf03ed1dde36e8776819b1b4c06647a985a651223d0c7a10f5123fe1b8924091eb15ec9ac48d586ee4b6a45cc36d250d22de32f875e8b030e742c048a9845623fa452c05926e11dae1878d6a8147028c3b5488385ce4ee2021c043202121c602b93908477059c11d47b782ce1eda3dcc1670f7107360b281cc8e9305943a447b582ca1ed21cdc32507351f1619287c490c70b6c3f846c789d21b1a309c2fb0c25180e275860287a30ba41e8438185be0e021b0c4f506c10d66268835890bf01949d14859898e4fa242ac04525fd20e60318838908b172c30845c189ee170241fc04d266920b603590b4904b013492748178612475c856871890070c4c30e81a322ad1fc6266944c8f5b133418c913b2899146e28d84208ebf08f4132474d89d2221c8908893029e1ba610694008d8f0c0438646b1a24a4ed4895469185d219941324689833e491a309c4e5220d1836276830f0e31180e1ce841707fd17b626494268bd713a48908893029a09d438641b7899a06da2e0c31101ce0542234c59908d20d9a2dfc4e10a01160697283d68abb08fc1e34547a82a149e39e91828a47137c442451fa3aa053225bc2b7055607da09dc07d007a04ea232c501089f47343864413861640fa1f2c4f9062a1c621e9c30d05090f4632d86fe879f0af4156817b03ed0f1e10e8221010a4eca1c7c2e72752098a1c5c2e702f64ea49dc438585a64e021c0c4cf02850d8630d86910e290d661ce841707b50d5e0a1834d8f222244377434380ce48ea0dac1b507fd0d062618502866f17ec38142158c2a15220f4c759029d06de04d8142836b48f403483f883371a44964419984562b120cbc31525c5064e1df83cf097106362b4927e82f300e42a98882827b015c96b411189aa0e748df4105826e04e435840fb88ce1ab2078c56924f9033637980bb8a2a1cca051c37506f63e6a03dd0b3033101ce20a866a80df09c40cd403f8cb21c02004c13511d628244d5882f1455000e037832b0006002401f807306d20e1c1c583831cbe398c72a855100f631ec01980491c8239240788e710ad202ec051884d252216a473685790ba648643148e76814745dc8b591e901460e9c0ec80b88177000c039836900de0e0c72a838b1cc60cac03d8c7b007e39040248e49017639b4948884d22d6041205dc003007e01bc195807300f631ec056813700d605ac9ed800906d20e0c72a838b1cc615440198e410092392407893f31ce101ee1c18e550716398c2a883691c96483471e83f71c960da4736888100c23912039c003007e002415c82bf00e6398c722807b1c920d0c0f98e4b0682393c1428271027901ee001807b007e040405d40cb8512460205dc003001201bc03d80731cc603ec01f84b7095a38f405d834107fd02ee722805b0012084c72a80470abe0cac0ec80ab23d631ec3ce8e4b0fde4a7c21b85871cda39dc0c9835880e7000c03d803f0012084c03981070f5101ee0398003007e0024109806f00f6398c0bc87a880f700fc19585610b1e01ec63d80bb0a3d01ee2c7803f002e012485580cd06b239dc7248e411c8a0ac415f8e5f1c9e1d7c130827504a62a3420684771a2501ce001803f00de002415882bf00e6398c72280cb00d204041ac807b1cee0d0c727875f1c92390413083c6819700fc0bc84b7095a032c41683fe819738f401f8179065612dc1618137095a0ae409c8c7b1c96086c103895b0062064c1ff40738006002401f82131caa01bc19585a1019631ec0398e4b0202483471e40cb8aa2005c088884d252216a473685792576119c73b4073800600fc195800918f6032a037c003001201cc01f806f02f30f3428b8107084101be001807300de002401f82130ed639542a88e590af612dc2568e5f26b2212c8f783f907f6487c080885f1c9504468b580491c823924082d1e51c9d032e05d81c117fd01be03780031cc502ee09c81f3016501ce1b4806f0006002401f8e591cc6032c1ca807300960f4c725922d250202ea065c57b000600fc1b4838d1caa032c00180fb820e00fa078d2ff04b24d0a065c55100120f3407880b9006601240ec8e411c92028c99e87a522d610e48ce884d1ce216ac2b486b51cf61bcc07d40bb820238f2039ce631cb215ec0b58369001204dc09c83950652012c1e98031017601440ec81f31c8239240218a5280df000c03983910726032c037931f0b1600242e980030722395401f83690272044408281f3009204040594111807e) (ReplayFast.packedGroup 6 0x443ea01821e8a7f14fc29b86aea21b166c35751079dca1c3a0b6c16d02d60872873c4f10e39063e1308ff9031d02363b1821b011a4fe285cc56d0bfd42d67818548a16735ec71390b19e7a2e2a856c1a3043d42ae37292b6a153186430f8548a10b428c8544f3d91263cf436e82f92242224c4af8277017e42143bd50a9860a0b84926908d044142160e482209d473b7c7f88ea3047a1a246104ea38f0a42a48428e251af63a8c31b86db05ba0d343c381dd05c205545c5826505f23a4a854c785193909de17d84e90d8e09dc0a64bb78dc62eda851c04904cd423615e81d51dde02ca842ce7b1c4941d6110821b0b2e06e21d4c2e90cb60ea281fc4d5235940f604c809b190940de0888e12a0371e24a1345c78c52171c3335017885e12e2809c4ef1edd40461328ff923ce199a806c3ff07fa0e8c9db5009861a273a4f2c9e513ce00c276bd12527010f364498ed6836b0f340da5005861e4ff27fcc2610ae209927fac67108d53fc63c28fe59f8a33ea7f1c155161d3f7e44986c69fb71a541444fcda25a44aa22ec679084604a422e4fc9847a1daa7e2c229193939ee73d895a9eef1e447bb4fc185fa0bfc5c84fbd82f6099a7d9c4f9226d3d8e2c58f629f5744ec18c4fa78cf2108c28fc4e70a3d3e0e30a8f829f4748f400b922e835f023430f8031035e0892604c4f7226d1e166048785181236da12fc2bd04be07da7cdcef303ed30266048c2105ce3e6c18f8f9f82f63bcc0bd82e7079e09827cdc17b05ce0ad41304f93a74e0c7a1a8c35126da012c0fa4f8f8b2e188a7c5c723063d3e1e27a871b0e3218545364f838c3650f27bfc2e70cc617dc37f4f6b813604fa7a0c2df036d3cf630494009e770b7c897435f86be0ff2604cc09056a0b9c9ef8c209e6710b4346864f1c8130266048edf9e6636da75cc30109d23b7ca004c099c4a3ae46044f379afa19d46bb4c099e763dac79e81ab18120b9c18f816b0e661b8450c8f369e7b3cec7b58c0905ce0c7c0e787331d3f1884420859b191530261738f6b063e1c9c0aa8f3b02d6389460481ab1d3e1b942a08f369d3f08f4144823d05ce19c47a088e71e7a287a604cf6b1e76073c60482210b2e06e407581cf1f060b9c30c85c91a57090474f4c099e763dac173831f181214ec033816b01be1b4c6954f6786da414a79dc2e71ed60c7c79d91571c4a3d9c7bf4f83802e0084173818903ee07d42fc80b49eff18843994f3186023cc27b3c2e7063e1c9c71391570c123d9c449940117153ad616f8eb49ef708f41424f3b9ed6073c79d435785be133c1ab4f7791221bc27b9ce5926353dae1738f6b184205ec428817b038e16448c6817b05ce03ac130801700420af412083cf2272158405a85f30b913dbe1ce84029ed74f5c6104eb982f60b9c13084cf05be0af41e791390bb63ae27b3c4cf05be0b9c3c38887070238e4377808f04ca176c15e81fa9ec7163438e4f5f811248f40fd4d2b85ce099c13281871a553d6e27783f89e8308f47a04f578c120ff279ec30109d23cf27a9c58d0d553d2e16f912f0f224faa7a4c4310971085627a8361042a1c6a7a2c4e70602184c0948ede9e870bfc9e04f418cba247a79ec70d0d62225a759c2df1d653cee073821a9e6f03ac8998e8b0272000c3d780310bb602c45da4f31839e086c8ab80bf0c123cc44af4f3582f6071c36882669e670c5c3c24f31a23e5002788c3131e213cb618891309e57132c1d986ee927708f432e91330dc624ea660ccc12255395627c83151ca93c9616986ec9df71a9438e4ac38b16071a3c2cb071df61b7c3c28e4f1586176c2fd82d1000637bc89981b71af61e1c3c487e905ea0c642f585c11715124e2498142927708f4899830b0dca24ea790c83f04cd3c7e32f826692530b9c49482609e3705ec0fc4f198e3e460a78ac61d23953c4630e86171a213c2e1ce83dd147a110a784c705287a3c0e0eb8d6a8bb30e8c30a85d89dff0ba49dd47858f0a2c1a777c18104c13af6189861d043a166c56047859c9e3af477780eb1df630845618e271432200c2f885f706261e146884efb9d7a389277bcc9d0bda380a779c6f304cd3bbe37086df1c593bb60cf83d29dd30b440db4df1836e37c275ecebd160d124e249870c9dcb294c44e4ee386ba0ff2757ceaf18c5157615a82bd0ab93b7e88f814c9daf424c3634ed188863b3e24f84af07b93b2e11f93c29d8f05bc6954ebd9c9e073c1698ebc9d570bd47554ec5a80246544af4ec18b82057a75ecc21158644e42ed84cf1d73023c1ab4eb5a24a1e2426783810dde023c2ed93489c6b188471a4eb3a24a1e2417384cf0d620e0437782bd27593ac637281d30591197617381890cba098a757cc9f27a22c3a5d3c4e9174d3aae44388911d5317ac5294ea58d2a392a751c95b19393a7e32782649d37062432e82669cb3038c72c4e9981d6057a74ac4cf0ddd3a4e11b877a94bf297c2934e8f85fa053a3b1c0e50ec53a2e09b823f22613a2626782df1cf60502743c18704cd3a0e85e909f04e24322740c0c505fa293273dd14f225539a67348c229adb06dc6b64e71830e48ba736c66704c939a614a8be29cc70af410e4b1f89aa2c7a72fc2f105e62c9272cc0dd006139564348067032d393e1158cfa9c9713d438c4e49857a0abc1618c809c8b0af415782629c83090431a43f587ea)))) (q (q (ReplayFast.packedGroup 6 0x124e097879102aa366c1718e37060a05bc5d387331a8a073c16b84930e161f243c38df1039235b23e4d12111263b12385c2d7168e2e345b782fb04720a4c33b81b70f0e224c3e8870b04fa18240ca915689270b5c36f81cf22a617ec8a09145120218dc04780b1015205c42498f310342068c3e48a1d0392269a3e4c169020a00c41648247215242d2249c2d7168e2e3417d8239052619dc12d87c90f9e224c3aa84929b370b8c1828fe302de366c6a4906f166d366e18282e31fc62e9c6cd82d7060a3f045c78f3d0f0e3f7c2438e069f830b5c171830521623daa6cdcb4720de35fa5d3d20317152e963048708825f04bc7134133859a328a097ccfb025e04cc7f287911f822e946cd8ba70f2a1e24175816f0e760cdc6f78db71a8a0b340db4d9b9f822e9c3ca878902de366c6f781b705ae35126cdcfc1174e1e543c4816f1b363f7c6a24d9b818a1b7c26c85e91c46380c33886770cea0e746bd8e13237e0c0c15f8288974b3f945c5412f991e1e440998fe519f63f04097822b05ae2d645d387950f1206dc7ef8d9b0cb23692097cfc105d61cb419b803f025e0b5c7ef8ba48267389c6478fe50f2204cc67d425181de257a099c0eb02be0b8c16b8fc11c4a04cc097c787224204ba099c381225e023c128812f974e2e2a005c133001604ba32cc6592281493e3c48fdea48b3f7c8a78858a4770b7c91d524182fa071a91dc897113a294e7578a52a46f0fb498d4fe582aa393c6db403f89ae00fa7f1c72d063d097608e825c960f05f405881f88fe3090c14447918f223f943f881e5160d1fc63f88b0699470bd4628c29706312eae3f3889327811fc63f88ca302de314416b8bab1fca1e4417283051fc6318c0aa8e37161e1cb464f81c98cee07227f1cca324063f8a91ac291052a351a912c2971af940de890889312be500405f9036a43f077c3bd5217a166066a3f8c7f1160d42ce26c9216a06f182411241c985f60a4c11c84e90d8e17a491b8899017e07243e993cd04351fc661082db0f22487c3918fe5060a055481b8b8b1bde389c3f8920321661e1a81bc16f1a8a055416d872d0e460c1436f8b8b1c4e388c18084e9240635ec85992370f0e07742f68003171635ec7018f45206d48860889438a43f3f943c8921b85ca38da90bc5f50cae1bf277dc30f1df5485626c87030e0217bc2fa932aa4270c0c18f520f8b1e1522904c58d05151e463c88e24a40f16ec0e252038616067c901879911361b1ca0086710c12503a901c95f017e470e90684129f8b0c3c34a87270e31398ea0986890e26398a3c8cc9d24061e44075876e9d4b0c3c7524791a406481c7e28db712b61e44448920923c2470a904c22919f53f167e28db719f60c144ad878705be42ca903d209240d483615e8688a41336dc4ad87911122470c18786950e4e392a903c95b0f0e480c7e28b8b19f60c2c8428e269d5f0b7c757520584861a22901c155160d470e8e18c8ea3c31c9c8c151d585f61a0c91a8612a38744fc71151a18356086a8afc243059145360e7914503ee01242b38190a28718849f2508d879a221c89f5085a242224c1e682bd1d8941be0e78f37112e1e54762425185be133c36d87950f324494377912b0bb609440fd81c9055141b62b381f8a07b176c1ec4ff18f22224489f4fdf85ae132408e81409eef0bbc18c4f3785be133c3c491251e6d3b161808ec492c30be44b04f6b85be133c3c388871e6f0e048a686ee9e13133c9d593d09def1e240a04edf809a4ce2757c789224a44bc12b912a84ff04a4273827f27960532751c5630cd138de182831e84bb457c12e4c8f82de3512642c4cf05be3ddc1c04abd83f607dc024934e947b0124130493992723cdc6c04939927238ac33c8e18927319dc3418e14926b3f7c3f348e78c2e2af22aed0a90ab905be0b78ede8f4b0ba4132478585d238da0b7cff11d4605bc0f2c723230505be7f88c2102de05ce11e868882df389c07587851fe23a8c1748c21060a055418f872d02de1bcc135817303ca1b7c2ed8003228e1bdc47382bd047e1e9404648e79fe23a8c1748c21060a055418f872d02de1bcc13247a591ce269c7a2914283cb176c0018305210a423449b924d176e49fc10d41738306099a0b7ce271d46462417486df1fe21e140b7808f207a1ebc26c91470e0a198c3d2801f1dde0af449a416f9d463fc43c280eb02e613640f2816f057a0e7449a832922c624de016801f016524d617487050cc6194c854821d03463c220f2cea305d21364382866323121b7c7f8878501d63bbc0f287a589b20e7451e92a722c5079684680b302720b220b9cea323120ba436f8ff10f0a092c07580b90f5e451c0f28939126e24d45878c63193e32147578c8f0cee133444b85e90f1202fc06180c11ed6045c08d874b0f4a05cc77b82bd047e0234110818104d648fc8364ef79d460ba436f80eb0f0a02e43d791471fe242ac8d041e581d61e1405c8ea323123fc48e1906f03ca35ec5c58ef71e7a1e1a8e1cd7b17163bdc8d6c2fb0bd61e1a8d0cea305d23fc43c28939161e318c64f86770bd202fc1328ff90ca650f485490aca32b13a4180814ca3130ba433284d70e0945ce18085ea92bf0c044af516789aa0f742578450a2b30f343f35143940a13bc89b51238bca37ba88fc5670ac6099a583cb071b6d445e30480bf043d) (q (ReplayFast.packedGroup 6 0x17d43308704a76f0c049e053b5859a31429d9c4df0a014ebe16b8140a75b0bfc232445d89ce11729acc2d126b1497e175925e82970be40a5523f8d8a48fa4c7c1d7131d3c0e30c8f02878f0b0c00185db056207ea0b6c16d078d4eae2749428a4cb16cc9324fab85a23eaa5b7c13716dd4e9e17c8301199d1d36178874ca6c713849b18500a7470bd417882ef199d4e8616e86eca73b0b6c0a1539989c2138c57f5397847a09941558288a6b30b6c9ac5395891e11f41b34fab9f56050a9c9c8930f1932ce2c68cb2a723138427184df17114e361c18490a70f11341325385818a4b1a9c1c4e109c6292224bd14f092d4df63c48381011e0b9c0fd82bd0d6129ee3588381057a447251aca7b14694de627784029d1f0314747502b81e603bc07b902aa05303fc07e9028a6ef008400b80b2a317462c28153738b3a15229b8c0fd01ee03fc814536f89c61e1c3c491211066053c07b8502a6db0c043bb53698a5a0d9a9b3c2db02814d961748704889f113c2815363a78a20c29afc4e127d939c617381f71ce207ea9aec2f50eed428e851922e9033019c40c535b895612d41fc4c8b857a08f4645535985be31da3d6c2db0f594d563ac895ea6a71aac235534b85a2050a9a2c4bf097a339245cc05911712a0e2178a82903306cc40c936a996732cc23553438ac6159c1315341898212f46d4533d8cee1a0c6d853399b46026c55d425f85ce097a96dc2e9287a1c12808c49d25b5119627084649e933d24808533589b20f527a4c23f058209047a4533385a25182998c2b504d1334e6698a32923708ac116891aa63305a498c4cd390c628fa056c0ad00612fb611e830f05092a0e11f811294f729e44b08a828897334c0db8a7a8033006400b80e8888b112c2224a5194a22ee41158beca657207421d53259b3e218c63a531b9ac625846d9531982d606fa98bc78910c515ae2b58348a6272bbc57d829515d91a76187869d220d4c360949306a317462c0a6530789c650ac0a6530594da1c72981c0a1147d4bfe370823d26194bb662d9435153d4ba60c48563071d4b961b3853908614b8e2b68266a5c3019c7bd52df8a7214b433352db89420fe296bc38505a644f2969c4e305e607a2967c2ef04f94b263fc814ea58f0bf476c52c596060a5458952c389c60bcca1652b784ca18a4736cff91cd94ad63f28504a567137c22c52ab8a8a14ec3574ec5912644840e7830b1d894aa624f8634a54b3f7c950d2b912c146de1ce80af083246da90bc36109ea485c2f791d2a53f0bd41798b90a42f485490b82ab0e314a7626b91d90e013a5620c92ea991f0b7c3c4912507023a540478c8e80571904015529b811a056456b5299833e036c10d529783560a2a949c5610ad21b62947c309063d4a1e30e86ae9c0f15c43344d3b9a76381c6a44d3b8c7e34ea415c03b105549b68dd82808f3f01dc3cf91ea804b00949368548a50b067c92c8412a4fb00a401180e8a4db172401680e8a4d30924164525f8bee195c37f4181830206fa92dc6310491495611c827f85f209fa0a2c2d7099205128fac65f04c9475609491d4a2a30b5c0e450858616421269dc63d1a75448e0d6828a9ed70b941818fe29afb0b9401f447188e2380a036c36500d935b616986ee84f70ebc6e54203840609ea3f5c59923e91bc616c86f08f2302fc1fe43379c4a448c64e412f85d60cda046c08d01d604bc0af425d84720bbc7bb87eb04f904be3c8812f1c6a09725d3c17d174d2f46175864d0e01286e17582c8911b0fb48ba425d9c9e0972401c56d0bf909760468db680570b5c12e8fde804b00ac01280e88f9f0c3c27a92250c2a1c72375c5f10bee29b2046c12f111a07943c8812f111a2f44610816f1a8a454418482e316a2073c37082d7011a1bac7148d7f1be62e3c11c8293036e0be43c387d11082188433893cd22ad1bae16b8e230c7e44fc44787551ada0e0404787af05261baa046d255011a38a41498d7e811b454c40181cf0dc205bc7b591211436223c3aa8381011e1ebc8a281f5228e0b242f9817d0f9e02342a44a1b85ae3a5489f85db171a287450d8d7d131e25842a48e150d36210292ace25039e1b8492a863f227e223c3aa8381011e1ebc37552559ed644849228b8d1afa38144b084731c294546310908297a31e444468e35025d223609783090f222f4439187cd85c60c7a375c2d922a207ec3e685db111a1baa703c6411c0d494604781f4991f176c0fc4bd197a2323a912c4f50a9229b430d871c97a304bc3c881551c4a0b8c5a8924519f62e2c7118e03227e221c8908e8108e6384a5d3c0b103e92d461848727063d18ce79b87e8825f04bc71344938c6610bc124412f8f2204bc0e7816f09262f4416b8ba70b822bdc9128bf1225e2d443c387890fd21f241858be3246b0a447bb52258b822bdc3c8816f17a20b5c0e78305225e2d443e48786a25f0bac2fd8abd22812e9e249812f0f2203ac6128ba702be2bdc837c30505c641ba74cc6771269124e2498ba71d31344e8978d25246a344a897d12f246a4892897cdb905263572883c245050d42d60cf830b1e6142c624e9250a107067c1859156a05b0bd48834fe5a4761c3a7e0cd9b01fa03fc8164df1a10603cc82f4d9ba0e603e482f408d96de02325d3c5c1025d2dbe371824705911f3e2a2802f04911c2e014801b0169) (ReplayFast.packedGroup 6 0x47a41d38d931f8d183e37286e306564dca2f3c0370b7606f437286e302d23f0c7f9832b0b3a183a254c005006e16ec0de86e50dc605a42ba91c50952179c7e18ff30656183e2b685488bcf16ec0de80050aea47140b484a9080a1b9437180ff0bce15b42a4832b072a27622f3cf890af2402a254c4a90bbf3de47d28fb101fe15e635e851da71616b2254c51d066b00ec1d791f10fee204407f840e800b00dc2dd81bd0dca12d437184a302d2399c7298e5d0656167403591c50a92395c2a5856d0ae205fc0c183211cd639d435e85ad109a212c25491772346183c73783e71cc20f5498a83af000a0cd42ef85e70ff619142bc8e7f1a721b3473c45df8dbe177c9ca8dfa8bbf19142ef8c4c8ff712a43fd85e68c1f399c7358e57096a128c36f85770b96183c73083d5075e34dc6fb86450669183e1f4931d1c7d00de40485bb037a00dc733857b1ca61b843078e57104a3984436880710a621e49808e6b1cea033473f486d806e391c40485bb037a00dc73380630fa920962dd81bd006e399c2a888090af623d446a884d109638ec8bb91ef282a20942b68e6a904b15ec37286df0faa50540008e6b155e07cc75d460f8b760d4c37284b50dc612ac194857324320fe41c6c2b305820e3430748098b7606f401b8e6706a60acc160836906da480472b8e610c1f183c221403786a616ec0de82b305823a4401b836906e650ac2218fdd0c1f11341328824806f16ec0de8e9100b2183c404876500ee00dc77a460f8c1e47142ba92cc8c1f16ec0de8e9100b23e9401d80770eb6183c8f7805910da16146aa8ffe8c1f01643ad91ef1f2a183c7ff4f9580b24a0422992749d770e9c3024e918b7615ec1ba9261238a166c7489277260216b435d926b20413a462dd9261238a166c1ba857b00b23e547939282816f00ec426885322ee0a345578075074e03ac07c80f31d2202dc75d5261a65e0dd402c9260a65f0dd42bd805910da20243b28077006e3baa940c6e30dc2166c354518f81fe4e2a8bfc59908ce1aa2835c55106f60ce26c9c1f30c09209641287c1809a0b14159917e8efb15342a7900b1fce1f047e745838b5241ac93c453580ae364c7e183e707d23fdc7648583086e03cc3d88535051a1df26c9d32f2502364c7fb517fa31e45fc0fd45af83b247142b980570b2a3fdca148e9d271e3f7407f85aea85347142ca8ff703b2015c07c85ae9b270fb47644d558d9a400a698cd311aaa34741498d928fff20ec7ec464b8ffe192a907c6e50dc60cac907527786ea016493b526f8dca12d416384ab09463ed47ce832b0fd549ae2b986e30dbe113433386d3204d40ce35d926b24453d462c781c49e4f1b7c35a86b71f22113496f4f138dbe1b8435a80ba9e1b4e1c22149d380923a7407683e91d9121de02b8876935f0f9c73749a586f649ba037c05706561b9437186e102d247142a4854b0ae226944d786b31e4e408435e806e935f1b8c37089ae934b1b8c37089a5135f1acc7ff49a58dc61b841bd8fb50d67119c359484986ea0dec7ce45bb85820aec14284ab09620714a2885bb0aea16cc2c5858f08d621247b89026909340cc15d82c1050a21244d782c5057608743708f591f9609cc4d249af858a0aec10e89af1e1a09d422b8d78935f1b8443582730f62201ca148f23134b08246658cc70cea333a424c2c50576087416082851ea23c3c7be8f8d04f2115ca27483b9f760dbc73f45bb82d20b0415d8285038a159ca2886e50dc612ac25891c50a920cac235883b0daa1b5c2dd89d328a651647ec89a506de3c4c7bc8fb108ae21224d2ce531c8e09cc22b89a4907712ac258832b08d60b0415d82851076274ca2989af28b339e47e9836f1f6926be37089af04e609e478754539c9a3d641b78f5490770cac16082bb050a0da441d8f711eea12ac258832b08d61b848138273135f26d44d28675135d3dc636f86e10a321cca41dcf511e1e3df441d8f9493a712ac258832b08d60b0415d82850dc226744e989df0d063e547b882711e4d514637186e10b1a1b3c355544f8412331aa26cf990d76409aa24cca51a06089c6df40659eba01947df52718dca1b8c0b491c50a923e942b888551ff5471637286e302d20ca42b98548900347147a888011ef1471619586e5096a1b8c16384ab094605a493887eb0a9215d42ca94491f5a3ed435d91c4a893154494885ab0d764072938c56d0ae250b42be92711ed950b643c9301201550ae7e18fa506de399a03dc5510a9e3ec202ec05d040e01ea2f2cadd0bca2b22a14c06308ae0d6aa0ac36b075e155c436800123e10fd612b83f480f715f403d53cb85ea13049e55413897a16fa788c6e11e21500e27184c103d14ffe1718f36a60b0c2c98253f785d2134c9fb53fd8fda4fe63f28884a7e70a547bb51a7873a469a3cfc1e30f3d498601d857b24c24b42951c2bf05720a128f1d1e3254549e602b80748c971624325431d876a010418e92789dcb3b949f653eb85560ab44168284a7d3138c28191cd0d8d4f969f28ac5080e2b229f2c40d0816372a227c4e1089d3e4e1718f92a79b02bc0fc503d8a4620cc3c4912507022284047903ca7970b4c2df8465106620f489287571e4a1ae418c46c18d823c922aec2410ab94f1632d9364a42f1c7c90b4d7d8e5a35f238bc3130e2d4eeea0091cd0a090e7e2f7839ea773))) (q (ReplayFast.packedGroup 6 0x1cca03dc57300023e147d28637000a0acc25182c1096209942288ef504ae10e45e74001800215cc2d78ffa80031b8400085510a9a01ea000c0bb109a212c429917723de0a340008fb11cea16962bd88a4800347bc1fa80b700023bac72b80590ed900062b880b70dc61b7c2d2866708660cec00087d48b4b1b4c3649026817715ec05b86e30dbe16942b885ab0d6a02ec33384331f763c1c022833b0ffa1d9473f80591349169605b85ab0d6a02ec81145a398062ff43228bca8b0b3d8433882bb05823e14143827317c90fd61fa80050b0a168c61445858d6a0fd42d38585016e3eec2a885a5109647bc41c8f288b4f02ec05b8005091e2ffa1fac6710ae602dc80180bb0b4e1ad41fa45afa006169e36980ba8b4719c4789944c81771b7c37080ba87eb0fd47c24573872609ee00280b717fd058e2d88548816f0da40b1827b233e02dc2b9838d107515e637286df0bf915ce2b9837306de3e822b9ce6106d6395a05bc36904f6467c05b81631cba3e741bc8fbf09533f641c6c515071909ee0b180b706d209ec221840f0a2e1ffc1c6c6df0dc20e32207c005096a128c1eb834f07a90e3636b873284f7058c1b480050b8a058c00284a3096209ec76f92dc84f70acc16091f482c7058c05b8369000a0acc160838d2855058e05b8369000a033476f8443019a0acc1609386819b212472e836d1cad02de0b180b7019603347d280cb02d215cc3078f61000a16bc41f40cd816e0da41be80cd04f6103c8e284a90d763c9a254c4ab065605a425186e5096a0b1c2b987eb000a20fc3e08fea881f1ad437186e1081e45fc7da440f8d763de213dc00505660b0413d838d9e1a3b7a13dc0051f4209ec7d8838d1eaa4afc416826d07ce114c2338fad1f6a15dc2d386270d0d0e362be83e71f5a169c42587ef10e212a213dc32b06a6001437284b5058e12ac15d84a3058205a42b8860f0fd649bc1438f791eaa09cc5f386d31f75033605b835306d21b842a6827b1f4201ee03d8fa9019a3eea13dc443089a1df20cec27317cd058e05b80cb06d200147338e571dbe110c0b1854f0b4639d432f8c2882c705a405b8e570ae612ac19584a30dca12d416387eb1cf2032c7338369088610cc8e28575000a3b7c125844d1cea1adc3138649245221342d340b782d21b8c372832b02c615242ca85750956128c25a82c70fd6183c05b837706f6154400282c505761b847308e4d1cf239bc1b183e9044a38fc10892d5177e2f1c3f7867525e9058e05b837706f60da473085710ada154419082bb05820fa413d805100d6391c7268e6b1cea38fc2be83e71cde172c10881631cf20a1403c416382c6189c13c852b0f66067213dc52d06ce114c1f383e90ae215b42a883211cd639d471f8e6f08ce391c73c805b0d6e189c00882751ca502de06580b71ccd032e0b48567241d02de1bc803b1fba0da47c280050dc60aec36f86e105823c7402a80371ec20a141388beb00f23ffc91187b1051a01c44e980b70d6a1ae433a8ffb17c215c42398666816f1b7c0028be917ce21d4243824b17be4d3c3228ffa80f31b8c37085990d6500de95f94571059001616282bb058216ec0de800506d200dc2ce882d238a02dc0658e6706f201e47ee40cb86d220b416282bb05820dec1bb80791cc102de1b4882d058a0aec1608e571f4a0df47d08079a322119c0654037800a00dc2dd81bd1cba3f0c1be837b1f7e0e347ce4005806e16ec0de800500f23df47e180b704f615c42bc8fce84f702dc20785bb037a00dc03c8fc304f63efc00285e715423f2a2f3c6e50dc64864463841b13b102de03c80370b7600140de8fc31efa103c05b89170bce16b4429828d0a3b147478b45e78dc61b7c35a86bd1c0e3f3a05bc079006e001407c8e97009203cc76180eb249901e6207827b000a16ec0de82c1096205a4195806b0c1e15c40bf818500f202dc07c80f31d3a181476440b7865603e407986250bce02dc7c04625858212c47538ed50c0b021499045e78d7a16b4426885322ee0a3442a8edd0a3b01544d2407982d216ec307818502fe15c4207827b000a06f428e80790b7606f4002840f0b3a0cac01d8f1d00aa01d43ae917724e23bd203cc079016f3c3c02a80b725220f9c7c640798af201e4146885325220f9c80c451d9fba3e042bc8fe6881f103c13d8005006e16ec0de81691f3a3e847bc8fa50c1e15c47d886bd0b5a214c146807901e612a61f48ebe881f09ec01b85bb02d215cc307838d1f7d09ee00280370b7606f40b4840f0ae2183c7be8fc301fe09ec7ce91c50b363f4c35d851c84f705a42dd840f0ae2183c01b827b1f8e06f47e1800501fe1b9436f84a9074e0ec430281f31d2d12a62a8803b113e47c213dc5bb037a00dc0b4840f0ae2183c20284b50946176c25483d5072a09ec7ce44a9800a16ec01b8169081e15c430780ff037a3f0c8e285750c49103e00285bb037a05a425485e7100e16748e2860f0a9603fc404840f00f20ebc14693611f49202644a881a87eb3fec7d28fff1dea189c1fa48078bce176c2548005006e16ec0de8f7d100e3f0a3fdc03b2629179e2548005006e16ec0b485e70ff615cc3078f7d1f9e03fc9c593008ff7179c25480050ff615b47c48807a31e50b23fdc5e70952001401b85bb0dca1b7c0b4860f1efa3f3c7ce9301007623544268e9722ee) (q (ReplayFast.packedGroup 6 0x413d8037000a3b7c25a82c7056612ac25186df00760cfc7a4403b80022b9c13d4037800211ec2398442800305a4000803b0c1e152c02280cb008200dc05b805d066a3e9202ec045008200dc05b805d0ff61ff43b293a480bb00dc0b480010076183c2b880cb008202dc2ef403b808a00040658041006e02dc01d854d00de3d5402e80571d7e22041fb8fac80df00dc02280b700820004065803b0ff645dc426880080773e947b0803b0aae0ebc07f835323e1011600080cb008200dc05b80451f523fcc01d855100de3d942be80ff0b0501be02281690dc61b94000832b00de401c2ca85490ae2402c0208fa9007600dc05b800522223b3407f805300ea1d748bb88551df101be0228001008200dc00282c5057618240378f650f7e088407f80db14b101be0228fa90002032c7f98551008202dc4794001806e10142078001016e00147ce806f072a01ec7e3834f1d2e0ec45fd407b80023e740378037080a0e5420780b7000a0ebc5fd406f808200047ce803b006e02dc0028567008a3f1c2ab83af23e21fdc42d806f03b24a347e588890dae3f62037c0011f3a00dc0228fc7075e010401d80b70aae47c43f987ef0ace001437286e302d24d1c00f85490b1a16447e98f5924463df2020c037080a103c02082351cd5011601b8405081e08d2020c0371cae0ebc202840f000a302a01bc001006e010473380cb1cb9010601b8045000201047e18001095101060658037008a02dc00282c5057601ec29a8f60806f040c0228037000226bc72e4037808a00dc00085a71fb100de0818045008215341f383870b4202dc00282bb05823e3409e8037050a3c8c7b48bdb04ea01ba09ec59d0b323da443b901c820701140b185770082153405b8005058a0aec0818e570b52212c3f7813d00f63d5209ec2090279040e0228041016e153418e8163000a4a4442591a30206064410082090f7e3a320c8c577108a0102081c0b72522212c8d1804502c615dc02085cb000a040c308820104121efc7264103800a02dc0228041252200ec304816310a60a340818a5901e6212c8d185770b960b1415d861107d24644104819082070b1415d80eb020649e403a822100a606463df8eb682c7000405b8f9d2522214c146851d1cb9010600081631f3a3f1c72e8005069e3a5c02081911f8615b405b86e301f20ce49488fcb046a0cec1d38f59155e0d4e9089278867749fc20a8902867300141a78e97016e51aa0c8c005069e3a5c2b680b70dca1b7c2bc83a72172076472e81911eb210548e3419181f2015c93c875d0eb61da43f78425086e3b0c1f68fca82c702dc002838717fd02ee16282bb00f746443df404580023efc0658fdd00f63f9c0228fa1016e16b4426917710aa3bc203dc0011f7e032c7ee832b1f421b9425a86e3058e12ac25181690ae2183c3f585490aea3fac7ae85511f0240cc73040458d7a3e02000c045000a000405b8bff06a60e52022c045000202dc00286e50dc605a42b380bb00f63ed42c6890f0a9102ee1a986e50dc6240c2a4858b26b501ee2b380050dca1b8c0b4807b000a02dc02285670dc21ad461692730cee19d43258f5480f7243c0b18c28808b0004207800501760ce40c885670176155c03d8045000202dc00283bd07ea10cc19d87fd0eca1f6c73043f58dc61b7c36a8666877b128c25884511fce10e46094191817601ec0228001081e02dc00284a3096206442b88451077a15ec1fa85731fcd0fd698a915d07e90ef67ee8ffb075e10e4602419181760004207800503220ce47ee419181760004207800503220ce61d78c0a832315ec03d8001016e1b8c36f92d9086610e40c840bb8002103c37286df0176200c7f041919fce199c3698fee817701ec000840f077a120c2d180bb0672156c21c823503223fca05dc0050762301421c80bb1ff5168e2bd88d500f60ef4241857b016e0ce42b9c43925b1120e37186df0ae2199c35a86d30daa400c47f9015000a0d3c75643bd80f6000420780b7094612c42288573095612d41a983f9095612d400280b706a616942d183fb22220ef42418bfe877b001415d86e105820ef460d8c310ce21a0c1438be68b4b11bc5ff45a38ae20d4c00286e5096a1b8c25582bb0dc20b041de86710b46242460f867717c20a1c90c83f88b4719c437286e305761b8416086750cf2244c5f5828724324d6a1dec5710dca1b7c2fe86e11fe64bcc1de4573886615ec96c43f58af64b4219cc00520160d3c7534191816e00140c8834f1cd6016401d833901fe215a11ac6e50dbe200a0c8c5670dca1b7c2fe8ea081773e4400289050dca1b8c15d82c102d2159c2a485910b1a0a1c7b6902104e62f7203dc07b00023bc411a840f016e001425184b1086611440c880bb1de908d600283af07623be41a78e8483231b543708bfb181a30442378c0725e619d478240bb8af602ec46a8e848177154405b8005069e3be41d792fd10f101ee000840f1de201ec37186df0176199c3698f06817700047788353016e001437286e305661b7c16081691e0209942d18191003e01242a48e43072a3a1411a858b1df901ee00282b309461b7c16084b10ada15c47fc8ef91e0211441d78c05181e19145e6400180f6000405b80bb1cfe3e642bd9301109647bc2d28fba817701ec1fa851501761ad43668fb5117239e205dc6df0dc2) (ReplayFast.packedGroup 6 0x10d61829156819f219c3b980ce881f055411589c687eb265408e93ae87bb3a944d543b789e212e21d7c4f5226e136419cc07b141905d627182f92315040e268943e816f13ac533407b816e01ec081832b065a0cbc1db85190a1214441b58fd51fb212e2081c3290a3214242888fbb1f6e44da03dc0b706d214ec299832b07ea01ec1bc836b06ee4164957905480f70fd408183dd00f60ce20b1c37b1ecd01ee194850510661e248928163075e3cec1c0912b114200f4047855b0bb60f6403d89e10ffa1d3c0ba81bb081e25fc0bd81e71259103e31f840e87eb0ca408183f521c20cac86980b706d214ec299904b06ea4abc86d43f5816e0cac194843507ea435423fc37d20910fd61958329086a0fd486c4435816e0ca41b99051016e0dc41b98329209a0fd605b83690a7614cc95743dd820602dc21a83690a7614cc195832907ba412c82f905306da0fd21eec3690a7614cc195847f06d60ddc82c83dd20a911fe1b4853b0a660cac194905120920dc41ee904c886b040c05b83690a7614cc1958329121610d4419850506f20dcc1be90d907ba435221ac3290f12449421a83811142023c2ed83d9120910d605b83690a7614cc1958329046a0ebc87090d306ea0fd6a1083dd8dae170a0c8c1911e750e1e11e82e727bd040e081833886a7125c4314103880a040c1c3850510661e241c0808f224a22842ed8329225618dc1a94387870e02dc1b48420870f040c08383dd10661e2489288a1070e176c4fd893f07ea133c3fa84871445103e24389ec870f44ac31b86e70a8214cc19481d90bfe218c1c343dd880a14121c3c9eb06a7459c4fd433582ca059c3e14103880a0ce428288330f12449479d912b086a040c0a98419224a22843c48381099e1b6c4f588eb075a138c3ef4103880a02dc19c85051066449445085db0f120e0404782df270220c48908103248a0da419484212846127419a835327fe0e1c4ad88c6870f0cac19689211286055417088d327562d444a64353931a0b842a0853b0656009c196802d02aa03a43588403056a08f4311838706a6232445988a30e4e258411188be870f25c44aa88d70e4e2584111896686a70ca451188eb0e4e031483e4335816e0b7c20283390a0a20cc8929381114244ac3c48381020649140af85c1066a22bc4a7822b12f50cd60af85c10bb60ca41b48421011e508c24e8637066a099417381e71232246c49343358dce14ec195802706520ad411e918d066a436486290bb213209c48f1433582be1cf439c86cd246e1c72081d245080a02dc19981631066141419a841913cd02de1a983dd070e27dc922833513b2106c05b838706a60f744fb816310fa040c4ec86e70a660cac2a28329081e10e4247847b072a199c50e8a05213a168487684570d7d103e1a983dd070e27dc4ec8f4b091e28721eec103076f145c28c85090a223fb47f79136870f276423f833906a7040c282838706a6276419488330f1244941c088a1011e176c5304387816e0e1c41983af8f1244941c083b511410e1e08189d9099e140c26f847b14110d4e0818505016e2764419816307610cfe04d83b6816f02dc104c48f13b102de081820907ba288c0478103070e08244ec8483016e028419f835322550cfe31f8103041214142078832816f040c05b820913b21b9c1d7833e89070ca43738533065a15148ee866721ba18f44fd440fa24a22842ed893f07eb4df44c6438793b20fd420d838687eb040c10483dd87021e241dec8330a090e1e463808f077a026c1c343bd93b21b9c2a085330e810e1e4ec8415020602dc104838713b21b9c1d7c48509b50e1e196832907ba27b419fc33f06a74ad4447433f85be0ca4197912b270218dc22889e08413040c4ec80b70412106c19a9245090a27da104c9d9020602dc2428a1d0dce14cc2a2832913ee199c31e90dc816f0ca405b851921c1040e4ec820909160b7c19d848f06a610140818a1d1dae0cfa1a9c23506760cfc242848b13ed0366195832d09ee036219fc33b08f61b9c29985450866199c19f848b14390cfe43e8833065218f48748fb11f5e14641a9433b899e0cec11a883308f609ea06cc0d907f50cee267833b106621f41d7827b08f20cfa19dc789224a10141948381011e22842ed83d907620b7c9c0848f13d908264ec8405099e0ca410483870676040c1d788330f1244941c088a1011e176c1ec83b1890a27821d7c27b08de27ea19dc40508fe0cec4f0410393ee279c26a8102870f08244ec8163106621f4247833f88661b9c29985450cce288c245840505be0ca49c0888f0eaa0e04047833f020647b4251847b06a718f49228405099e0cac013801f065209ec4c48a05072a168435f86710cea19e41338a1f134e4cec18791b284f709ec280433f805e009c00f802d13ca148c23d89e2867b0bd418c433b89a2040a19cc5410a7614cc2a28a14866b23040b78988863b1434289913684f7137c504423585be1e248928f2b070108261d883af06ad06468a788a082c71e248928f3b087244aa09ec6e109da44da05bc5150a1e02da081c32d065250fc1eb80cb8bb6023c1ab40b786523edc7dd850b226d01ee21c833c80ef15643cf40758ba61754110406f81da01c202ec055007201da022c6650ebd010635e9064807705bc52b403785be44f44504005881637d2000c27b091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc26180d902b223ac96189c6875f040402f438d871a0ebc88586b921950ebe35b86bd21a10e3686791130d7644221b6c36d20c50cee18486b284331c8c3b9421787da065a104c0bf040f023c084413d86121f32016c103027a011c463862112de081c207802c840f011c31083ed032e25bc50c84c311d6128c963413d8206286402384f50c4225bc09e841b083227ac50c84c302a623ac2718759143201ec513896f09c60bf40a7804714320ce429d89d912de1b84195802706520cbc285844513f61244103833308d6150c389918d217504f6261832b065a0fec06c80bf075e23aa081c0470a2e040c28885a4820713b4196832b07f6009c01681010a22017c09e40478c12150429d832b065a188c100838d0d0e082410c833b03b20f5450c84eb09a2040c1fd85db042e011c001913687ab23ac9dd8a2a8677086429d85410c460e3434388eb14561824195832d06760fec27593bb1431086629d85410c460e3434388eb14560c04304832b065a086419d83fb09d60c7450c433b84120e3429d85410c46036c32f42198a761504311838d0d0e23ac515820900ca086410b8f3080cb0cac196832911160fec1eb83d509d602bc2fd8a19144e0cec312404780020cac1948f5d00ca3e847df81bb0b12011c2af8448863b130c9b142098a761504311838d06560cb410484eb07f6036c244848b091a14344ec89eb118e10241f58f710639122629d853309120da424685bc891316ac24489d88b5714cc29d848b0b79156e00081f6896b0c143e64209841228642d5853b0a82188c1c686870c1216a43b6841d86024d8a1f5c32b06524384878836d21f9082629d85410c460e3430483eb09ba13ac1048a190d0e130c20e43f1a83e5072104c20906d2150429d83eb09d628641c686230a66486c39685bd02b219242ea42098a8214ec1f584eb14321374311838d0d0e182410484c302b219241f84209943212d4104873a896b486c20e84bf097a0ec44e8441d8a0220c44498a2b26c650043d943f585d24fd21f5c6df0a761504311838d0d0e1824195832d07f6036c28691370976134c50c864907d60fc650c815f0c960fd44ef43eb8a761504311838d065a0cac1fd80db0dbe143489b84d31432192410c86870a660da40af82e50baa0c7c39685bc871b145c20e83eb071a12d41b4842107e22864202860906560cb4282883111261db427093ab0e1e0bb491b85a887e30da429d853306560ca426c9137214e1e841f88770896b0e3450c841d07d610142ad8421096a141426c8831226e04d43e0455b883a150429d86230c121da43a04445865a0ca419784450ab51da620a84051432130c1fac50510661e2441891210a7615140aa8485091e11ec325876911e21aa450883f512c24d344da4741883a14ec2a0862302be0c4491b438d883a182450c832b06521f541c680cd14321df43a084208efb1b7c3be47d58dbe1f5425a877d882a1df23eac32b1fb20ca441d40cd819a50aa3e0c32b065a277c9d588de883b0fac304841c8f670bd446e441d883a10140ac8a19098628ac50c850510620cac196877727560bd40a988dc8f3f0b6c0f381428efb01ec26184050eda27744f784e10eee106c281829f1196292c419477380f6289a3b6c07b14611da6501936d11c51d6e27084e311e11d3e00082c5056607da3a0c41513b11ace1728f8a8d0f0cac19684f701ce0fea32fc5410a660cb4194893707ae0f6426c85fe8c97130c27087770a060a7c18088331146292c4704649918e102c4f544a38946231a302c32b065e11aa24bc40500590f76a178fde86730f7419c8153091e121c23e84968bbf1c7c7524497898628244fd89d911d627ac26f840709fe20c441991210f1225847ef89ab0aee26321eec4870672054c23e8329092e10141ee8a09207a289a1eec71f09b20ea450489fb11d6263495283dc892f130c19c847d0a760cac013832d09ea10641fc83fb0c4202fc24b84df09fe20c489085df0c9240148c68e8311b5177e4b0814f05fa0bcc4aa8fc512ad125e4728967075f138c17e81e88673123c243847d0dc213ec31285df005a10842618497075e23944fa84a509c613fc41987891fbe26141d48338892f137c27f8831106644843c4864b12c218144598ea50e3e125a325c64b114500b627a832b004e0cb401691f707f1192ea1b88d30c9204bc2d446498e3e16a2302c831224213d43028e8111b63f1411588dc8c0b1814366869523062552302c84112dd177e2478625032e177c32483ed0c09192605e86cd15811896463840d13b118164ec85d586560ca42ea942106da179e1ba904a8bbf1b5c36783e48bab0cac19490d302c643aa2e1c813106d16ee1dd83188b63176c00187dc8b5f232ca1b89468a8713c4195832f0a85169609a85a48b5b01ec51645ab898212fc4f745a980f623ba2d3c30d26d516963708fb2887f3f7c410843e8b4708f42bc4583a25a51822acc2f50ab115f6170875e8af3196c3d24577847a0c3c7ed457386520cbc332855b89ae11422acc2cd1756328a13fc239052619e413f4557a27605022a8c23d06060a122a6c2ff26c514d603d89fe8a3b0bd4232451585c24a3a289c833224a2162287c40b0a051436013801f245a017a285c10700bd12d603d89dc8953452c1c244a391d603144b7449780f6232a241c30523fd) (ReplayFast.packedGroup 6 0x3d20b0d295107503d67948f7500a200047a6803902c20b1425582bb00d23b6c0a880f51fde0f9c80f82250422254c58d8cc7024603043a5432d80021b8c15986df05820cb2197c0011e9a1b8c36f824b04aa408c36a8ea2865b0984751432b8dc61b847a9432984c2492a129c0011e9a094c78342a1a81234b4699427b85e60b44261936f0285021600481fb03ee02148cb420b805e07da081c0090616073c11e91331d1604e41e38a3d00624b848d040b78612439a056c2bd055e0982053c009014e02b202fc0090ada49fa017c009020a017a016c0090d3a239a004c00911d6125c05b8a1909864b0c05f802f005901ee1508318805b01ec0168671041500b6081802d1455040e03d849714560bd405b8a1900120cac197847311c612f42328671091101ee081807b145602dc50c8009092e09ec47688e50ab24f2c46c88ef0ae61242016c5e9017e28ac05b8a19092e00243ad93ed11361f94016832b0a0a10141fe427b941202dc50c849704f60bee26192c284f702fc05b8a19005a0cac1fe84050a0a20c444982fa8207040c3cc889b0651040e13d832d020628ac016832b12be02fc20a83fc865b02dc50c84bd001212144714103816e040c50c427b816e2864004875b04f61014281883111260ca623d8a0905f7125c05b8a19145601ec004875b0a6a288a13dc07b092e28ac17a80b71432002423d846504f64b0c476867511c909ee016832b0f2101fe25e850080f711f424b8a2b05ea02dc50c80090eb601fc03d850510624484449814f06da09ec17d89ab1d8a08344b742fb892e28ac17a80b7143217ac1a0427b892e02dc50c8a2b08fa01fc03d85051062224c9af827b0d06282203dc0b71432125c016832b080a130c03d427b9456125c05b8a190a0a20c4449935f0ce224fc4d58227051625bc0cf890e80ff0024475407b87fa02fc9614009801201ec2408a1880f701fc03d8009090e16b203dc49700f60b44261800909f60ca41968831107a224c3ab807f1462156c9af8ca3061a19c49b5899080ff002409a86df09ae3022004c15302ae002413d8a2b1432130c2df883111260bec03f8a0885f7103c24b802d117a1124a1a822b12622594841890680ff054c0ab800904f628ac50c84c3092e0bd4232867b0b7e20c44498613081e14d441e8757050620cc3c482d10286446433893630dba108c7ef81172886174403f82fb1166169c45742fb892e0b44a1a822b05361f5c3da87b90ef509ee00481571432130c0a9849706560cbc23e84f308d619c419688311066224c3c4935f119e286424b82d1028650dc17d400982ae28640a98497001200b429d8533017a169419c873d09b2192413d847b0a8616f428d85050baa20f44ce89db0a8b1d5c2a0c2d127e509ee01681570012286419c80bd0e7a169426c84c302a6125c13d88330f1217042a0822b118d150624b82d112c606dc45545358cea4fb2251c23d0799125e00489c687771cec41442fb80121db417d894d0e7604ba196c02d06560cb4280850509ba10141fc4341898616fc1dd828286532864004802d017a169419c84d70e790a7e961820d26c50a0e168833c84330c3c38d400982b20022017c02d06560cb401740658e5a04ba004c155001201942d5872d0ee501964b7853b0a8215142998025016e28641948219080a01943244219816e2864004833911d60bf43ad84a3029e4484418834080130024511402f89ea100a00fc30326d50026194802d001219c400f9239017e0554420802e841713bc302402f816e28644758a2b0986009e1808ed8803f002433880b7143200b42a0853b0a660cac196854502aa009400f84c3004e25d433a937912cd009e25180b714324b1c475401f805a0c2414140098d6a0ca429d80270b5e0554004918d06061f3410c896f016e286426180b714321d6c29d85410a8a14cc012802d06560cb41fe8403080a13bc28186a91062224c251802d210e082c3868a2a80131ad419482e3016e00b41829239039e02fc2d890830f9a0a7c42087330dbe007c16484ad0c0a002200fc02f003e15141249139079e17ec917429f82aa1ad405b8a190a76151435592ab0e46125c26185a909c6140c418883308e644848928535029e0a7c17c9381136116c60168329247202fc18282e3063e08640aa89130bd223422d7c155005a0ca421a896f016e286447584a30986138c17e814f224220c405b8a1911d6138c2f48503092e28aa2d5c4b50651157e270850e8ab728c43c689b08a1b1c8c8eb450b8e5a0f42244c4ef08d511fe80d88328893280c4fa86131341103e27084df14210ca62248159016e28641848329080a103a224c1590652101405b8a1902aa112418f82e508fd11261948405016e2864224847f8b52138c261807b285e16ba224c329080a02dc50c8723081f130c4638a2b09c2140c4198789081d11163e4919287f7138ca1a432982b200b419483fb065624dc99643fb82b20fec05b8a190a0a20cc3c488c7016e2864207d437127d0fee0ac80b70c9228621f5c7510ddd0f56162855a87630dc423f40b7805a145c05b40a3814640021b6d4010e1e139447242fb93e2026c4674103897e12f41d840d985f61dda023d05106da4162016c32d0652011c370802d080a03643b984d90b624cd206cc047020600b450c84f50c920cb4195840507f6)) (q (ReplayFast.packedGroup 6 0x197c33385fd0a6e322c48b848526fd197e2b4830505c20c7c37986d10bfa245c29b8c8a8c9307cc13385690de60894369873280eb08840ce821a8077105418282e1063e00ec03a81f31de501d6182803b082a0b048999131039e446c1e7825f009245040ac80748077105418282c122620b848a381cf0076084e88d81890092002203ad22f004241d201dc415060a073c17082c11d160c7c0f982670ad201d405780b10be605b41098ac30a3200ea03ac41503e6099c2b486370bb6023c18285fd00ea0404324815d02dd19260ae8c8515b110561609133060a44c40e782e1227207d40c38649082a037c83a464b8bf61cca324c2e1039e07d418282c1269215b45db9147065a48e403384348c4b01a4035821a85830b84160800104c10f5611e81030dc600041ea818d04c500860108017016901ce277835d00e5183e3fc814c873f133404d8faa84a30b4444b889b0f121e64128814283af075c1cf4605883245d22f5c40d0a09175631092388b9301dc38c45c789be01fa2d8c6a10d3601c22d7c4e31d1d16b6349864d03e216922d4c1cf0b5116ae0e791870b53086c8a2805f03e9033e06786108aaf0b442ab82828b4f448428345a589e21c522c4c72105d21c022c2c4ed09a61c6403b871a8ae718fc14b86c0887f132408e843e83e3186c30a807083db07b40f882c88abb1c0424e84a50e32451c0cd455b84ce20fc8b3455385d62f4492f91790be201c203bc59322f2174c03b406f8d2a1832029c5d30b2a01c201ac053006a01ba2a4c10f04de1ee43bf81308a87225c44d87890f32053c09dcf3b02760e02299c4e90a6514ee2678fab006e023c2ed83588a670c04890889312be1c3c05f86090c0512ae271918a892f18a436286ae87ff13d41d1861507fd122635792ff0d510026004855c88930024982443780124b6a20ac0091d8d103e004929c87d7002490b43e780121baa1b6c00924490ce600487ce865f002490a432d801242a2195c00911cd0ca60048f82835f00240d7428d8012403210ac009042909ce0048f7284e300247c3425980121d8a129c0091cb108960048f10842700246884211801232020f1c0091c910786004893a83630024536416d801205b20cdc009033504160048104833b002493f418d801206320bcc009123d05de004881682d70024a1e416180124f6a07ac009278d033600492ee8177002491340798012476203bc0090e8901c6004854880630024018405d89e21a4c38a4041898213841f5403980823dc401c804100020b0415986d304c62f4c3698058807300e42d08001038d00e601c80410dae3dc202cc00100b23cbc7a382571dc101668fe825504b23b9a02bcddf1a6a49146e9405196ce2ccc9228b62807301040008f3f1f0a0acc1608e67038e00e402c82631ff609549ba8bcb0f3a1fbc02880571f4a03341bc80bb1fb9015e0008f3f00ba2e840f181e100e101467338f850dca1b847b0805710d610dc7ff8ff700f2164c7e1805110bd016600081c71cce01640b08fdd01ea2ffa02cc0011e7e399c7c28fc302d6016403b8fa510563bd20b0c001038e399c15d82c102c202ec03c828682c300040e38e67257e01e47b081611ffd05ae03b80cc82c300040e381950b0903d61bc80771f4901e67b080011e7e00e47c286e305761b8416085991e3a0a1413886ab0d6a1b148328ffa80ef000437182b30dbe0b042b782610da619a2038ce9d04263fca02ec001058a0acc0fa821307a901461008622808339fc020805d00e2400c0288079000205e47a6405180023d3403890030082017473f807700a205e47ec407780e2409c8018f9900023d3473f8f7524461eac8b591e51e0d0146813807700a216749ca407780e2400c020805d1cfe00047a681791fb201dc0e392be80ef01747cc80011eea070c0ce4071808201c4a28902680e3002402080511f3200047a68e7f00721b9416084b100e21b5481193750f3a1fbc9118f7502d6164493281b880e33e64197804100ba000415982c1065a098c68b82751e5101767cc86b500ba0cac81386b9065a408a02ec6b51f32000437182b30dbe1b8416090030d7a513481186ab0a5a0ca2020ce7f01ea400c038816b00ba3f6430780011e9a3e6401c826d0082408c2b78fbb06f615a480a8f2900aa01da07ac05d1fb2014415d82c10de90176004807102d63e640008f4d0dca0b1437182b30582017480185910a92158c2b285612686408c41d901503ee09540f18c4a80bb3e640008f4d1cfe00e41ba85531e5201743ae916b04a605da038c2bb05820a12028c2bb05820144142805100023d3473f80390dca1b8c25582bb00ce069403581b103563b6c0a88fd90b9201c480183750af62ee43bc8af080e33e640008f4d05660b042b185652686408c41d8255179501467cc8e7f0dca1b8c25584b100a201ac7ec8f2900e2409c235827508ae2f846b381a910760dd42e48565200501c60358fd91cfe00047a686e30dc2166c35586cf0d6a05e4801405180a2409c038807980f23f62038cf751f32162403887b101e901c67ba858900a2409c7cc80011e9a39fc01c919d00e2408c9ba879d0fde03d69a88f2880e31b7c37086c90b8e4a5419584331f7641ac80140519f3200047a68e7f00723dd4028886b0f5645ac9ba90230f620a341398f2900ba01c40b08fd906ca) (q (ReplayFast.packedGroup 6 0x4a428f47ff861e16120bcc23d1ff205e49b547fd8616067c906821c8ff71fec872836f21e91fee1bd837521b11fe689088930dd11fde11e87a48fd71fac327d16f0da5157e265855e8b6734ec6a38e050c8a38a22a7c54f27350e3e2d9817b22361e841c781d30c9e01c21e2c3c50ad51fce18594108fdf13842718b7e8fd712fc2af450d86120b9426c850c882f105c33547d789d6105c84446cb8b1a1b2c2de46258c4a1f5a14dc62505351436312850c8ee318943b847738c4a1dca3bcc6250ef11e4631287908f3b18943ce42318c4a08c2029c62500a507c631281f08b6318942d840778c4a01da2a9c6250aa516b631285ac8b0b18942c241038c4a040a042c6250109029e31280a6805b189401640098c4a0022224c625089110de3128436881f189420743eb8c4a0faa1f3c62507cd0db6312836c8673189419c432f8c4a0cba196c62506590cae312832a86531894194428d8c4a0a3210ac625042909ce312827284e3189413842598c4a0962129c62504a5078631281e0836318940d8419b8c4a066a0bcc62502f105de312817682d718940b541618c4a058207ac62501e91f7e312884280f3189403c40718c4a01c2018c62500611f76965870087e350741f890fd06f6417a3edc4c1230a21623a3d27b276d190e18986428e23224c9e986c68e1305fc48045ab8342039410f4543836e37fa26ec4d90e0910a6085805b0e7d0f5602d807d0e8d0c76347824505110b2e21491a68567042c13a8130853704dc0b083c6819b054c066418d85ea13847f240cd861651140e7821b03561f6c02c80cd078e0b2417191870c121f5c2098201031a0a6c5778bf527c62fe475c8bf717f2273c5f7830109d223f447d80eb024e048c14486710e22225c44d87890f320e0479d895f00fa4bda14dc18d061651140e791870c121f5c20982b305364f8c61982f3063a056c612429ba7c60c2ca2281cf0436461c1ea81ab0fb6182420982cb05e609b475c9401079a226c91d87870fce1e6447b88f907023cec141895f00fa042c01e829b00b64be2165c1cf082630b2159c18d061651140e7821b230e0f542098afb039e104c575830b288a1f5c57e821b03561f6c8c3860927c62bfc17a923b0e1e273c2728af4831b0c2ca2281cf043606ac3ed8059019a0f1c16482cb230e0f543eb8413031a0acc57e8aeb0c7e0a5c35b82f527c62bfa159c30b288a073c10d81ab0fb6016406683c705920b2c8c383d50c121f5c20982f327c60acc26e8bd911ee23e4274870f1d720f34267889b0f0e221c0a08799070a042c4af805b0a851376179863f052e1ada159cbd718664564099418d861651140e7821b03561f6c02c80cd078e0b24171918707aa1f5c2098aef17ee2f2484693e317f103361859445039e086c0d587db00b2058409b82c905c607bc16580ab014a02bc047918707aa18243eb8413019a2be40cb828902a219c426e8c2b191e225c3848c2c819b2fcc0668c0f17ae13340a1878705e60c2c3729085052e30cc7ed8c2e819b06ac5e99245182610ac066405985660c2c37185ab011e1d3c8c381cf043606342ed944507aa1f5c209805906ae2f5a3edc30b055a090c12281610b551f5e18581cf043606ac36f82eb0fae058409b915e8faf0bac36f830b039e0f1c8dc85aa87ab0b9c1ea47d5852e16ea3e7c11d0aad0976166825c83db00040f646b385f21aca29ac4e10a691f0609a8f2c82c70ddc0b147b586164a623d9c0012675011617480448f6313649dc41e3856e078a037c72500dd14f62f98a68835f14f40d7425d85220972146c4ef05191eae1898e9e8f0b0ad4645436d861e0db200ec01d0f091e862b092e8858b038c0364271861e09c20f1c2c503c51e7620c8111263e04e409b8365014e00c41a291ec8f2313c48e581d70b611df61ce841912291de627885b10e311dce278877185ca0c2428645c9881a2ffa286c7230b9214323b6c505239a4eda3b4cbf3045a2eb23b1c3090e4e088a324c46f0c9116ee2dd85008eb7090c92345858e4216123a2c2eb0bf64ec23a0c6df14351bd618982c8820304040fa46ab8d565182374c6e912bd1bae11c91d48dcb13347d546d58992047414b85568da70b5c0db464389da1c6a31dc2d1099a0502295c6430c7614aa368cc8f0f291b3e211843e8d571f9c89088930d551b06263863d0d811b26260858385a60a5c2c187f48d8b45b49d946b79f9a0c62359c1291f4d1a1e16886868d57257c88b94008d0f138c26183191f561f9c3f6808f22421f940a78503017e101408446698982140232fc0bf0211192601c81108b9f24d414141cd8b9e0732312d3191219179639d9178895b1a9442042c185224952118c1b12381084e35085a482d305f40df40f9a05640a481780f920d104162f28a6e8077080418b81d900760f1c16083051d16073c17082bf147a05b418f826504c205ec80781050c4a05a4081923f04623fe420a8621057e04d4170821315fe2fac60f89610cf21e5461886b10e5a30ca20ac4ad096611aa109d23f026a084c57686770da62bea118c0031cee3ff47e883750af621e44278230842712b4259906f08d61054417821317d1105660e82138ca60cb201dc2c1060a073c170914722621054109830505c20c7c20a81f304ce1bcc0e78bb70ad20b04898803b09f61924745816d0162) (ReplayFast.packedGroup 6 0x4600380108e87001c3f046f1800e203a35cc00710191a2e003874a8d0b001c3a1464786b24f548cc401989d6005c00c88168c57131c32286f08bbf1c948c145d7845633d22d4c60920590d36202840b081a32647008deb1baa20041a64489976e1222294c40b1bd509ee13d80ef01fa4b4a292cf371065148611e86b088b7067c7314459848a07b2101c7950f2e1f0c3e98202888f0bac2c2421589ea085221ec71f24be085221dc4d922820e742fd84b90c563b3c8ba84470ade46ac00d8430842b1c64345821483ff04bc0ff9140884f4e048b6807e87070d842a940cb81962402131c18904c50dfe418866884ef0c0436e9121112609dc3bd433f85a643fc3c793f2864f133c3c388870f3e2282192c4cd06021b948d6934a8647001c31f805b227e3a24447810b02321d54098838125ce1dfa190c8970d8e004e338801e800f001c00981530b82210c46242a7811e3eaa117c22f1581004e00989c485471e1c418888707023cac281422f87ee065a003c00711d1004e003815511d1001e41584c3107e1b6c512822f08e6001a006c4f1084e135c36f86fd22f2198415582b10ef2175c38d40079056130c0068007054620fa006c82b09860a9c41f40079056130c271850110661e240a1883d0eae4c1c76c8383045e1164192871f1442001c4dd93f318a2267c7e48980800f20ac27184c3000e206c4e24007828e0cfc0af80eb138a20ac27184c30a0220cc40e8327064210ec35e8637087a20f43ab8837101608bc2298013001a001c19193f30262495c3b087c706fe11ec4cd87f712f90c9641584c30a0220f43ab8833103a0c941908327139a280421e843b132618dc174875f1366150423e8a2e88b30c94391815901de23321c1c22f08a620ac27184c3064620fc280883b054e0a8c41990251db24c1c3c48143028200340038f971cfa0acc07687810f8d0d26175812f069215ac2b786fe845f08bc1c18459090e282a22cc3831056130c41f82a309c61404419878902860a9c983883110463b6411783250a52001c19385250646116c95986710d0a21ec3b28487135a03bc14589110f8e06940d38e5b090a0d9a1c1c82b098620fc15184e30a0220cc3c48141103a20c4411822f0dce0c9429483270a4a0c8c1c1845b25661a1443991a5245211647ef8a0113fa177c4cf44599056130c29483210026001c1938521023e191c21d4383864a20ac2618323141e1e2c505871f07520f444128fd7070646a2117c82b09c6130c1908327045e20fc28082a3106620f440e875708b216a4403878b137e27cc9f9843b0d72268a403c82b098620fc15184e30a0220cc153883d0eae20744188823064e0c8c22d92b30ce2201c4dd899f18a20c3c9b58980900f20ac2618321064e201c433843b133225e435cc6370fed16a64158325139a209c50744599056138c35a822f098620fc2d485011062208c192832706461c8c507845b256619c422c45a99056130c19f8323104a4e347eb4459864a28044d98867003e264a117c82b09c6130c22c822f137e212440d422f88b210cc41584e309860c9c191845b276620fc4188833107a0a9c15188230f121d5c76c92b30282050c2d489990632314435c897701de08bc3328e728b53116441584c3107e0a9c15193b3107a1d5c419878902820c8c193883110464acc98381431db210cc02285a918a227122d4c08f0ce202fc15182a70026001c1918979023e0c648d286bb01de1d7414588f90f8e22b40d28e651cb646d4084445989ae20ac2718325098616a422d883f10b626cc22c8045132516a619285a888b30b5c22c88708b531dc4507445986060b9441584e3064a130c41f8501286a0a9c42d88311066252c76c8a0f0f1202fc0628459028625cc122808f0b5248e2438c82b064a130c41f885b02b2233242dc4d706421c8c42d844d1f710c9641584c3064e0c9436e84e1102901e626b80790df916b62d692a903e1207e1228ed28f1727cc4c1843d90563f7c08e878b103e10f2436c419216d21ae31b875e88b3139c19383231046424c22c4867864e10fa42fc4d70e021bf415685f50bde06c4118922b0655216e17287230e01215e168812909ce183a149c42d1c8100ae11c8293005521561a28272908b13d44224853880e140a427d3e50a0501de3898076909b1e544b04441a3f2110221ec321064e12f421e484b86aa11aa424c295052e268c0228982908b1cf438c4843845625b241fc327064a138c40a479d81b61e7241dc4671fad20e618a91de905f20cc334482b867e285a413ca01100f137c1908327097a01fc403881b10661ae4995481b864e0c94280881b10620a8c24d46c589821b143fa482586420c9c1928fb91029208631b914090370c9c19285bb054e2052409c4f50a191dc627a8770900f0c9c19192b322e2171a3cdc72123050cfe0ae89c5067e27a440388130d6a1464240879b025e08b449e422f80260034003811f234a08ba1d7c66522810446088879d01ae0eba40bc6032576105a409c48d14410cfe24589d7100e102419f434b86960d2400b93688f3728844fc879b1449204615c82b10b0920261898584887f190421f433f86420c9477484cd067d201e0ad88c490070b4ca304801873a176c58f479b86420c9c31e84c723f60e1222dc327064604a422d88270f36258228fc67905f2)))) (q (q (ReplayFast.packedGroup 6 0x4e2422f83630b8211f405883f70a6218d494485bd055a0af442a83e9071a07d4221817d07e23002005c47b09f64f940af847b084211f427781470016015439d873d008620e4175922f04a610bc089824708d60af435087130bbe404488a870503fa15c4038405588f6108423e8453213e43c4031908b20be042c0969257100a0d6c93a85750af60dbc87e91f321c1010e00b85c108fa11ec277873b0e7a0bac02187130d4a1a6c3509011222a46342ef80710e0a062c1f087df0386179c528404385d6170423d84ef158211ac30a861b093e10b403885df0e0a0f842b785e724822942005c5c1028e11ec210847d03b2114c1b1836508ce08bc39d909f220a002c845905f219242f402a82b323024c8c92487bf0efe0a2406e916b048600c4021817d0375216e261805722b6119242ac0b10f060f2485843f781620d8c2f983f70f05161e24f85f301621e0c767888d0b0d212622181f89087094c05447838742477a1fbc5f301620fa41fb83d90b0f14f41a3807087430aac99b4061826e405a005c0610b0e09e43c1800a81530e840548030907f110c9ea81fc9077074c0fd46f58dc2073c37a483785e64ed2408c811152a3c9240cc73d0c0e440c54a881883d3138c0f4482ba4c611aa076d07120ba03b484048278456340a412d1112365208e2058d9c8373092429c81b8903b0bd44188ea91079206e5598ab910b22a3a40ccae110232a6442c8ace8ff72b843228a988be717e42f9807087430e84018479b8cb64502397ce6d256e10b42354269830e09a22f3d42102c6179c86940478ff6011a1d0c0bb07411cae21686348e2f08ac673464782f6506a2ebc2cd2469157e12187408aa736846cb88591a3d14a6a1d8d62877b11ec21040fd8392039c097801915aa0ef429484b5098613ec07e93910a0620c48908b830b5e33d2294c019039204f21dec1550031072607380190e5e384c0e480e700322b5439184c302aa326470f8b83077a509a27fc671174a087a0e4c0e700321cb4391872f15aa0c6c27f81cf007605542948d3f1702386470a82d70f9207243c38d770da642d48978de88a5300ec0e7872d0e461cbc17285290aa617ec8a0912f2106104c9029309252e02122a9c4c3272203f4281883110661e242a99085166a1fac5b645539bda1b4c6a145299706387c6a08e1b22a235e227fc01901ce1cbc56a81551c262e0c261938519e9105e0568f9a869b05ec89c81f90de6391207ec5291c2502ce0cf9106803336bc27f8b8301fa157c07386df15aa006470f85531c3614cc3f381331a820ba42eb85411af2040c1a64019873a13ac26986df10221c848c184b9025e122c24080190c8e02cc926937700524b9420b4553891a157a1cfc1ad042103f638b855f01ce1b7c56a80fd0f36387c6f582f50aa6386c1cf834d052e0a541758d41020635e22a9c79b1c3e134c3958ee90f0e44840ab8b8312be02fc60c834d0aa6187c856471789fe2d5c07e8ad50abe039c38b834c8f83008c1b347179b320bac0e788091b6a306438b90b51ab64cf42f486c7017e225c3c486d31a4605ec133911b04c2198c32982b500e91c5e60c82eb101236d4269872b27ee154c691861f0346087c05f895f0b871e543c486d289ff055c2af419ba4be066a1dcc4bf066613fc2e183b887a7066c38b430d847a1f0497d830d10320f4a2afc55f1c25205e27a8315026a1b7c21d91a7016210ac139455f95aa36bc2af85c1102d202e12c82208abf130c2af4801891e10823cbc1310ec3495c00a467d8e3e0e0a2efc5f70be201c229dc65b12550ef6180936e81cf039c70e4125926a1502073cad501ce04940ae834d90363262092c0e702ba03f40738ad51832055c0928daf1c362e0c267834d1c3e094485a93d11af10d36179834d0c4214ec84182951af10d361798ad5039e37ac04d839f06ae0a5c2ed91431ce23502092c157183208046d782d3140e2e0c26785df1c3e42d41288d790d8e5004755867d0d0235b479285cb0aaa1d8207ec81715a9039e70980e715aa03f41de87971002049470d834d0c7a202a400d1e1170603bc70f479782aa039a1deccf50452326207ece1301ce2b543cb803b05c620041de80fd1a82386c7f883808f2f039c56a81550f2d03be27184c106024dbc1c080fd01de4d52073c0e702bd1d2e1698eaf28c1157e13d8b8286230a04318910c831b3d048b7855e81cf2b5440b8311103632640e78daf1c26306440e8e3501ce387c110855f0c12187c30c8deb031a1d2c6a0481d85a620cc41e8f370eae0ab41738eed1a8235e47578f76903708b46d7481799ea08ac6d7480f8986203616b81428a1f16bc890883109c612fc287480b9cf63262403c6e109f2469c215831510a91fd62fc8666824b2b540aa812509c62e0a092c4c11706140c41982df1c3650c43c491250dda109c3fa89330c6e313c2be8c6105f205d409081250276500a1decf3707791bc634586f0900312d40aa8727170641bc70f478b85fe13043c547e18f1229ea3e3c40d286105e61738135047a0c3475881788f2f130467a938517051e2e0628ed88f033a3c3bcd2b9286d1d9616e84268eb3138c3ac85ae8ec3184443087428e970c4409a81cf05ce2edc8a9807088531b8c8dc4007800e10a21eac00707a914ae003852a8277001c09d4015800e005239fc0070e7d) (q (ReplayFast.packedGroup 6 0x13bc1ce8733228213642fd816900c22c1ca1c80a9034a0b120f5c76b03d60af45d34029837601cc0dd8029080a002c18d847d05c6021c2778f6f09264a2c2cb91df08d610b42f98347011e0a64391914102d2490c336429988fa4a2c28288330f1213bc235842d001613ec39984c303e205443d082990eb20e044068cba85330e044068b3c84ab0af40e982890d3e01c20ddc47b0a3600a623e84fb005211ec07c80b1037607ac12a41bd851606f414442558e66450426c85fb22524c3a0f5c4f11df61dac24981bd8486069405441bb88fa11ec043883882d305ec20b415189e20c6c17181c7038a245c0bf8869079606a420a83dc810f46042cf403385160a240de93a88053002c07c802904da023c261847b02aa0c6c23e82e3062e076427d93e50a0a20cc41a87890ea6021c0a885a103d61ccc22f86710d3e1a9c36585df0a9605fc91881bb006647ac3d187d90f4205a435f86c304aa0a6222fc28b051216448e382bd048a177c0fb41eb89e21a9441541518f1203e4047939f00720c6c1719241038e245c2f3922d02fe07cc0f584291e72117c0a8888b0e09117e3c48380810f002c07c802908f60c6c23e82e308ce167c1b18289057a021c2de91c727b1021e00580f900520c6c2338289048a11ec00f845f08c64f9428288330f1220c4449808f0072130c0aa84fb2482071c043817f0e460a34304880d0b864d8ca0082ff163105a640684da805311ec005847d09f6008401c831b102214e41b188430b1a162c2c88415016e05a40df93d70e6602d40f5874100520922421c31b05c649040e38917245a02d40f5802924d120e627783fd24c64a2c235481b86ba222a40cd1410e6520468c682c48b3f3d44162c1c5058a06fa249c1c5037e159c99f40bb81760212012c46b085a124c1648eb1237607042cf817f0049136e65c8759167510be21780bb0591021e26d80b5245a021a123d161048e07da1eec3dd08d5170e6fc8d4f172e341c2e185ae8d2715a4349474f8dc617cc3a744b389660f72230c5f308c1201603381c48ff7073c17193bf22c11fd65b780708fbf22845ca478382aa002a3b3d1210e5f20c4442472b89860c1c59680d91635052627187590292140c3bb883319e2493c65e46cd83f207d42f982bd0e550c1e26183070d9a13841098b388d9b2cfc9228b9c8d2743340fc45ad82f6391489c41b3a30206cc9e494072149161ea2386228af707ec2b681f48ae710a42f944b1865a10d2164c4b109260b222b8c6cd08d50f7621684931d6201c21c1c40b19cd0c1e3f78503106244842d78b788427130c1ee404384460ad402e86930085037630d82128087497c2d68382801711cc23e8307008613ec0af80dd001515be27d8ec08a9f4fe444d430788fa13ec183804288c30b9c89a43f780c209621f8c2ef05e229e206ec12f150613cc17380dd23be0ad4397826106ca061c421430782be1cf439d8307150609cc0c38e87015a198c19486f31ad616c456043cb8e260f2a1f4c22b17850f9617a82ef169d038e24c807e81bb037407182e7150600c40c380b11d0e098449482410bf61fd21f0c4d9086d0f2e29e85b087930cac3c843c58e7e1d9a13dc4c304f50f0e6d58fdf1a510e366a98fdf1c210d6e6a88fdf1c1d0d1e76881f8858b159c2de42b3845633b2123c049245d015654a8054845f102c3ac4217906620f43ab874a82a337343698d328227044c569404388e6010a031c8271b7d01563fd8ace808711ec27d815f00c611f402184c30b82015409781510fd22a5c56d8a85156a0bc49da41518f12449440d881115a23f7c54d4055828e010c23e806309f64f9421080550a0a0d8c419912521162b145668819069243841f8843907c2440a096d24515c1018e27d815f09f611f439e803909de04b40238062825b11f427d873b0e7a010c9f284210a0a20cc3c48151042e1a94096421785d613bc560822f0c3611ac24f842d03e2177c382937f0ade179a0a8cabf1fbe2a42096c833107a1e243ab812d02a207f67ef8a8e82a33f7c54c8541151904b65598acf0a822a92089ca9d248a2b92027ca97159a491456e404389f6010c0af404781620e7417585fb228213648b18f0b068e07f433682c323cd010e23e800b09f611ec01c804f00c604bc30384c30086170409a839d09de05443388461025a12e408983cb07920f0c0c5885b008e163483685bc8317085c05e41138cd6424488190c92116417c87882530b26153c08990fd048647cc698836f21c1054609784c309de11ac1f2842f04a609cc4218f6f0cd60bb41628609248610148d587770b2e16f4023805680c70e74277873d060e13640308272809f11ec23e80630ce204d401c84ef00160e7423084b909b213ec39e80b1008617040a883c907861e0c02783ed02fa02f42e2804710b505460588fc0825b10346ed8dd91a5e15cc6c8406389f611f400584ef008611ac21685872872450439e849f016211ec031812d009e05f42e2838d008e3762096c443078a07e2031c52d073a0f6c1eb9091033a110c2c5806303861722021c5c1026a002c1ce847b007211f427784fb06ca117c2339389045e136439d86070086210c30384fb045e1cec08982b5048605448c083e900c6103402b8d3106823642031d103219242f4882908b108e417a021c47b08ce08bc1ce81350072) (ReplayFast.packedGroup 6 0x16348a08415244101ce01980730066002c27d80df01fe0b8c18181a701621a642398168816306f4058817d038e4dfc36640ff81be00cc27d80ff027a1b5c2c8937f103104f607f80df230200cc27d81c7122e05fc09e90130e6645047c7847307bd04f6005831b05c646042778f6f0b2e12cc2b840ff80160c6c06f9181006600943b184f10e4621a40a881a90b7a1e84239804e817713c405d40df806613bc0e280df06c6162c7b740df838a1b5c16240bb838a1d8c0dd403380160b8c27d878301be0c0c01980ff027a069c03391bb1ebe48f4044802f0af610a40ce85df017611e4399413d837e0714903817f0b6a04f43998fa3029103fe3c1803300160b8c06f830309f600e407f81a700ce46ec7af923d011200bc2bd8429050206742ef80b708fa1cca07fc0df037e07140bf80fe827b13bc77d869d03e100ce23d84fb0842037c09e81a700160b8c0da937f00664abc2db856124861ccc858870480670b8c18187630d4a16f42b08032836b00e49f284fb0842037c09e81a5034e002c17183030f0600940e3891702fe00bc12a80f705020a3419c86092706130c2818473106220cc56688930f1205d4a008fdf153905d67ef8a36827b037c0df81c502fe04f407f414982921a7c03885df107505268839259053104f60e285b5037e05fc1c9835d09de206c7719263263e161c389869d067103fe365828a81bf1e0c00582e301be49f407f806723763d7c91e8089231a00bc89c853904920c6c0f640ff838a11ec3c180df09f6108436b83ca81bf11ec27d842109de03fc8c0931f1116498c1fe944701be3e3a07fc1c50dae124c0fa40578b22177a012c00b00ae009425a405788f61e0c07f847308fa015c012812f0b92130c2828833224a2be4614875907d9015e23d80ff001600941ce82e3063e13bc15b815500ae04f40bd9139036a3e4a09ec0ff004a002c02b839d05c60c7c15c84ef057640fc18482ed02aa04f405f9213025e11f40a48405010e3d6a0a4c4c303d20c1c1aa40578c1203fc0058025025e0e74171831f057213bc15d903f09860c2417682b502aa484c23e92892486199c0a48883081a4d8c02b413d81fe01cc1ce84ef00160b8c012921308fa04f40438402827b1e0c07f800b004a04f41719213025e11f4239831f056a0bb407484050293130c304877724864a2433388830e561d640f4814902ea333a1aac50503d220c45948b2d27262c6a0fac421010e0ff207fc00b02aa009407f8fa308f613ec21081f485931d649d384aa83eb4f946cd41b98ba6162c3114089811248f40fa40ff804a13ec1de80e881ef0c0c21440e99be203fc07b9030816b030c060868a804b13ec005847d004a02d4054803b060a0b8c07481a1886a14f40e784ef01f244bc3998efb0f5503e60e79153174e068c3fa825881d313ec005847d004a02d4054803b039e0b8c07487330dbe13648978ba701e713bc1f983f681d3188401240a9a472120c2cb874f0076073c27785d5073a11cc399804709b244bc03081a1015102d60058025060a073c23e82e309f6131405a8429011603a412385df095a1cca074c025001602d40e784130906022c26282e3060a10a401d815508fa13ec2ea87330dbe177c140914d157a11cc23d851b27ca141407980e9273220c41f184db04262f5206fc4f10e2611aa05ac00b004a02d412380df098a0c140e7847d09f61ccc36f87410dee0366171803b039e0c1416484ef06aa12e41f9843501b248bc00d925b1095036607284ef00760c140e782e303ea06e412c87fb16de068c9a940b58016009418281cf098a13ec23e80df0e661d0491c84830b2e0b8c01d82c901b20ef405a40d989de1b7c37b85df097218c41f7846a816b00940058305039e1314171803b059213ec23e80df0e6613bc07c802120ea48e430c87410906165c304815503ee1c2402487b300e202d43168631074a1c1422f84bb10364f9407980e90a0a20c4419878907c60d6c3e480d887c71aec35e910081b31414419878906b603645a540f98dbe48e48b086f709720f8c07c40df801600942a584c505c61bd4278803b039e210431080df24b611ec00d851b016a15ec23391150b61152e00585d50049022e0d6808a8373006c0be81b8848f073c171824689b72dec3e48e0e898b000c3d784638bb62ed222fc6df09ae46fa20bd2b7003d0ede37083b687db2f149608bbc8533177c0fd40bb89e23bea012c47b004a1724012800b02aa130c05d40f3a0f603cc82140e9a0b603cc83f40bb95f21d645e1408b8d4e0a2a012c473004900a62f980ba804b00a4005831b08fa0b8c27d808b02aa11ec01280e9048b3d7c91e85fb048a1cca012c0870796009420a84c506860a64402402587960fb4043803909de00941ee8067058a4f5c7b1943910310f7693e8811247a022429c913924d1009627781c5122e0d0c012408b88f600a4005831b08fa0b8c27d81551f461ebc7d1842107960914399808b01d3019c40292090589022e01c80e901123d7c04584290af61bdc9c48f5b033a124a122c4ef1df61dac30a82bd048a15ec1b643cb89de021c1e58067100a124c65982c48797021c40892530b2e124a1a3c0ad22710a662c682c4805311cc01441eb802e05f440881c70b2206fa0ddcf63058900a60dd8073005206ec005847d05c613ec0b4c1eb0072))) (q (ReplayFast.packedGroup 6 0x351414b8fdf22764cca01ac035092e054c23185c91c4e066e92f82eb06c2091433e82b50336474c16586fe8337127c2f885df0df6066c31a45c99c26054c7118b8b1af61acc13f8e0310523512231ce13193a2e2c2318d7a8a5f32741138cfa892f00d424b8ea51c4d125e01a8e13069a0bac7118e2704e214b42978f7f081e351406c8e02869b327471391830b9100d601a871f1c4d00d60a98035069a125c5ac8db91b5a357413f8d251f3e2fc224bc0351c46384c0a98b8b024e35ea1a6c153069a2d646388dad1aba118e9508862869b1cec0a9834d0ba6210431080db062631f43728d131cd20ba4a0c822103460af424b8264869b118c1a680a1193d118e0508c70869b02845878c9718c6049e14a8052806b118c01a8e230e7636dc61093e302a6049c168855f0f121fa41a682971a890d36a30831905e22c92093c43d047a074c77f40358e76118c01a8db681b3108c21f403582a6384c71193e3013e0b442f080951842054c5c584e714260bc4168808f05d60764187834d1a8a0a5ca3081af0fce1fa4093812322421e243428a4d1fbe1d743de8e03006a515410284d71ca2411c3bd807701b1178604780eb19fa25a45928cf30bc20a5c65a834d1781178627382f328c206bc3f3812322420f5452640a98152047a0b3c16502ce1dea231c73b0ba6118c61045d3993a172667d82271b6d170e31f82d90e8d16d60c380308b431edc00a44a985ea12a49e0458585d2161213ec633100501ee27482f30cee0a542f493ed017e226444e821f0fa61d5c0ca807b04f90d1e0bd83468abb1fe43c3452b899a0bd4372809f012a0a0c2ab87e72242224c12ecf430ab9020616982010522175c35587e7032a448413b825d12be020434087490a55167e05f8f568b2f3a640994587899a0bc414b855902661b942ab87e7013e025489088930ab915c614880528abf13349a5455da32a257c363810b019219dc3cb41258cee04921afc32d06bd097e12f8abc8a97073c185855e85db0b9c0bd82ec8277042c09d451b8c7e0a5c0da44ff8e4a505a279c2ef02a1136e1c18a7e898b13046b6436d8ca219841b644118dba0bfc9d687e30cf619fc20844b3a30632da255c22b15b9124e1138b1089070c3c23f404f809e246223fc2eb08fd0126024816c88ff08f4758843c88f32e5471a8d0488bf08f422f446b8612116c71b446381b6067ca0c4185830a0caa0ddc2e70dc21c7c32d83d124be17c40dd443d847a0c3c21e445fa24a330222cc17b05ce0c3c11e81351d6206240d88ac1104a065a21ec88302d61a8c0d391b2885f17dc37985f107ce1056993836c872707541c942af857a0abc13244118f6e1ae21fac1cf0f690fce89282d30dde176c9be43ed90c629921f2c19f09fe4a121f1c4fb0a8d077619382d31d5609dc0ee88a083c30784163810282eb05d49f943df8e5a0fd21eecac9284e321a191d13f110e44848ca832312bd0f2e23f8504877b10b476943a5a75e046408a83d487270c2c90e435d81a20d6e06a803086ab0aac79b43439d8a0a8a19cc0db0c490a8e16f84bf05450c762058a84863737447ef8d32860f0d7414c42ed9e361a4c2d642cb8c9a01c215dc4071bb90a6644984ef27561b1c2578ff4851b218c537428188162b7a12ac09b082100160028ada80a70be442b404f80a603ac0274029a51200a20cdc71f0335092609a880681670c2c059424785ce4f9a122c4f5087907d637182ca83db0bcc1f240fd801603f20f5c68f103d06f60e7841283771c7c2ae41b585a21ada0d7c2f30c1d06a612c81ae82070b9c08141a185e20bbc661419d85e20bd41798b2c82ff0bc41798b2682eb1e3c3c641698ff220c20a8c4c305a216ea0a4c4e310fd04f6174816b0e0103fe4318c7881e744ac31383811142027c04a85dd0bc21bc206cc237051102a68be801480871c7c021408982c244e2029ccdb045231ca027c8a9008f08b46214029a486014a012d3590285002e00582e300520c1418f800b0052022404580d90e9e00ec0e784fb09de12b423980250e6602a426c912f008e03cc8414025801600a4239802500761cb402740d9811203642398029001600940aa9383098600ec23d884f106220cc3c48adf210a037e0ba8a4081b300a425680898112037c00580290076073c17184fb09de0e7423e87330c9602a436f84d9225e039403080848113002c06f80290076055427d847d0e6603642398025098603fc04440d98dbe0c140e782470bb61bdc00180d90e8103fe0148025001648e4304841d00e5037e0058763005200ec27d80df01521d8c18282e30c42068206fc00b00521c8c27d84f10076073c17191430c422104123869b0bb6000c37a82490e1611ec2bd84210bfa119c88a40bb8006118c1e340b1906600ce892803281132b8c5698a9d00562ab2043c2df084d01ce522943b147100a6014802514b100ce9de87e0805311f400580290f9a0c2401284c305c6484c5538adf28762b6a014c47b00e600cc00584fb010e055401482e30112019c12240898b3e02c2014c2e3060600a49588067034e3d7c91e80890be60f1c22c40298d324024145831d057a090c03381a7174e00a2043c03900e600cc00582e309f60c6c23e808703d602c40338343102242bc2c883dd122e13cc217846a81630c6c01c80bb037e0714162873302f6) (q (ReplayFast.packedGroup 6 0x32f427c86df026a130c168852310661e240db934b1962023c21d43e187e60f840238cb914ee08b461a80fd0cea130c28e43db87e61052056c3f3086e011e1f98a8507e60f84056804701fa209c005813509ee0f6c18a86df0986148c419883d0f121d5c774934b0a82023c21d8cc308fe2eea1edc31709f60c9426193b3106220cc44987890a6a3ba4675432589b217ec19240ad87e60f8423883db01fa0b9c09a845f062a0c5c27d873d017a186c422800b0912148c41982bd05ce1ac4056817b1789117e24b80fd05ce148c4188833107a224c3ab85350a8234345e38ccf02f6117a24bc22d188a4f2c623447187c2340c1f9c22b07e62a5a231c6790d810fce11583f307c20f6c18b800b0032137c26181350a0220c441e88930eae2b6c29a8a5915be150418a847f154d117633a846487e712ac26188a901fa4ecc1f9883287c30f841ed80fd08c611c453b879b02f206ec2618a7f07e229e4545831d08b911c61f083db08c62a5c0bc81bb09860bc407e8aa715be1a0c232446387b603f41f0822b196e1e6c0bc81bb0706130c9d18cc91a0e1176341844e87c30f8420ac415196d10de1168a76882b105417380fd1a0a00cc216c8330a4510560238a8487c30f841158a9687c30f6c07e82e704562b7452c817b1e3e2b3405885c687b70c5c02741bb862a06ea1ebce9307990a6e26786db064e00dc90f8faa80cf019c1fe42319efe05ec17591790dfe0f3c25b849d094a194c758871b0e32164c03840d58dbe189489980d5053506960d28160801b08c41e4815900190f4e0039356879302bc2fd84d90c09043e087830109d24edc38681310ce61ee43bf43b7912e1e5437443b581a25102121c24327850e3e26487ce846308c40ac8db686db2e7c29f860084cb1a5c8914263883e0422118c36d04c635ec1188e271e8a384c132829508fa388a132cc9d0462098c6bd8e271e8a384c2398e0309920bd41678f771f561f9c0ed827684c714bc1318c20846314bc13282ed1bdd01e603c885f0bde17d4328832b04610db60a98b8a868b0d141eb432585d24f142f24029873a00a203bc23d0f4a0ba4189866300ed01e64c7885f00f2198430e823082370e3c13886f906490186085811b07a900a603084ef08321df4335802906ca0db2149c3b50bde17d41e485b10ca60a4a1dac4d926ca263c1f086630c3a1e42194c1170f2d013617484f109b21b7c1ce841903ae018406980d7014e00c48ba83d70b0217bc02683290b62169438e86f32661075e27884d90dbe0e7420c90b70cd601841ff8365014e0f6c2c081f10b6210b457483b680ef194c03b832b2366075c0d6816a80ef136403b81d703610bb627a80db05d90cbe189871f21660ed419782ad07a60cac0eb807087a71c7c32691d0876b14dc30e83d2871f17bc2fa81b086db029c8ba433f8e0245e42b48270864b1ec41b6841485db18844364265862e0e9c006414b88ba45a40a54257856a0af41208074848b054c59b40818dba224c3bd86c70ce61522006cdef001a36da03dc0d7006100360a98b8b001a01ec122825703b2073c5098e2518420b4c26590b51af60c94755808f0dde44ac89c85dd01023512021c2470085095e712835319390916006870700f61ce42e98245184213347128cfb0e9a15747928d6d07023cec31b85db076a023c7de848f03f235148cf82572189091661084e9099a38947118583067e35141c38d7a80f736dc6108153001a091417683f5171635ec168807b071e351414886eb04c901ee274807b1c450e3e32d8fbc86c30f540a74195832a4f5a176c2f502a632745c580a109d213349ce87872242053c05f91c3064a35ea03dc07b052a16a2131d20d0f6909160a9800d048a174c5c58cfb04c635ec7a2826588fa384a131c53b1a8a15747ef84871c0509160a985d314262e2c67d8e230a56161c14a8d451af6089617593e082db0bac0e781f7228a0c4c3708e8b031205b430e8617044a129421b419b8e3e066a0f5c23d05d61a8c0d8816b04c5074e26b870506da06160e985d8806b1c7c01a40b3871e245a044c695252e4a140cf9205037e02cc3f980d1030a00c2021c1cf0085017675886a302d5014e17581bb0cb60ad413240438c8e022201ad0050d2a19bc253849d0c3a185c0f580710cae4a4c37e400d9b6e054c00680351c4e13340a993e300862e2c0bf8cfb1c4a0d846bd82ed1c26118c711822300ba014c15a82451a89118e14a92d708e6380a176ce250db60b444b081290f2a1e242af808f18420bb46a282390522080a1b0ce251d4a09c471185831a8a0d36173823d1ff10916799865d03e1010e0a9873d171638940218e1300a6351479a8c2080a749142384043808635ec4b080530da20a44610817b1a89010e2438e03248a15dc6a24035806a36ec1a98c70806b0cdc2e98e270a8e460c26687390ba6297c6bd803506a6389201acca1161e325c6b6879312c100366db8035048a0d3471384ef00860d8406e800d1c06388c6bd802b1a8a3dfc19487150d3616c42ef91d28653185419481f10b620a4a006c2eb001a17c420743618086388c6bd85410fd21e242398e031fbe35147cf8c2083a307449f8434d806a09141a68e271af6054c63e871f193a388c14a87ac85973bbc01842459b6e09148ed8e26848b11f40a9873b08e63f247118b8b1c06) (ReplayFast.packedGroup 6 0x2c5ca84731622290c09dce7b172618f45bc40b189c2290ca1a8b10815b0b7c056405394ca1d94559403385ce02c2014c02904e6011c09d80191b5e2e0c17884e3058e37ac25f80531c3a1b6c169822719320b9c15191210ff200cc0a785071c3e1fa4102857726661dec1378d7880a7196c16882271932014c70f855d0286306404785ac858f089c64c80af068e306209dc47d0051015e2708b96809b130425e8b7c805309cc02684e305fa00a46d78e1b140e130c16880570276387202bc4c305fa0a7c1138e1f1832015c64c402984e6013401482c705fa138c26182d102a24b0c9838501053e081406380c9106620f43c4934b223200f408581d7052a09bc71786db0fc50b1e13984e31b8236fc16f842705be13044e182fd015b138c98380ad1db1044632482c7022100a6026827300520bf427184c325864c1c28080c7019220cc3c4822702a24d2c88c829f007a042c0eb8295194a30a402b8e3083af04c43bf868513523f245144029809a09cc20884c305fa138c76c8501017e20c44198789005236744318c7303ae1fe46e141d780ae2fca014c4ef0dbe13640eb8028809b011c5c1804704e6104427d804d0e7a2d6c1788b93172a130c9e58b9723b62d2414a854125ae1ea47d587ed16f21f9404785db0a0a0ecc5b884d50c090136023827308220ba4239830d05922e4c5bc84bd009a2dc418e8b97282650ec28e8833169219c43c48af9047a0a249a5817b056e494218ecb931f922d242a087ed0fca1414203847b16c9013627d804c861b011c5ad404d809a0c92164c49316b50a0603f8da684e7069c65b426989c6018403f41dfa87646544af805b0141069e0038047034e0c340ac8b271a0e09a40ef82e101fa09cc290832084e73d14664426983be130c1348b2702b203f418084fb1e8a3b649b18465017e1824338801f199a0f7c05e8801216109a62618b2d1a1a02f423e8ceb02b233e42d182811516333c09482c88463056407e41df84622c9c0ac82e103be310a12ac31d09b508c60ac823104d22c9c271827328620e0c05e8d04846305645938a851a0a130c271872d0a160f7c32d80bd0bb6127425080b9070650c42818c47187a20c49f482550ce208c483993ab0db20e2461d42159d360852186c1a704a6001a139ca891afa2a02134cc451afa30fa129c7270a29069e0d38253044a09a402381a704a62cb427081ba84d3001c0d38047164e336c2bb8cc905e6130423e930d19e906ee17381ba84a7001c2438007034e336c2608ced08fa33d42e388330f124494262879f1885018626182f309c620c441991210f120182123c3c508490186283814f00c244620d3c047000e2c9c0d38d0480c301849a54231880e0ee20d3ccdb034e11f467a41a789860bcc2d1930702523322003c1a702b2001c0d3823101fa13049d9883305c200ca0efc2dd09c6130436d8501286a20cc3c491250d62050c3778237047a077c53c82f90f8508c60238b2709c6310ca1a8a84834f069c681422585ce138c0ddc4c1016214020d3c047000e2c9c27184c112d6336c17982d302770dfc21391210a0e053c056c0130f1220ba009c05b02760502003c047000e2c9c68281a7067605640568cf71a163d14261830108ca004c66540ad8676069c27184c30a0220c444980ad01fa4edc68340ad89c6130c2808831224202b40dd84e3146a50d46208961186d069e19d8d0308e6056426184e30a0220cc3c488312242114c00580ad060250ec232895f232a19c402d801f198a25440508c3682f3138c89091730a0e053c7d58557024205e2054c03d0151028616d939d0126050401e8328800f011c0038b271a0a13ec0d38cdb1a0633d4261812705a2148c9618cc9106602fc02287891786050c0478109044a1244621841f0142339a0d3ccdb04f62a12003c047164e3414118847309c6069c9a28501106220cc890878912d6336c6738d0705e64b0c283863b0abe027c04a936310c6001c3dd9454834f13ec118873b08e60ba427184d90e061c042f7816b1a0633b46838885097a50ec4188cc90e22069c5e1423188e6091c9a28fc909c6140441e875719b6340c2a08cc880af3e7c7de93d7122e08c43298056848f0134005804e83770c0c2514179807a0f52056ca8b286a311a023c0ad008e055466d40bd89b20f7a056c0ad008e055469340ad82a6055421b804702f206ec21d84fb048e1ad40568bf31f3e20a2056c0ad05ce3b2c18a88450e7a2e7c05e819703e2094c120865504d102b617380ac848f130c22f8dbe837710ec0dd83150dc204d427d830d04e610ec0dd8019062a395426193b3106a1d4c6af8679048e2fca186c6b50e7a0c5409a82e70d6a211405e861b09120af495b427388fe0c32123c17b048e099c1398637281a449a0ddcdbf03764d0422fc43b0032137c280883303763acc6e044599066171a21dc00b086f0554027417982a605e220ac6131abd05e6023817902aa370c26182ff1b7e1174208c0fd009d05e60aa80471b86013c005801902f2130c6af868327590fce892878905be0e04377808f0bb6156a1f0c2e70a410f6e2059430821b0bfc36e81cb05b6130c2919363275a01044188833107a182c34185e30ef61e2419a8411021a0502023c153008d06de14a8462815b1164428404787e6011c53b80ad186a03f41ed800b07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x15b40bb41e3810e0fb455b829300ee2b543598a9e810f1c8c1dc4011810e00441cf41a9822e1132061c5b712b9004606180110986080412581a9039b0bcc16f86db09c61404961930710661e2419a8061002506a6043801114de056463940c3994e021e04384c30b8206a40e680c3106616fc5cb41cd8b82021c0d48011148617041a982ed16e106a604385c1172904ee2718501106620c49838ed9066a1dec02d85a082431b7419a40878242130c0088add1c160564271850110661e249ce809d26ce20c48908201022e04ec0e68087035107362718501107a1d5c96180bf1c5e30ac2a091c31b0904ee271850110661e249ce82db106204ec0ed8e33210a09dc6c241a99b922724226413b89c61404418912108fa38742bb89611b09048626184e30a0220cc061d12505ba1bbc3c4879e816b0bb45b6409780264652043c15906890046186813b09c6130c2808833106203ac13d81e50022039c043823d012e0c2c1e68c78812f08f41708305012314841e68cae810f138c280883122422584632401183ca04ec18684e309861404418912101d6021c35a85c10402114c79981a9057e0b841828011195e10744af82990c1202fc1b18221057a3fe40f1401189c6140441991250f1220c489086db2256228416f83810d62155404b8091046e02d46358c5f060211949b1895f232a18e40618010816b138c280883310620be49838ed9066a1dec09080b50399079609d827b061a138c261850110624484075808709f60794073896123c2297c62d430d87f604ea15fc0eb237907963b183e2827703ac09d41a98d324d3209dc0870b8215bc1cf943509c247845cb40878276138ca1a8086831f067c7bd4087898604ec2718501106644943c48831112644840c7830505c2007418680e71506021c65582df0d620e0489586ef057a090404786370bb609ac1338f030352060c0384087898604ec27185011066449400e81e5010e05cca1d82bf064907960c7813b0986138c28088312242224c4199125061a039c541801d060a0b840f282f91db202fc31085ab2362510415e82ca8707138c28088330db60b7c213833501590c36271801d05c225840f2808702e64edc63341e588d60afc6c2413b8b822c4409d8b94831f130c18684e30a0220cc892818f045a07941c1418f8986138c2808833224a09ec0c78382861b170422884e1092a0d141868b9c892b0d1458b4451898614044198789224a114424a943516251256a1a92c1162911465be895b161511368ca83d512bd0fe6a1b87872242386c4b08d8287e7449471c83f287bb11cc073439f8b822c421c9cc5b18ea4f4463c4383a86a31da15fcc5f2582319a0f2d435031f31bc9608c74816f0be4094851f092a4c1a017c32b06261b84017839f043d007605b83930b8213ec0af8305031e11cc41483832312199426b8691089a4e440e48267055e114415f82410ada129c257832d003a466c1fc84050a0a20c444983dd098607921cdca43276e2b7a0f2d43508ad063e1c985c103ca4e64252807f106220cc4498789031e0e6ca1a8bb30f1a2e8a0c7c4a3175d00761748785031e42ac00e41e589f617040af81e5016f170427d886f0ade0c1405b8733063d02de2e08393016e11cc25b40b78b8215bc27d886f098a02dc26d86210f09136e95b8840898b17041c984b781ce130c26f85011062448457c896117c9129652a943517510e4e2e084fb047a4fbc185886f094a4d3209cc1390725129692381ad0ebe21447fc8629000200bc108444d889a3c82029cab700a62ae2251d43714b512866ba86131c21125e6d186131aad03fe07f8da28927184c29a8aa888ab12f42e3842320f10fb61f68ab0873729743c68a4e81071404418912110660c049b1846512be465419a85cb0afe19ec22a8743102a020c1cd44899492509c58b447f89be4e44176801888e336bc7a28dc288c7104462d445f834601c209fc4c3286604fa22bcca918ca50ec652443b972e2d24a1d8b92816f187435080b6886f19d45f543f789de0e741fb44259dee20ca1e8c71f07a1107e88590f508ae4282208c2db09860502200d09f08ae43c210ec2bd04820cac10e43dd949e184c52e43c5835a499a1dcc2e11c6d0ece0e782e724150d1627d852681a7166c93340a789aa0e7406b80d3014e0d1401843898dc213d420043838e4620a2118c029046209cc014822f193208a40ac8ad4864b32aca1d8c68810f32bc0438cac858f50cc431422f84e60c94014822f058d0a368928148845f08bc0ac800a845f056425f822f051a1e240a44105874e04143c4912510c622845394325805209cc02381590016290c18ec2291621021e0438c94858f00a40ac82c704e60c74261800b064a2b22194c01302990c962718e8f0f2a1e241ee431d84e600a41638383065211cc23e831d159a38343c58e0a863b130c192831c865300a41638273070602f423984c30016138c194800b05fa138c9c28adb14de2b7c03f81cb05b61b74a1d8ed9260e20c43bd80c91126043a1c1c00b09c609cc3b184f10a1a11cc261831d064a0ca6566878119210c9616f84e30ece109c2d78ada863b4e1456e42c7805209cc02382c702b2002c3b180b1172d0b1e0ac82c6861b39eca1a84e10fde18f45cd42c7858e002c05842c780160b1c51f822916110b1e5cb84f10a1a) (q (ReplayFast.packedGroup 6 0x740c7c4df286a290a00ec1a30102039c261801d010e170458a8b13160a28cc16f93b305c20c144198789224a1ac47a086ed0dde08f41208b090c6e176c58182672876060c244821d131e117a043c011090e021a0c0c4971b310596443888f22421d540c0410f8f12004a050cdb301423712043c01104960594043810f008a075427184330986140416888330f12063c61541d58986138c12584330a02130c1688831106644843c4850717620bcc271801306fd043e043816509c64ff4614854117c9021e27184c30a020044043815903aa08f4022830b10620f341a2810e83ab068c043815903c9047e0a7814d00b6042c08f87750e7e265c09489bc831f130417984e3064e004c2d34181829a004e89086db029e059c009416584960044043815901d6080427d81a300ea03440f281650302138c4424181906620f43c491250eae063c260879f1ad9059627184c30a0220f43ab81cd02c9034611e819f240a4fbc0c0803101a2075420941e58986138c28081e3906244840efcd5f12c236ba0e4cdb30252358a03ac1590cca20a48c4869104d6099c157873b056a090411f8183065601d41da835a834711cc008418f9b0a150471741659956150463440878022121c04340a1816e358a043c0a1010e0044239852301cd02862e084fb0ede00740b980a0821f13ec39983b91b8502860508831224220cc0438011021e25841ee410f8f1250dc55340a1803a05cc08780871062224c00e801101420d141898833224a20c489082e108e6039c4b08c6922561ac445086370482176c133898f030601c40d1821c821f20cc3c4801d010e13ec08782e107720594235873282cb021c4198789021e0ee44189121002211cc0e4896118d2298c7a08c5c821f31dc5328f4118d9028627d873307720e4a043c011090e02060088665003a09ac3488267055e0ad4120823f03060cb44054077969a2e743098b8680bf0be4986402f8a523712008c5c100be2c44271805f0022130c2808831224200bc32d81e50b4615e415782b50f9231ac4b0847d193500be27184c30a02017c00882e900ee4b0c05f8081010e08f49f7875f10a23fe4329802e810f09ec02f8201010e248c1348c5e810f09ec41e87570a82324c4a0806081030b4427184c30a0220f43ab946110661e2488c934b007a4b0c03e88312242141c085805b04f60bcc100824b021e020422980a1010d0206098877f0d0a05944a480811281043e168883d0eae150440e8cac810f31ac491844c80ef017c03b84e3098614044188457047a0c2c0c783cd176501de02f8011010e31ca02fc05f0986004403b85c10b46079423e93910a0220c44498b83172e028e3098b4881172d6c0ac8a4280ef043c18b85c100be130c00882e90dbe13ec03b873b08761d7c09c808b014606b4933934c814708f49f7830b050e1d6c33892f3006214748938afe81170ba436f875f0ca608f47fc885102724fbc18585c11506063c9a691af2622022c338847b0422119c28e80a316d101de08785c100be130c008817916923f2403b81df27662e0a0efc8330f12218c5b841798b822e4c0bbc2ef062e0a540a887ad09be05dc23f8b6c82ef0a4c5b8410f80be130c008810f02ee05e4270850110661e2443185c1061608f417484fb03be056439d8b530e0613642f7813d035a0a120efc30b031e00720bcc5c1172d05de008805f0b82130c21d810f8b82021c5ad40a1847a0c2c3af934d078a0a1202fc0a102ee004402f810e8243130c13d82f302f2059413b405f8cb6130c27182e90a024b0c4188833017e1e24431857904ce0abc15a82410442086c3e4805f09ba37e2087c0a102ee130c17982cf09c6092c28092c30b764c1c4188833017e016c4498789273a076c08b86dd103a42143bd810f1b05045e7188c2d052a470c6c340a182ee138c00880a1022e369c0ac80bd159a0f6c6f1411785b6130c6d38e0d02b20c14566801d284e05cc3c38f3d1ae502860bb801101420b6c26184e3286a14044198789273a4d9c431809d022e168c2718501106244844198201024205640eb86dd06020cd422641d789c6140441891211aca258423e8db48243048405e8abb116a1132090cacb11761132050c17709c61704a1a80a115b605646df40a1898604840ac8dc3060250ec22e80a08243138c261850110661e244188893224250d456f88c30736077a050c4e309861404419878905b63b64983805b014204844e54177802207940bb81d70986138c28092c3107a02fc3ab8e09182615048e18d7283af05dc008827b05e60b6c26181e509c614049619307106220cc41e80bf00b644843c48757273a4d9c431808f013a024c08b81e303ae4fcc4b08e1b052637d20ebc70709f6075c1318d6f02e6302a131c2630921075e22981d683c7007456d91c30a822a9a0bbc01109c605dca1a81e283cb0c4c38f865b07520f4471e849d0e364b8c19541e383c605646d341e3810e2aca0bbc4e3286a004478c801102ee0564271828110661e244189121002205dc0ac81e303ca4c946d8807712c235820f2c8330f12218c0ac8d9d1b5e01dc3598d5e83c7130c419878926ce045c9ce809d10c620c4890817702b2138c1008fc90526355c4db82f906c205320bbc4e302ee1e24419807e82ef0c4c43181e30e3e196c1d4832f07a238f4133849d1562) (ReplayFast.packedGroup 6 0x32407180530986063c291850116f202440d18b1308fa2c320d1cfdf01221e243f485d7044e068c23e8b4b095a2ca20d1c47f1645063e41987891fbe2de2071c0e305e6138c1d3801109864b0c28093071066016c3c491192696042c01e807d02ee2474123417789c6130c2808833224a1e241798151044e1e7c1398bd31142470c6a68d15065e0a546a540e380a6047a064c0e300a603240bb84c3284a1404419878901fd05de202813b09c6130c2808833021b1e24086413b80a6130c5cb82f50a3a4d8c1a082c90ce218241488b2716921fcc57c40c98022038c2028d2700a6130c08f84e30a0220cc3c480c8823f004459c410d840e203207fcfdf1b4d038e20c80e30a0a20cc3c48109011e203a071c0111a4e1414419878909860326103934a817b29d42058c8c816b130c0088a75191a3164058c64f0a0502b616a86dd05ea4ab419e405382aa054c02940a990c634da04ec291053502467ef87891066038c21f40878022314a03acfdf152d014e2e0804e809b184c3c785d6804b18a4943401f8832029c00ec13708560e22008c025097a12ec00f801d0496004402381a700a6121c026405387be01d4243805280eb121c5854053844e2d52012c24b0022014c00f80470049014e0ac82e1003a2d4400f824b002208c426f80470a0220cc3c480b10911009616481a6803f130c0298025003e092c00881a7003a08c426f84530a0215dc0564053810e009600f8053049600440d3823100ea024413684df0a02089c41991250f1220c417e930702463b6406480c703964d6401280a9013a02d46e486db225618e409d40b585fa4c1c0918ed9018e1b740bb93ac8123092c0088231034e014c00f807505fa4c1c09482271aca04346b1407580a6004403a8303047a0b8412581a70462137c9c28501106220cc1e681590a422b9203ac01f00a6092c00881a705fa08c49c2930702520564555810d1559007e00e801f0aee007c048824b0022069c17e807518e50246029824b002208c4291830305c208f441880911065007e1258011034e007c118408784a6007200fc2fd003d014e261808700a6007412580110462069c17e84df260e140409488311066224c3c4822710c6168c20a8d5707d63592043c24b002208c40d382fd260e04a400e85a318c9014e0ac8053003a02f4261824b0022069c1188f6b09be1404419878905fa4c1c094938510c62a8a029c4c3049600440d3938514dd0076029824b0022011c00e81a7044e2d6c0ac824b0022011c00e8231031e014e05a801d8986092c008823109be14044198789034e0bf4983812310623b6406480c7010e014c00e843301fe089c054d35900264d9c9ce89c9015103fe17e824b26b2004c0a08143128a02a2056c22703c5021e26181590496004411884df0a0220cc89281a705fa4e14170801d00a610cc043875f0c6e02b49d08adc815b29cc45380ac810f0bf49838129270a2aac45880ac80a7130c125801d010e011400881a705fa10cc11884df08a63b642809307018e20c4419812922421e24029822708c64e7404e811e80a700740228052810f0564125801d008a00440d3823109860bf4229938525e24c1a00ec24b0022011c00e81a703460b2200ec08705b6092c00881a701fe007426182310a4620cc3c49125044e05643cf86ef1b81068e0ac801c82ef19ec09d40ff85d2092c0bb808709860044118852310661e243fb86530c6e08f47fc8453003a069c17e8159273a023c113883111263b6405f817901fe0c3c5f68289036213d40f883ff0746106c416840281ff369c07f833108a905e69db8dbe81ff03fc26c8e9482ef021c1258011034e0bf400e84c304623b642919307017e20cc094878910c64e74113808f02b2355c045c4190211021e125801d002208c40d382fd09863b640ac84530a4620cc3c480bf098613ec639934b011e042420d849080eb0a7c65440538496004411881a705fa130c00fd3070252319200ec24b002208c426f8047003e007405a82db286a29145208427148d007600f824b002208c426f81a7003a08f403a8087044e014c1708416810f1de474040758986148c9c2883314d629c4a058a72803b0bf4261801d0986114c03a808701030e0c6c2401f8496004402384fb02be020412580110462114c2a8801f0676166c93387f68103130c12580110462137c02381a7010202c429188330f12122405a808b286a28ec4098cd2816b092c00880471621020626184df08a60bf400e8075010e11740408d8709b2089c3b892ec810f0fe455440818986137c9d9943510664c5c551407589864c3200ec2fd270a4c1c0948a628023004424380110102021c2e084c300ea05dc0bc80d108e600745cc8b8506a62dcc1f9842c803b0044040817908e603440bb80750986007404385c1172a0d4c9e58b7107e620cc9d980b5171105e604385c1172605dc03a801d010e17042618b490a821fa43c491250f3e1f7a0bbc075003a0c5c04385c1162a2c4c9e5849480eb17040088045010e01d45a5801d08e6068c414831709f605e439d40758b82021c00e8011008a11cc0d1882901020c5c27d80750e7605dc57641a3961a4b1458184df09e5022e045822d1489022e26f84c3276650d441e85451471020600e83170add007604385c1003a03ac045401d8346021c2e0808101ce))) (q (ReplayFast.packedGroup 6 0x28ca064cc8d0eda322205cca75276e29c2049c09300a201d406440938172130c03a80110a4620cc8928093194e43dc65240938a4620c444980b900a21354029801d00ea1dc40498b1082333c241914093994a4edc654407580a2121403a83fb04422b1403a822109c6004404980b90f8e130c54b8adb0ea244fa05cc48700a1024e03a84e30f8e088405c8add00a2007426b8771002201d41108207047e138c3e382db0986091c10e8501023220c4419912111261e249ce809311862b7c3c6825d154e480c542424789c61f1c56d423f89c61f1c54b420780ea138c3e3822114b102e603a84e30f8e014400e8d7d04422b7203ac075044201440298a43098650dc3c48833276611bc5c140758442014c2618a4301722d92028c05100ea324205ec40b285d02d656a87eb1905021e05e80b480eb014403a808701ff0b5c08d407580a62c44028c0510442014c56683fb16f1014603a805100a6004410380fe845302445c940ff87f62ce203ac051044201d40488ada80eb004454b4051891e014c008807501fe08a41fd8050845303fc25e80b881ff01d4114822100a6004416d80ff09c6046c54c8427153503fe07f8a3680eb08a403a801100a634bc103c2d501222e4c08dc4bd023a087203ac4bd00ea02e620683ca80eb007411484bd0442014c00884fb040e01d4391877309b210849f280b920e64c0c27184fd10661e247ef811a80eb12f49c1850110661e2403a411b946e046c549422980a608a411f82d5097a0474922821d172908ce11985c6847f007411484bd00a611f419d93910a0208ce92788328453088400e8053002208a41198763152e2ce46a780ef1a9908ce00880e709be50d454b42298442007400882e50e5a0c7c182827304522a5a110c1590039087627184250a0108463e493288237138c08d420789f612420e5c1cb1b4d07a625f8503081629ba0f2c4070a09078e26f87d483b70bc459541d5972a2de40538b38819f1b7417985c7084620c424d829f25864d8c28e9307072e0e6402d857f019d072e0538dc083634d046c68d951a3a0a3442c41a38ba218443e288648243223c3f28668823f12146ee40ad890e2b32053c5130b8d00d66d480911b89009e6e48dab248a34a200fc0271a5100760568035017e014c00e811f01b62d6c2718cdb05fa053c3ca878902410076056803500a6004400f8c7316b6349c6e084e3248a369c0d884d5014e090c00e847308e2357a00fc4c3015a00d405f8053002231cc5ad8d2709c6068c6d3801f036350d455a41a39fbe02443c38dbf22420fac4af8dc2803f136400f81a2814f106405341a3817e036c0bc8ed8831f138c26181e90a060bf4419878902ed05e618082fd19bd05de1398fdf19a902b602984fb02be00d405f82fb015905067ef8b7c815b00d402980db015904eea0086090ff904b620580b0823f31cc5ad84e3156a208ca18403580a613ec01a815e81ff0244096409d85de0272044d2d3041a4d7201ac08901fe138c01a8c731b3a046e26182c6806b00d426a83a7023e03fc271808901d6130c2808831106644843c4912502764e740478473083218142c08daf0bb625844508d5f1b8217bc08d84e30a0220c44498dc3090e05e209dc4e3098614044198789002224946248c39101a4ebc17e803d1db24c1c063c0c707a5047e26180ff09c6022428088330f12047c090cc7310c6367208fc2ed01d6022407f82010986138c28088330f1220c489080111a4e270c6e1880d275e046408a844c81ff014c0448b5a819311cc64c40a98d92376a044c035011203fc06484c305e6138c280815110661e240548297023e121c65240ff811200d426180ff05e6138c2808833107a1e243ab80a90bae4ed408f8c6523862eb208fc863090e37d207fc05316222dc443187891066148c071c473170502262618035011203fc17984e30a0220f40718757276a121ca2440ff8112032602980ac811300d406484c305e6138c2808831106620f43f288930f121d5c07182cd0bae4ed42dd874b22324d2c126808901fe32a463283e5175903fe16682f303b6121c15486dd1c61038e41888930022314c0bb848708e6353c6a585351a81032601a80c900a612145b240c980a600441b480391672130c176879d172e2e0c17a8465009a19c457c92851691003e16882f309c63f7c3c387890aba448409088330a0e053c2e3823300b6003c3dd409d85a208e404e4089811230a48e18d8281130cbc61580891b09003e95e829d001d02b61648b26806b00d406484c300a600445ad84e30a0220cc3c480ad18de3f7c62440ad90c610446cb811d1a3d00d606484c301c6138c1798501106620f43c4875701fe3f7c2eb93b50e9602b401a8c90815b038c06484c309c603fc28088330f123f7c41e875719221e2416681430282218c0568de681ff130c28088330f1202a600880a918a5038e261805301c6047c0c785230a02141424c840516f210fc9228b9501fe2c441138b2681ff1884420918307fa119c38f8b8481c7014c09d811e8193038c26180c900a600440d184e30a0220cc3c480ff0022349a0d1cb3116aa49140488b5f07d62d72071c0c901c6068c17984e3074e130c0a892c30a024c1c14b82911066016c3c48eaf22324d2c7ef8119022a01f401a892f048d00d61138d731c16382401a8cec8347) (q (ReplayFast.packedGroup 6 0x44843aa814f04122032017c2f3005d02560ac81530122038c048802902a60b5c261801d012a4ecc41e8757026202a45ad4131963a2c840e9813081530bc40f140958986054c9d986c5012a2d7a014c159005202a413981510246349c26180c91a9d05460bc8147098611749d98833107a1e243ab822e815300a40bc80a902a202440cec2531b4d02a601481790986045c22e8dc2805302a40a98273044200a410b819d05fe2d82110c1531671085e0a984c308ba2e5a08bc2d70986078a054c117044202a417f82168443054c0ce41178122045c0a980e381c62de210bc1531639045e16b84c308ba078c054c15316c10176261845d08f636cc4de8118805f0a5c3434015967a4f2c59f4007803a00bc9f180071bb20054003805d02b202a413982fd09860e0c6ed40a98152364202ec159002a001c01781171b2201740918d2e80bb130c09393b310661e2402e8d2e822f005400380eb022e364400a82fd02a30b5c27184c30fa9045e16b84e30986256466882f3106e0a5c3f481af1f564b243c483a4821f043c3f44015822e001e017801d27c6056401784c3003a00541108151049600a4003852305fa4c1c41981290f1236fc2618225269638bc6c18c29011e0f1c2414151802a36fc11080151a9605446818e2f042e49140f585231c1209740888e1a82a3088417982d109c60054017801d023605441488d8303a63822110c01503b7054c5c94015898600541258029000e148c41987890442076c17e83831b82130c12582fd070600749a5808f068e30aa110c52310661e24017801d044202dc02e8185830a357a02ec4c3003a0b9c9a5808f078e0d1c5f2830f047a1d7c02e936a8443148c419878903b7054c5ad817f803a054c261934b011e0d1c57c401582a600540bf81db1a4e130c27185011066449413141db8986138c280883d0eae0b44a3082f3052e0e0c6a6417f96b62e540bf82211671005600a81db047e349c00a81db047e02446af8da7016e094e2398dae847f130c2718501107a1d5c16894610a820a5c68a41db802a054c0ed883d0eae04c45ad41db803a14142038252826315045a44015805e076c00a8d27003a02440e98da6802b130c2718501107a1d5c419878910624484136802f003a13ec16892c328c2141c9a5911900fa0a5c02d803d0216262c0e9801524ae1244229813083b7054c59c802f003a02440e98b78812b20f43ab8833224a44fc0ed93b4805f05640178ddd005e376427d873b005e08fc00e81531b222d94168817527960bd46b48ddb01aa025211fc159005e37740178dd9005e456c27d873b0986007411f845d02460256261845d13aa36446978119012a376c0978dca847f00bc08bc15316c900be0ac802f047e054c2618dc3172e4b0c27182f3017e045c0a8402f82b200ba108c4e109861112040c4e109860842017c23f005e00740a984e1098636fc5c982d10a0220c440e8ec51b0500be11f84e1003a054c261943b0a0220c4419883d224a1d5c12f802f04d20c04762808084d32d6c9e58b9484bf130c270801d02a6140441e87571062224ca1d820101d6097c76293b71352357c6bc826908e635ca12fcb5b087604cc06a8b38847f056411f425387922dc211fc25f1c62097c129801d02a6370c261819d04d608fc1c18e3284d7067414b822102a2138c5ca425f84a6097c0a98dbf1726130c0648d0284bf13842618501106209ac0a982730ff2097a135c4c309c2140441e8757106644940998263a27e3702129c2531c62007427d873b025e094c0f48505106620f43c4875702a608be6e184c3003a08bc9a5808f185a0d1c6a74253803a13ec39d812f04a6054c12e84c3172636fc0448d0284bb101c6fa425389c2130c07581530a0220c441988930f12097c0bc93071db24edc091825304ba349a129c89322421b7426182d7101a4ebc0b3807d007a0454129425f89c2140441e87571062224c5ad822f0a6a08c61188b38812b0494261845d05a2138436e829702663eac2ab81af25921f9c04a809f022a016c91981670ec108fe59f823f09be048a12ec27309860322129c25d07a9091e5ce8eb5167d00be0a9913f005e372441b8b9c805f00740a984c3026600bc7628b5e847f2e740dd8b3e845f06749da402f826600ba110d3b5225a501203dc0a500f507ae26086db05e6138c16692d30a060814419883d0f8644943ab8f25049e51820c2c30f030a4daa0e9c2eb09ae0cfc21782eb03a506161f3818503d505b6370831301563a2c0b6835d0bb617dc12b80032261087611e8ff904e1081e185940e84070af412f41e9857637e205ad281016905e61798178815702ac1d941d188a608ba003c24b000d04de09b854a834f1a341de407583b201d2091c24b0461041612581a6814b02940e840f38626116a064c2f1053d02e617b8202816b0af418840938dc61f72043c40b285e3d0200ec05300ea088400e80111622138c04981e910661e240828f41010d024e03a8093190d021e3698c5680a3048c079401d80ea0074028809300a635f426b87710442081c271808701720c04261801127ca0014237845d016902e603a8221003a014426b87710126014c10384e3010e35f40088473017202d605a8c4e8173130c271850310661e244188893010e0044064876d01721b4c62a420780222c045848b170fd6) (ReplayFast.packedGroup 6 0x7c27184c30a0620c44498057082a36ba02bc01f09c6130c28188330f120c042278671002600046d38fdf1a4e196c9cb4033860244844498711029e5004416859e8027007c00e801301b600bc0138001091e015c00e800127c6138c01981e100ba01840f48e330fb6353a030c01d00020784271807501d6003c7628d4d054634da02ec4e3003a378c70683431c15015e00e8339006700749f1820105a2138c26180eb0066015c0f48a2900c2140a02bc00105a2130c075847d00ae35bc7a28dea80af138c0678dd51af220740f2403389c635cc6f18dcf1c1a20744294013803a004c20c80af003e0bcc27187670cbe053a014c273248a33b2009c01f0002007402b8013005e123c0148df71bc649141128d368053138c20380290376376a014c2f305a2138c2038ddb1a5e338436d823505461e543f4814f2666081402e877a8027015c00e82f305a2138c26180eb25a6140c4188833107a44843c491250eae141c9a591192666016c085808f007a01f40178029040a00cc36d81eb2256004c0b3877b0c721a2c137823a80af000400e819b00ae00bc00080eb00ea123c0f484c3019209cc0078cec80af000400e819b09c6130c07592d30a0620c4419802f22421e24283934b2232042c047803d00ae022c04483471859022e27184c30a0620cc3c49119269600f441891210a0e042c96982d100ae02246a7811b1c19015e4b583d48067382c615811d068e3532014c8330f1244641398029023a33ba014c2f3098602540e6401f82a62d6c00e803301b6007c013c0af0115007e00f801d00664f8c0a98057003a00040198153005200bc06d93e30986140c4188833112602ac013824705ea1ddc304918705560c2c79b847d00ed009e4198789004e0502055c4c3003a00040a980290a0620cc3c4934b011e036c0e782eb067215ec0fd80ab04ae15e2055cb39107a1d5c41987891fbe175c5a2403382a62d6c00e803301aa0f240a980ab09be048c5ca80cd02a62de2055c0ab1729035600e8033015e0f1c1e48153236e19242ed80d509be2e0a06ac4c3172a04846b6403382a600cc5ad40cda48a2ce2055cb79248a06ec59c407f85ce47d202ec24d049e3a22019c153005e000424780290a0a20cc3c4801d09864d2c0478b791fbe2be41a38220805f121c000402996e2101c5b2402782a649145bc401f891e000200ac033167100266e087db1b4d001e419883d012a1e243ab8fdf0bae35d2000c159000236fc00a8001003a00a49f180091b06138c26180070a01002600e802901b60332003c015106244844b08001000e0b4423d881d1c4100060ac801d00524f8c0048001003e370c00e8029004e010c00080070836036c887860905ce002400f801500fe3ae444b8f3708f60722013c0090002007c00a84e3000e130c20d80d5004e0c0402e401f802a007401482f3005e1a1c14a801f00862f9203fc4c3060211743c6847b1ab5009e6e48d65227e0be4071401f9a324f2c68d40018012005400e8029039e0c2c1fa8001003e009c121807f080a058203fc4e30986140c10888331a5245246e440278102009a00fc02f17b24f2c5eb4009803a00a49f1801d0052073c3a282eb000e13ec03f81310e76007c06a80ab1efe0d44021841b01b6042488780090c3e18641968889027a05ac1ca849f01f618d206ac10d0029007e03f8015003a00a426180d50c4a02fc961801e82631214003410d9a9e040669381251a2901fe00a8091005e369c003801d00520bac27d84d70e7645e438085f70be21944207841b01b60d7a00ac15902a62e4c00e802927c600740148153002a01fc5af813116620b9c5b0810116821e3479b88968203054c1fa8aee80ff007401481530262005459884fb02da0354a128b6116821e3444d87e5077601fc5aa4015803a00a49f1810d026200740148153002a0b9c0a8800185ce073c081800102020162086c01d00524f8c1688131003a00a40a9800709860ce40ba810d00864c4a0bacb3f02ea2cba0a8c1510a822d3c9e58b4c82a31f9c3f488931e6e091c3c68b4c8263054c5ad8029003a4f8c0988091003a00a40a981cf000e05440bc830b0486106c0b0c0db0212086c0d5816082f30b5c0f6851b173a05d45a6415196fe4f2c5be4131803a00a49f1801d00520a5c0a980070986043620d80db067204240f682a6805305640148dbf021a138c014815102f204c400e8d4b037638ba098c179021a04c4003841b0052130c00e8d4b02460bf476c9307017e04a461483ff087a360a0bcc007005205e47178485248a38220bcc2d1021a00a400e81791b06175c2b887e91c361e242398fdf1c1105e60e9811b1c11054608681310052130c0648e30826300a4681410d8052076a04ac2d71066294c41e402982b2130c086813102464ecc4198789012a09cc17e93071db202fc1c180b703a200741738007083600a427d8109011e4d2c0a8873d043a07220a8c4c302464ecc4198789011e4d2c0c2801c8263043404a82730262001c23d8d4082630bf4003841b09864ecc76c8833017e1e24084808f2696349a086c159012a054c5ad81530462054c26193b310661e240bf8b38812b056404a802902620bf4003841b012200bc0ce84c327663b6441980bf021904c601781590122007466a847319ae02dc3628cbf03a63372071c887111e)))) (q (q (ReplayFast.packedGroup 6 0x41417e81230022092c0008adf1e8a2a9c11e803500262b341d7807f0051004e000801315bd00d6091800115be3d14553823d020a0bf400882e7159212fc22e8adb23ea2b34009c1690b8d003e009800f006a017c01983a700ca33b403a80ef1a0901d6261830108ba340c32c801c80cb0c0436e84e3097a108c2328ed926c6205433f80c10345017e050803580be003e5428a970066022c0098f45001e2b7426082d9154e00d455a83030dba0bf427185010a9a3b64418820f07ad00d626080c8801f0bf4261845d15b601d400e80650cb22ad40078acc8027004c01a80a119ce1fac13940a18002341a01ac0610b5e448441880c50a1e00d42f48deb0cea171c6fa84871bc500d628780011bf1004e5428ac900c22b5401a82fd0142138c0458f450db62a5c55382d90606004c15140a18982028455a4035950a00d456e8adb01522ad46be8a9701fe2b32054cac9097e0286064808b80022b7a01ac06115aa000401a8a8b04aa1db201ac4c305fa018456a800108ba2b7a014c029148500be2a08ada800b2a9c06a8d5e8003000400280111c6a02aa00ac2e7027208f442893ef0b690006004801d000a000454b801504f638d459c401580020054693402995ba022c56d40058012000402380a0800302ac01a802f002a000400e80fd000a029c71a8acd045600a2002c01d000a066c00a8001028e12ac23c4035802a000400e80fd000a066c24381ca805f121c002c009003a0284002803501720014050801d002a00bc06380610032130c01a84d704964ecc41e87570bae02a441380b51b0502a600a8061003200d49d9883d0eae175c01780a8818f018400c84df09862adc0968d9e800b001400e8035005e03f48a086370d9e3822002c02f002a018400c84df1c12001410940a983a62aa2017c009005e02ac01a80c7003a00540308019015200d401784d701560334070840b03a638d40d0811681c3092c282822b106620f43c487570bae033c05a80d59dd235ba067cee919cd033601a802f002a018400c80a9059a02ac26180cd03c502d60e78ebd05d60c5409a8197026e10a407080b4819b074c71a83f0815300bc05580350152031e00e80b98016205a054c0150152208c28288330f121b4c6ce40b58bbe1c140428abc81630b5c22540918da6355a017c0090066137c4428833107a1e243e58757012200749da82a5052e0b3401a802f0bf6450431b825b02e207e404784c3269500be9da82f1015638d40174091802a02446d340ab80120282054c0151569028600a91bc80c3002c00e405d83fa2aca01ac035002a0d1201ac061006a0054000801d00160064050822b00b9028636284df09822a1c17880950a01018600a8001006a007400580190d8a36fa01ac01d002a000401a806101422b841158e351a1102860308e3509860054000800b003200d416680a91a0901867178035002a000426180150016006416681e305e62e5201ac015006a337471a80150002002c5af80a1006a337427d8a5e806b005426180010016006400a800115724e145af93b310661e2427d82d7028600d4369808f1b421354124873d03164baa00ac009003a005471a8015003a002c17191e1108218840308435017602d437a402da106067c016409f839e0b8c8b083c70ae501860e782e306121b8427a85d51082188407284350a7a03e43d5844924da17e4105401586760052019c0fd003900be26f84c304aa00bc0588032802b055400e8061002a0b8c5a880090016039c139805d8d8a340a00ac05d00c2002400e800b01ce0b8c5a8808909822e4c362801527650226260938480bb018400e80090016039c52182fd01122a5c045805d15b5022e26083828113002436280a700fb02b456d406180c2341202ec72700b901860048b9515ba017e261938480bb0c2410a405b8d9e36aa02bcae304fe2ab2028c40b16e100ae566802b154d00ce67480d919c900be54380d91501009e5bc86cf1671007e4b08129059a0a4411c80b88027448444983d7029e083ca00400982b2000600e800901b6009c00e800100124f8c009801f005e370c247801d039e138c261805d0a06084401988310616448423e931a805f0004247801d00120ce400093e30026007c261805d005e075c000801d0012007c0e78211056a15e2017c01f09c6130c009801d0002002402e850310661e2419c93e3005e080407583c300a2084c687805f08fa348a028c8330f1220c489084c31372365c690880d275e045404f844c8067073c27184c30a0608441aa883280130074004802f074e004c00f84e3098601d407580330a020b7c36d84e3106220cc890878902ee3cec1c082fd007a059c0a680c7029d00ce1e48dc0801300042478013003e138c01780570012114c091805d00a10026009805d003e138c009872f2242077c02b8033005e000400f801309c6370c00485771a4d015e0198013000200740cd8dc2806700bc009801f0986015c01984530246016c0a481b1224a101c2a9405b88a6048c27180518012349a019c0570e0e00bc009801f09c60144202872f2242224c8ca80330392060420382351b1e11646c6405180ae007c180802f0026138c2618503031e113c3bb8831106615fc8908789224a465402d8dc11b3a270c0288dae80af004c000805d08fa015a02ecd9d080e364202bc02f0026) (q (ReplayFast.packedGroup 6 0x148c41e875700521b1424380011b12175c6e34029800237242eb8d8a804f003c07e82e30a4a148a009c035001e0c2c003801d010e073c171815509860b5c29188330f123cdc406808f078e15ec07b80130102291c3f58b750052027a009c00f22c20c2c25a800109f62b942a1809f04ca192a003c0070026009c0078305003a021c0e784c30a460204418883311261e24309880d011e45842fd80330fd605545a1403382aa28e2013c005000e004c00e8087004e148c3f588311126184c03f8d6e804f021c27084c30a0220c44498613153e121c2494013801e001c002801d010e0bac0e784c30a4620cc3c4880d011e009c0094029835a12c2009c4c3010e148c418800109f600a43f58013090e1cea009c01d00fe003c0e782eb0616135c38091790ca2177c0d690370b82004c5a94029890e007400780870a4620c40e782eb0616135c00084fb0e761c048bc86510bbe06b481b80290ab217045224029801e170451d4007800a001c261800f0002007404384df0a4620cc41e87890eae203404780291afa45842fd80330da637f46b880b722c900ce02b8155149100a6000807f008a175c6b88ee91559001e00784c3000a007404382eb039e148c4198789101a023c0038027a2c20f1c2bd85f101ee01c40d6861f0869001e00e80870a4620cc3c4800100fe022c3698df8800b003c00080070986001401484e10a0220c4419883d11261e243ab82d7010e20347ef8613011e128400e80411d5e176c14191611ab1001600384c30052138428088330f123f7c007801d004e001417a9363012a18248418c14804f003c00e81cf09861384280883306160b8c0408f3702aa2df2002c01d000e130c01484e10a0220cc3c480871fbe0b5c89286dd001e09b400283a71b52010489585550106170401340298002021c1198e0c800f00cc26184df0a0220cc3c48005001e007417581cf0bf644744064005801e0184261800501ce137c28088330f1200a400e804705ea4d8c30480492106001a024c233012a3052023c00f000a130c03080e709be14044198789005200740e78831112600040248305008e0b8c3e48f3700a3055403b404980c2039c014805d046601d2023c06101ce1e24014800f003a0b8c842815501be3cdc3f582331bc900a6000838d014e016a002c4c30052138428088311066224c3c4804705ea14749b186710c120c5c0438613000a003c10381ad061600743f882eb039e02ec21485df03f601240fb4047810e130c01484e10a0220cc3c488311126184c023805105ca003c1828fe3001e00740e784c309c2140441883050f92224c309815500e61fac5a1405181220172023c035098600a4270850110661e24418800f02aa3dac84280df04521fac5b540358ade003a014c08700ca00a4000808700ca130c26f850110661e2401a827b008e170400740298986021c26f850110661e24000802902aa011e3698b768053130c04384df0a0220cc3c4800101fe1b4c6f3401380a20bd400787770c12420c57c400f80be00a404480a30142003c009805300fe03ac0308019008e02a417a8d05012a148a054c01319b5028626180a0814703ac0198013001e011c1198cec814303ac2708013001e011c12a850310661e2406780b08113004c0048a84810f002401940298142004e02f8029045600a4009800f008e021c075801d01fa1b142438dbe810f00a4009800f008e03ac00e80fd0dce072a03ac7eb1b2d004e1158013001e011c075801d01fa01d46e0807f800213ec0ff40758466369a009c22b0026003c02387eb1b3900a600982ff0012007407e84c308ba003c0238adb046602b2009c00f02aa003c023802900ea0bc41158009003a03f4373824b0002044c243801280eb00046e14045800200240228aba80b7000400486e700c2039c26f84c11bce021c08940298052003c023824b003a002407e805b062e0bc403a822b00022b9432c801280eb01d407e405b801e016c0aa801d000213ec0ff8dc880b7003c023805f0012007407e80011b92208402d4029805208ac004808a80eb08ac032c00104662b4a02fc155001d00a60008009003a03f426f800f008e00a40aa80458002002499c8da3098602f4406403589be00040048dab2672047409f402982aa2aea007c009001d009e01383e11681009e59880a716a9004e0008abb153a045c571400f801e2c9c0138013172a13040008b9705fe007407e845d090e2e4a009c027001e00045cb8013164e00a417f84c3063a00045cb80fd0cb211745c94027801e00045cb84e116f2009c5ca801d01fa171c0ea854f10660b9c29080a2804f003c0148001172e2c9c17f801d16f212f40008b9701fa450422e863717261e6c0134029801e00045cb801316e200d4014800f00c22e0c0008b970026014459382ff16e212fc2278683169201143f58b388053003c0008b9700262dc40148035831a2e52014c00f00c22de40008b97164e0bfc5c18b71097e11745c9801300a2113c3418b4909c2084c2d18b388027290c007c00f0022041409182fd002616bc28791210f3220c444d85c70bd600a47a293c1006a017c1d78487011238ba02fc50f0b5e1e6444d91211062171c3ca85eb00523d1417e93c1006a00441738d731c121e6c2908e0a806b00441738d6f1bc622dc6fa40298002047c7064013801e) (ReplayFast.packedGroup 6 0x1ac444b87950d8e50049e0895f0ce2182407280bf269a0a2c8528a830f7e01ac16540098076001c0a9800d001202340428101024a03ec11e82e7001a4f7c058400982a6001c01d810f05ce002406780890066037c11e86b1112e4f040778a8301724f5c0d283468013001c01d82e70012020c01980f9047a4f7c05640338a82002e75987e8801300ec0a9800700b2133c168810f02b2003439b82e704960294274800b057a08f4019810b063206d47d585570b9e01143f386370872023c0048433060e3a1c41f90c4806708f415e891727ae44e41e78591020e06e4019400b8d62225c3ca86c72802257c3388609017e083400580a7017a2a0c85283650595016600382e701b6010c13e810b00b2040a01dc00d020a01940a9810f010e010426782d1000e00ec2ae8143007b023c03a403b800e0b9c03980711a563a6c267824b01d600ec2ed80050166036c8a281e1065a041c887403b89d21b6c1688d6d06ae221c0b2803d2242059c0d4400782b2001c028800d020a004c00282f1005a146c23e8090800f054c00693e3000e00ec2298041020a042401680910232021a003c15927c601cc050801308fa001a01dc00d27c6044c01d80d501ca017406380c90116133c2e14077818202e405480b7024e02d2039c10d00ee0564028808108fa1064057800d01d61cf40888607022a41dc8819067211e00f403985f30aea0d8c42e90f880e702bc03983d8810301dc20c80af02b20144277810d078e0034298853903ea045c303873d022a16f4884910320ce0df4040411780ee056423e8050821b01dc23d815900a101de0578075868e02aa039c443279901c6029800d1d12064431b85db021a02ac1c5803b005a4914033c473013d01960ac801280a70034082404782a60102016c02d00ce2ce2016c05300fe349c0388077005a35046a587251a9e3d1468a80731a7a011c54b8065045608b4a008cb718a618248418bd280e3011c54b807f1a4e01d403f8117008e01c48c18d4e80e31c1c038411780a6045c23a8d40822f01fc08b804700a61234038411789ce011c54b807f1a4e014c08b87950f1244947748d37091a12046a58d3d070a17b46a6812f18a5045e0238a971d1e12ca000c0011cbd0036000800c822b00042d9411380024a6a087c001253d043600083368217000473441098002284a082c0011c4904060008e2881ff00046f940fd8002357207dc0011afd03e60008d8081ef00046d240ef80022e02072c0011b59038e0008e1281c3000470b40df80022d1a06ac00116b1033e0008b8c819b00044e040c9800236e2063c0011a4903160008c9c8183000460b40bd80022f0205cc00115ed02de0008be2816b00045f840b180023092056c001184d02ae0008c208153000461140a7800233ca051c00119b102860008dee813f00047014095800235ea048c0011c4502360008b8e811700046de408980022e42043c0011c4d02160008e2c8107000471540818002375a03fc00102ba351203bc0011a8a00b423a8d4a80e700042408d4480cf00040ab8d44805b011c0008d271a8a019c6a787211a9a2a5c1168c5317a601cc0168075845632da039c0011a4e0bcc6a28d15024e0a546a092d708da34f2016c061005a4fec8a940678202349c0338a9680e3349c6a78d4b152e0434033c22b045a32dc62990b517a501966938a9709920942030c061037a481412c4061a10601940cf817d00c207e2032c06503de067c0df4065a10606f40cf81cf01b60084385922f010a05f4030d1cf0ac2070202fc6a11e290176000815b1b75016e189937a80af0b142e24051800236dc01dc00102b60034712800102b63514000815b007649147014007800200ec0ad800d1c4a384c6a28e271c061b6c26584e5000d00ee243803a808300045c5403b80020144000803b02b6003469f8e17052e010201dc03b02b6054c000800d00a6015c02d800118fa146a02bc001001a014c02b829700ba2e3c00082f3001a4ccc3f39121149a02fc8e18c2480bb000414b913f11221d5c9998b8a80b72e3c13f8d7e80af00040068057044e33fa02bc0011cbe146a029c0011a8900ee000803b00a3056c7114041a27e22443ab933302a62e0201dc001007601040ad8e248083011c020815b02a6000414b913f11221d5c9998b0f1722146c9f18e5e80934b5c02240478002056c6a2404585e6133c1689333035e043c3f34041800200ec0ad80411c46000417a85590a36385a020c00105ea34fc4c38d471a9219d427293c10952225c44d87890f32091416f84cf05ea0ca42f44007823a108c42c8887111e126c3aa8007028900ee000815b001900d68e1804e80674604033918c8053000472740278002023200ec4eb0971004e0008db6802300040b7400f80022b5a005c0011a024edc67e4009800224e2003c4c70c8a0eac1d684410c55001667d8001801e170400080090022003c01d91bc8003001400084c309c214044188893010e184c68a801d001e170459c800f0616073c0404001800a00046a74005801200140038013001e000400e80870016073c2918831112600a40198305004e1f240284033810e148c41888930052184c41980330d8a3abc1a084871ac100ce04385231062224c01486131b0900a604385231062224c890801d0016000401480271b1625840284029810e))) (q (ReplayFast.packedGroup 6 0x4c007800d012a0a5404880ab018600a4000c005044e0002014c053001a025402180c5064e44844b080e31bc23ccc19540118226004c006809500a60274000400f810e003c08980530026054c020800d012a0774000c00101890036089802902be014c089800d005a49140338050801f009c00f400d8022007c0ac8013047a003c02082f300b200bc006808709d2257c363870f0ce24d341068004801f0044007402f8022007c0298897112600ba02cc011003e0164029400d8aee003202cc795224200be358832705ce0312006c011003e014c267815300823f2407184e702b2004c17982d3001a092c048873d005e10cc0b2912b015618dc133818304e101260e393dd037d0076268839d0039011e0ec8099051d01160ab802982aa170400780290025003e0ab8153001d00d601a85e702c60ec201fc679086d00f69c492e4806b179c01a837906d6415201ad04d06e64352000c15b000100ae050804502b6007c01f8deb008e028401e802d1b3a37d40158df900b201246b780351bc606dc3598df716e20c542c24049814200f40168157061e2dc42c282f309ce01246fb4059805637e4050803d005a0a546b78c0b061e1614116822b190e0184673402b807a00b416884e50cea00ac14a805c807f007c0508d9d08fa37d402c8df9007e00f4016812500bb35bc115823d19ce1a2460540599bea028401e802d1b3a3f246b7803505de0a546f192d71bee0ba44048716807b092c02c803d0141016601680a102b6011c6fa80a1003e08b41158c8719ce302c02c8df90626055c2238b711bee0bcc28d40599bea0c5c05081330fce1fa444987891fbe378c01a815702762dc2023c48d014101160ae80a0806b35bc6ce8df5014200d40ab8b71024e11b400c403f82ae2dc201ac15b014100be0ad802f013e1acc06c8095005a02ac0688387000a089c062402f82b6011a015c2f51dc9007e00f8a4302ae003a00fc00f02ba00bc0078ab5003e2b7c0158adb052e15641c78ad508da2b32015c48d001d007e017800f003e2b540158adb09fe013c01a8add248a11cc5664035801e1c9411182ab056a134c0d3806522f100ae00f8ad5156a0bcc017800f0a362b7439091db08e600aa00fc00f156a0bcc017801f15b6146c14b827f01b22b745538acd0e4203d4537804f00f21eb4564401f801e13b4017806f0e4a2a9c16092a50ce22b3438c805b05562a1401f801f0db62b72017c05914b20174537802d005e2b7c01a8adb024a011202ec02f15be00d456d8125154e00b452c8173044e2a12017c00f02ba2ad4017800f005a057402e803515b6134c39082e9101245e433286530ffe2b3455386b315aa013c032c00f0e4203742ef405d80b2003c016805d005f00bc56e405d89a6162201ac02d001e4fdc56e8035005e2ad202ccab5006b0574007402f805e0bcc922851b00f900be26782df005a019401682f3062e016437387950fd201b40a6814f017e00bc56f806b25e229641c38034805f0bcc37380590fd201b444b831700ba0edc386802f150a19c49a68aa680db13a42738adf01ce01ae8ed8aa708fa00ba02cc4cf05be003c02c8adf0e4a1ca456d8ab50b0600b403587e927e62a9c52c80f3070e013a035c00f00b22b7c3928adb099e1ca455a8583005a0b7c032c789224a0e0437781e71d6629ba02cc6e7001e0164398805d890e2b34922802d156a01745378a59009e07740b98aa680bb0b9c02e880304fa1f9c3fc8a8480bb0c042748eb3112e1e541db870d232a2a1413a81e1154d01663838add099e0b7c007873515b60164566846d15aa1d1c2e18f450c6e01fc2be8aa680b30b7c9229381005a221c892889306424f445534045870e2a9a01ec15d1b3900ee562803399c208ac6c840318ad62122005c4d1261d00265ee8c0515e6052c606400785860ac400185db02550006003815302b201cc00480010aee11f40058041006200cc071403180620282019c961012900c63ca8789007a157a005c0d501fa0394019884c8003054c00493e30076000400382e702b20034168800b11221d5c18c803110a206240224031a7c6001c173810b02f64f5c48b91810f4216448c680d7068e0984083824103e20ff2005c15300124f8c01d8001000e01640058031225618dc03240318016017402c803b02a600249f18001000e0b9c03980a5001a03fc08080fb01c2133414a8a831f56023c1a382610366061c03d806d0061002e02c803b0012001c0ac800d046e0ad442286710016040407d8541052a1f9c3e892cf032a02c2005c009000e016401d82d102a64f8c000912b114218dc2ed838b0216002c18c405d80b2054c01d800702b20034229805d2256228431b85db071601da032c2d105ce1ac43f4888302160c6202ec08d0202049c07d40598012001c1738159001a08f47fc80458e7a09c201dc00927c6001c173815302b2003406a805d0146133c17e803b1f9208f418780e5108a139c022886b2255011616f824b02ca10cc95b403b82b2001c0198795001a017416f84cf0192054c06a80fd12c2039401d888f0eaa050c0478347016900ee0ac800d00ba4b0423980f680670034759805c8013001c173824b02a60564052800d0076002406680d500ba022c06484cf05be13a401980fd21fe19dc44b889b0bd21e2489287992582025a019c301047a) (q (ReplayFast.packedGroup 6 0x20b4013803727aa001c951801d097242fc1f7821900ad001e5cf853f0bfa17fc00a801d03e6001a000c5990002002402982b105d64fac00e836c801315a4314926704e21aba000c59922f200049f587a6800b003401a8029000600940164003806a00340148039002600ac0078009005e000c01e8004801300d401b804700120d2c00d8ffd1fd2013473b400f802200ac0138019006e010c00680390026008401f800f00760d2a007c02b002600340088039008600dc01380350032008401f8033105a0a2c014801f0076003c01880411b061aec02d90e4807720b401484430036013c01d4041905a09d413c80311e9e006a01fc021002200ac0138019006a010c0068058804300d4021800d005200bc0018021007b0144020402388d2008c317403b83860a2c01f401b8076012c0c993d500aa006c00b803c80bb007c019405b80ca01848314009801243ec830805d21e501561df856a809f0ae4725402d8086013a007c055005a003c0269094809f017c02d804f00ba418a02fd0fd21e2017c82f4059883e0024200804f80b2016a025c04f003a012c95385310a5a1f042184045802600ac1a54009808a415c02690ee800b0014004806500ba435a02dd0f5009a416202bc02b00521aa202ad039206a018481d40038b1e000a000d30b00010106020800080a74f3c00040518fae0002027c359000101262888000808f011c024905d00c24182024c00f00ca43ea023d0e3209e013486f404580b2017c82e40038b8a000c2de402b88ee000200fc02b003d00962e2800322a900860128020805f1714001933e8057019c0154003806a16dc2b185610ace00bc02180012616440c0ad84810006099c02a40438a320002010c02121c100d628b8000805f16e401a802b00ce00ba01ac5610aca1014005c00b000100ce870905f001e43f2018c03300620194030904480674304821800f218d00c6820804d218500b684d8065212d0096012805100ba4142012d05900ca4362010d05f00a643c200ad1990001000e001800d89160002001c00102ba000a004d04f00a2415a002d0df21de014c82e4003800600340758005091a002428b8519223e16f4024858b0b2205ec027821f18f63f02006c003000a123424080eb08ee006400a800d033e512c02b858d0b161fca00ac063005a03641598da6801b03ac0028477003212342408045005a00345bc8e0904fe35ca006c0d91b064a945c94009800a000c23b84810a2e07140e3882d0085000e00480050902000c28b85190a22099c22180eb01d23f04851834f261d0026002848d08ee1204016800901d600643678c12801300b460986411851000e001800581d601140af4003808a03ac2408477091a006428b85190a22142403680250d5a01ac00192df0ed20d2409785c5182600cc01a8595043e00fc05f800900ce005486f4003804a49743b486ad01d600640e78003008e0014018803306ce01a4010803f26e203b2002c12f0c0e0b9c006400381d6176c00180050be6479c1e08fc0800b176c001803101e200cc17585df06ce194c049801700420012012c06b00b60094321406d891a1204036860d0ed203d4303834d22f501b6246847709021da4037806d00d501bea1c860724ba499c1a4828b105a00ca036c30b269a034c7bd406b87d22fca01fc03f17ce1a0c6184005856e0aac002400f86f6003a033c409001d01961bc800e80c30ddc007405f86ea003a02ec373001d01661b8800e80a70dbc007405186d6003a026c37d001d01061c8804080634e7c0184047855a080a021c4430065010624091c880771344000401d803a000201bc4eb000100d62ce859100670e5401a800e802b0ccc007c00f1b2200460ae8000801f003c01383170075003e013800f045a007a007cc7f008a2d94000800f0626111c01980eb062e0bcc01b8019002a00443f3912112c235a40378dd91bb6146c697401580720b9c74580150f2a3cdc6ed40158072258400a8d68806f0004189844709fe3764020803708da010a01bc0390a8200da021c0010626111c02084ff1bb200e43f48789224a3ba402183851b9d010e276805f0626111c0e78dcd09a2188442086030d3611841fb4041800213fc6ec80110fd21e248928473054244ac18d4011802200b2007c00f1bb900ce00780010066056c5634037820635a2008c0010bae20dc0084033803e4f8c63f40119bb201bc6b4400f805e08b463f800f1bb62ffc0088027062e00b4173817b0076032c1a34011805e00cc02280111ad22d941158ce1216a2ffa008d245000201340084033801e00cc0228b668067003c017822b19c600cc6b490b5180500ce0008597091a3762017c027003d003e022802f16ca004c6e78001004e003a017c045005237640138001158a2d94092822b1ad2338429987e702662ffc0b9802c80531234000402782b60002009c481000100466ea846d1b9d003e2468dd90daa13240928d690dbe003c3c3934b002202ec0cc8013152244cc53e4013813600aa007cdd9024a35a43fc9085001e29f2008c0470b99003e18b8032801b4c3c2218260800b4efc1d04001804e007c0a98053099e0044016811300260b4c006809505de0014000809127e600dc7d587e903ce3acc06240018156003c0008041002200b406180288003044c0008012800b044c0208011005a) (ReplayFast.packedGroup 2 0x1a00a4009802b0086009c01a8003004a00142cc8367002e00040038b9f254e002c02e4007805200ac00680390086000c00280350026008c4168025004e4a8c00e804500b90006014802b001a00e402180490006001401a8013004600042cc8367002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41857 : (runProg 6 (evenMask 217) (s41857,get4 s41857 0) p41857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h56 h64 h76 h80 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z6670 u64 64),(R u1 Z3 1)⟩,⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u103 Z2028 103),(R Z5379 u20 20),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2783 u120 120),(R (R Z5839 u56 56) u120 120),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,Z7150,(R u1 Z206 1)⟩,⟨Z1401,Z4819,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5474,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3017,Z6030,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z381 80),(R Z4275 u20 20),Z7815,(R u80 Z381 80)⟩,⟨(R u29 Z1569 29),Z5209,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5580,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3207,(R Z6224 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z923,Z4443,Z923,Z923⟩,⟨Z1845,Z5298,Z1845,Z1845⟩,⟨(R u49 Z2587 49),Z5701,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3427,(R Z6504 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,Z6704,(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),(R (R Z4711 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2082 u120 120),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u103 Z2833 103),Z5861,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u14 Z267 14),Z3981,(R (R Z7387 u64 64) u75 75),(R u14 Z267 14)⟩,⟨(R u29 Z1469 29),Z4839,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5501,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z6084,Z3042,Z3042⟩⟩,⟨⟨Z524,Z4320,Z524,Z524⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z5601,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3293,(R Z6278 u75 75),Z3293,Z3293⟩⟩,⟨⟨Z968,Z4488,Z968,Z968⟩,⟨(R u109 Z1906 109),(R Z5314 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z5723,Z2628,Z2628⟩,⟨Z3491,Z6540,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z6829 u68 68) u92 92),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z4777,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5425,Z2161,Z2161⟩,⟨Z2962,(R (R Z5962 u68 68) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z302,Z4032,(R Z7689 u92 92),Z302⟩,⟨(R u93 Z1495 93),Z4862,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6134,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4357,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1751,Z5247,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R (R Z5639 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4533,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1960,(R Z5335 u20 20),Z1960,Z1960⟩,⟨(R Z2677 u120 120),(R (R Z5748 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3550,Z6578,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R Z6872 u68 68),(R u1 Z102 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4800,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2218 108),Z5448,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2989,(R Z6000 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z343,Z4220,(R Z7747 u64 64),Z343⟩,⟨(R u93 Z1527 93),Z4901,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6180 u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4387,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1798 103),Z5267,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z5660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3355,Z6428,Z3355,Z3355⟩⟩,⟨⟨(R u24 Z1107 24),Z4596,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2004 103),(R Z5357 u20 20),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2751,Z5797,Z2751,Z2751⟩,⟨Z3595,Z6612,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z6678,(R u1 Z8 1)⟩,⟨(R u24 Z1155 24),(R (R Z4680 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2043,(R Z5385 u20 20),Z2043,Z2043⟩,⟨Z2787,(R (R Z5847 u56 56) u120 120),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7207 u74 74),(R u65 Z232 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4824,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2285 108),Z5478,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3025,Z6046,Z3025,Z3025⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4292 u20 20),(R Z7841 u64 64),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1583 93),Z5213,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5584,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3232 u64 64),(R Z6238 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z927,Z4452,Z927,Z927⟩,⟨Z1850,Z5302,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z5706,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R Z6516 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z6713 u68 68),(R u65 Z28 65)⟩,⟨(R u24 Z1204 24),(R (R Z4717 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z5866,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,Z3990,Z7523,Z283⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4846,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),(R (R Z5505 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z6094,Z3046,Z3046⟩⟩,⟨⟨Z531,Z4333,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5232,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z5607,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3300,(R (R Z6292 u64 64) u75 75),Z3300,Z3300⟩⟩,⟨⟨Z972,(R (R Z4497 u56 56) u120 120),Z972,Z972⟩,⟨Z1925,(R Z5320 u20 20),Z1925,Z1925⟩,⟨(R (R Z2651 u20 20) u56 56),Z5736,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3498,Z6552,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R Z6839 u68 68),(R u65 Z67 65)⟩,⟨Z1304,Z4783,Z1304,Z1304⟩,⟨(R u108 Z2173 108),Z5432,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2970,(R Z5974 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z317,Z4040,(R (R Z7711 u64 64) u92 92),Z317⟩,⟨(R u93 Z1499 93),(R (R Z4872 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5528 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u108 Z3081 108),Z6148,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z741,Z4365,Z741,Z741⟩,⟨Z1759,(R (R Z5254 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z5645,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,Z6394,Z3323,Z3323⟩⟩,⟨⟨Z1042,Z4545,Z1042,Z1042⟩,⟨Z1964,(R Z5341 u20 20),Z1964,Z1964⟩,⟨Z2681,Z5752,Z2681,Z2681⟩,⟨Z3563,Z6586,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z6893,(R u65 Z127 65)⟩,⟨(R Z1358 u74 74),Z4804,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2229,Z5452,Z2229,Z2229⟩,⟨Z2994,(R Z6010 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z347,(R (R Z4239 u56 56) u120 120),(R Z7767 u64 64),Z347⟩,⟨(R u93 Z1533 93),(R Z5194 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z5556,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3179 u64 64),(R Z6194 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4401,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R (R Z5668 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,Z6436,Z3373,Z3373⟩⟩,⟨⟨Z1114,(R (R Z4607 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2010 103),(R Z5361 u20 20),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2756 u56 56),Z5802,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3615,Z6622,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,Z6684,(R u1 Z15 1)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z5389 u20 20),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R Z2810 u39 39) u56 56),Z5852,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z249 14),Z3879,(R Z7312 u75 75),(R u14 Z249 14)⟩,⟨Z1414,Z4828,Z1414,Z1414⟩,⟨(R u108 Z2289 108),(R (R Z5490 u56 56) u120 120),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3030,(R Z6060 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u1 Z421 1),(R Z4303 u20 20),(R Z7848 u64 64),(R u1 Z421 1)⟩,⟨(R u93 Z1593 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5588,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3237,(R Z6254 u75 75),Z3237,Z3237⟩⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨(R u108 Z1858 108),Z5306,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2605 113),(R (R Z5713 u56 56) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R Z6524 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z6747 u64 64) u68 68),(R u65 Z34 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4732,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2133,(R Z5416 u20 20),Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,Z4001,Z7542,Z292⟩,⟨(R u93 Z1487 93),Z4850,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5512,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,(R Z6106 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z536 u12 12),Z4344,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1712,Z5236,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3309,Z6362,Z3309,Z3309⟩⟩,⟨⟨Z982,Z4508,Z982,Z982⟩,⟨Z1937,(R Z5325 u20 20),Z1937,Z1937⟩,⟨Z2662,Z5740,Z2662,Z2662⟩,⟨Z3505,Z6560,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R (R Z6847 u64 64) u68 68),Z88⟩,⟨Z1317,(R Z4789 u20 20),Z1317,Z1317⟩,⟨(R Z2187 u74 74),Z5438,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2978,(R (R Z5987 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z329,(R Z4192 u20 20),(R (R Z7732 u64 64) u92 92),Z329⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4887,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2357 109),Z5532,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3089,Z6156,Z3089,Z3089⟩⟩,⟨⟨(R Z776 u75 75),Z4373,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z5651,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3331,(R Z6408 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R Z5347 u20 20),Z1968,Z1968⟩,⟨(R u49 Z2693 49),Z5772,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3572,Z6594,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3850,Z7014,(R (R Z162 u12 12) u20 20)⟩,⟨Z1368,Z4810,Z1368,Z1368⟩,⟨(R u108 Z2271 108),Z5459,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2999,(R Z6018 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4252,(R Z7775 u64 64),Z357⟩,⟨(R u29 Z1555 29),(R Z5198 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z5571,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,(R Z6204 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z883,Z4412,Z883,Z883⟩,⟨Z1824,(R (R Z5281 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z5679,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,Z6444,Z3385,Z3385⟩⟩,⟨⟨Z1139,Z4620,Z1139,Z1139⟩,⟨(R u103 Z2016 103),(R Z5368 u20 20),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2769,Z5808,Z2769,Z2769⟩,⟨Z3620,Z6654,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z6692,(R u65 Z20 65)⟩,⟨Z1194,(R (R Z4696 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u103 Z2060 103),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u103 Z2829 103),Z5856,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z261 14),Z3883,(R (R Z7361 u64 64) u75 75),(R u14 Z261 14)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4835,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2302 45),(R (R Z5495 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,Z6070,Z3035,Z3035⟩⟩,⟨⟨(R u14 Z476 14),Z4315,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5222,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5596,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3260,(R Z6262 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z959 u20 20),Z4471,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1880 45),Z5310,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),Z5719,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R (R Z6532 u64 64) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z6771 u68 68) u75 75),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z4772,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5420,Z2156,Z2156⟩,⟨Z2952,(R Z5954 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R Z297 u78 78),Z4012,Z7559,(R Z297 u78 78)⟩,⟨(R u93 Z1491 93),Z4857,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R Z6126 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R (R Z5243 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z5622,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3314 u120 120),Z6371,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z986,Z4525,Z986,Z986⟩,⟨Z1947,(R Z5330 u20 20),Z1947,Z1947⟩,⟨Z2670,Z5744,Z2670,Z2670⟩,⟨Z3525,(R Z6567 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R (R Z6855 u64 64) u68 68),(R u1 Z92 1)⟩,⟨Z1327,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2210 u44 44),Z5442,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2984,(R Z5994 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u103 Z335 103),Z4204,(R Z7740 u64 64),(R u103 Z335 103)⟩,⟨(R u29 Z1507 29),Z4896,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z5537,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3100 u92 92),(R Z6166 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4381,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z5656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,Z6416,Z3341,Z3341⟩⟩,⟨⟨Z1095,(R (R Z4576 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1973,(R Z5351 u20 20),Z1973,Z1973⟩,⟨Z2731,(R (R Z5783 u56 56) u120 120),Z2731,Z2731⟩,⟨Z3585,(R Z6600 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3856,Z7087,(R (R Z166 u12 12) u20 20)⟩,⟨Z1380,Z4814,Z1380,Z1380⟩,⟨(R u108 Z2276 108),Z5463,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3009,(R Z6024 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u24 Z365 24),(R Z4263 u20 20),(R Z7795 u64 64),(R u24 Z365 24)⟩,⟨(R u29 Z1565 29),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z5576,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3199,(R Z6216 u74 74),Z3199,Z3199⟩⟩,⟨⟨Z908,Z4427,Z908,Z908⟩,⟨Z1831,(R (R Z5294 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R (R Z5694 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3417,(R Z6496 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4659 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2024 103),(R Z5372 u20 20),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2779,(R (R Z5813 u56 56) u120 120),Z2779,Z2779⟩,⟨Z3637,Z6662,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z6672 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z1149 24),Z4672,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2029 103),(R Z5380 u20 20),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2784 u120 120),(R (R Z5843 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R Z7151 u64 64),(R u1 Z207 1)⟩,⟨Z1404,Z4820,Z1404,Z1404⟩,⟨(R u108 Z2282 108),Z5475,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3018,(R Z6034 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z383,(R Z4276 u20 20),(R Z7816 u64 64),Z383⟩,⟨(R u93 Z1580 93),Z5210,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5581 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3208,(R Z6226 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z924,Z4447,Z924,Z924⟩,⟨(R u108 Z1846 108),(R (R Z5299 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2588 49),(R (R Z5702 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3428,(R Z6510 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z6708 u64 64),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),(R (R Z4712 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5409 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z270,Z3984,(R Z7390 u75 75),Z270⟩,⟨(R u29 Z1472 29),Z4840,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5502,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z6086,Z3043,Z3043⟩⟩,⟨⟨Z525,Z4321,Z525,Z525⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5602,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3294,(R Z6280 u75 75),Z3294,Z3294⟩⟩,⟨⟨Z969,Z4491,Z969,Z969⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5315 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2642,Z5724,Z2642,Z2642⟩,⟨Z3493,Z6546,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R (R Z6831 u68 68) u92 92),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R (R Z4780 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2164 108),(R (R Z5427 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2964,(R (R Z5964 u68 68) u74 74),Z2964,Z2964⟩⟩,⟨⟨Z305,(R (R Z4033 u56 56) u120 120),(R Z7691 u92 92),Z305⟩,⟨(R u93 Z1496 93),Z4863,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5523,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6136,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4360,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1753,Z5249,Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z5642,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4537 u56 56) u120 120),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1961,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1961,Z1961⟩,⟨Z2678,(R (R Z5749 u56 56) u120 120),Z2678,Z2678⟩,⟨Z3555,Z6580,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R (R Z6873 u64 64) u68 68),(R u1 Z103 1)⟩,⟨(R Z1355 u92 92),Z4801,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2220 108),Z5449,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2990,(R Z6006 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u103 Z344 103),Z4228,Z7757,(R u103 Z344 103)⟩,⟨(R u93 Z1528 93),Z4902,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5549,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6182 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),Z5270,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),Z5661,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,Z6430,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z1108 24),Z4600,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2006 103),(R Z5358 u20 20),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2752,(R (R Z5798 u56 56) u120 120),Z2752,Z2752⟩,⟨Z3596,Z6614,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,Z6680,(R u1 Z9 1)⟩,⟨(R u24 Z1157 24),Z4683,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2045,(R (R (R Z5386 u20 20) u56 56) u120 120),Z2045,Z2045⟩,⟨Z2802,(R (R Z5848 u56 56) u120 120),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7271 u64 64) u74 74),(R u65 Z233 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4825,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5479,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3026,Z6050,Z3026,Z3026⟩⟩,⟨⟨(R u1 Z408 1),(R Z4296 u20 20),(R Z7842 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),Z5215,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z5585,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3233 u64 64),(R Z6242 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4453 u56 56) u120 120),Z928,Z928⟩,⟨(R u108 Z1852 108),(R (R Z5303 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),Z5707,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R Z6518 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z6723 u68 68),(R u65 Z29 65)⟩,⟨(R u24 Z1209 24),(R (R Z4720 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z5867,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z285,Z3996,Z7531,Z285⟩,⟨(R u93 Z1484 93),Z4847,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5506,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,(R Z6098 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R Z533 u12 12),Z4334,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3302,Z6350,Z3302,Z3302⟩⟩,⟨⟨Z979,(R (R Z4500 u56 56) u120 120),Z979,Z979⟩,⟨Z1931,(R Z5322 u20 20),Z1931,Z1931⟩,⟨(R Z2652 u20 20),Z5737,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3500,Z6554,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R Z6840 u68 68),(R u65 Z68 65)⟩,⟨Z1307,(R Z4784 u20 20),Z1307,Z1307⟩,⟨(R u108 Z2174 108),Z5433,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2971,(R Z5978 u68 68),Z2971,Z2971⟩⟩,⟨⟨Z321,Z4044,(R (R Z7722 u64 64) u92 92),Z321⟩,⟨Z1500,Z4875,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5529,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3083,Z6150,Z3083,Z3083⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4367,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1760,Z5255,Z1760,Z1760⟩,⟨Z2522,(R (R Z5647 u56 56) u120 120),Z2522,Z2522⟩,⟨Z3325,(R Z6398 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1044 29),Z4549,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1965,(R Z5342 u20 20),Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,Z6588,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,Z6951,(R u65 Z130 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4806,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2241 u75 75),Z5453,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2995,(R Z6012 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z353,(R (R Z4240 u56 56) u120 120),Z7770,Z353⟩,⟨(R u93 Z1535 93),(R Z5195 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5558,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3180 u64 64),(R Z6196 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4405 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5278,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z5669,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,Z6438,Z3375,Z3375⟩⟩,⟨⟨Z1127,(R (R Z4608 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2011 103),(R Z5362 u20 20),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2757 u56 56),(R (R Z5803 u56 56) u120 120),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3616,Z6624,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z6686 u64 64),(R u1 Z16 1)⟩,⟨Z1186,(R (R Z4693 u56 56) u120 120),Z1186,Z1186⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z5399 u20 20) u56 56) u120 120),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2813 u39 39),(R (R Z5853 u56 56) u120 120),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u14 Z255 14),Z3880,(R Z7323 u75 75),(R u14 Z255 14)⟩,⟨Z1417,Z4829,Z1417,Z1417⟩,⟨(R u45 Z2297 45),Z5491,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,Z6062,Z3031,Z3031⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4312 u20 20),(R Z7852 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1594 93),Z5219,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2477 80),Z5593,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3242,(R Z6256 u75 75),Z3242,Z3242⟩⟩,⟨⟨Z934,Z4467,Z934,Z934⟩,⟨(R u108 Z1861 108),(R (R Z5307 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2612 113),Z5714,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,(R Z6526 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z6766 u68 68) u75 75),Z35⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4769,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2136,(R Z5417 u20 20),Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4004,Z7543,(R Z294 u78 78)⟩,⟨(R u93 Z1488 93),Z4852,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5514,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6114,Z3051,Z3051⟩⟩,⟨⟨(R Z537 u12 12),Z4345,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1723,Z5237,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5615,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3311 u120 120),Z6366,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z983,Z4511,Z983,Z983⟩,⟨Z1940,(R Z5326 u20 20),Z1940,Z1940⟩,⟨Z2663,Z5741,Z2663,Z2663⟩,⟨Z3506,Z6562,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z6848 u68 68),(R u1 Z89 1)⟩,⟨Z1321,(R Z4790 u20 20),Z1321,Z1321⟩,⟨Z2189,(R (R Z5439 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2979,(R (R Z5988 u68 68) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z330 103),Z4196,Z7733,(R u103 Z330 103)⟩,⟨(R u29 Z1504 29),Z4888,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z5533,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3090 108),Z6158,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4375,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z5652,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,Z6410,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1077 93),Z4568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z5773,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,Z6596,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3852,(R Z7015 u64 64),(R Z163 u12 12)⟩,⟨Z1369,Z4811,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5460 u56 56) u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3000,(R Z6019 u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u24 Z359 24),(R Z4254 u20 20),Z7785,(R u24 Z359 24)⟩,⟨(R u29 Z1556 29),(R Z5199 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5572,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,(R Z6210 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R Z904 u20 20),Z4419,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1825,Z5282,Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R (R Z5689 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3390,(R Z6446 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z1140,Z4651,Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2770,Z5809,Z2770,Z2770⟩,⟨Z3632,Z6656,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z6694,(R u65 Z21 65)⟩,⟨(R Z1195 u88 88),Z4698,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2063 103),(R Z5405 u20 20),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2830 103),(R (R Z5857 u56 56) u120 120),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u14 Z262 14),Z3885,(R Z7371 u75 75),(R u14 Z262 14)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4836,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5498,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z6078,Z3037,Z3037⟩⟩,⟨⟨(R u14 Z477 14),Z4316,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u80 Z1642 80),Z5223,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2481 80),Z5597,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3261,(R Z6270 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R Z960 u20 20),Z4475,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1894 u39 39),Z5311,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),Z5720,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,Z6534,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z6773 u68 68) u75 75),(R u1 Z39 1)⟩,⟨Z1278,Z4773,Z1278,Z1278⟩,⟨(R Z2157 u44 44),Z5421,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2953,(R Z5956 u68 68),Z2953,Z2953⟩⟩,⟨⟨(R Z298 u78 78),Z4013,(R Z7596 u64 64),(R Z298 u78 78)⟩,⟨(R u93 Z1492 93),Z4858,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5519,Z2329,Z2329⟩,⟨Z3061,(R Z6128 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4354 u56 56) u120 120),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1736,Z5244,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z5633,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3315 u120 120),Z6372,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z988,Z4527,Z988,Z988⟩,⟨Z1950,(R Z5331 u20 20),Z1950,Z1950⟩,⟨Z2674,Z5745,Z2674,Z2674⟩,⟨Z3545,(R Z6568 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R Z6857 u68 68),(R u1 Z99 1)⟩,⟨Z1329,(R Z4796 u20 20),Z1329,Z1329⟩,⟨(R Z2211 u44 44),Z5443,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2985,(R Z5995 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u103 Z336 103),Z4208,Z7742,(R u103 Z336 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4898 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2381 u78 78),(R (R Z5538 u56 56) u120 120),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6168 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4382,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1791 u39 39),(R (R Z5264 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z5657,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z6418,Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1098 24),Z4580,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1974,(R Z5353 u20 20),Z1974,Z1974⟩,⟨Z2734,(R (R Z5784 u56 56) u120 120),Z2734,Z2734⟩,⟨Z3586,Z6606,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3857,(R Z7120 u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨Z1381,Z4815,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5464,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3011,(R (R Z6026 u64 64) u68 68),Z3011,Z3011⟩⟩,⟨⟨Z366,(R Z4269 u20 20),Z7806,Z366⟩,⟨(R u29 Z1566 29),(R Z5205 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z5577 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3201,(R Z6218 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z920,Z4428,Z920,Z920⟩,⟨Z1834,Z5295,Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R (R Z5698 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3420,(R Z6498 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z4660 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2025 103),(R Z5373 u20 20),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2780,Z5814,Z2780,Z2780⟩,⟨Z3639,Z6664,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z6674,(R u1 Z6 1)⟩,⟨(R u24 Z1151 24),Z4676,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2030,(R Z5383 u20 20),Z2030,Z2030⟩,⟨Z2785,Z5844,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7165,(R u65 Z221 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z4822 u56 56) u120 120),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5476,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3021,(R Z6036 u74 74),Z3021,Z3021⟩⟩,⟨⟨(R u80 Z388 80),(R Z4280 u20 20),(R Z7817 u64 64),(R u80 Z388 80)⟩,⟨(R u93 Z1581 93),Z5211,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5582 u56 56) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3209,(R Z6228 u74 74),Z3209,Z3209⟩⟩,⟨⟨Z925,Z4448,Z925,Z925⟩,⟨Z1847,Z5300,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R (R Z5703 u56 56) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3430,(R Z6512 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R Z6711 u64 64),(R u65 Z26 65)⟩,⟨Z1200,(R (R Z4715 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 Z2090 45),(R Z5410 u20 20),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2893,(R (R Z5864 u56 56) u120 120),Z2893,Z2893⟩⟩,⟨⟨Z276,(R Z3986 u20 20),Z7493,Z276⟩,⟨(R u29 Z1473 29),Z4842,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z5503 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z6090,Z3044,Z3044⟩⟩,⟨⟨Z529,Z4325,Z529,Z529⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z5603,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3296,(R Z6286 u75 75),Z3296,Z3296⟩⟩,⟨⟨Z970,Z4492,Z970,Z970⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5317 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u56 56),Z5733,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3495,Z6548,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R (R Z6833 u68 68) u92 92),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z4781,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2165 108),Z5429,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,(R (R Z5966 u68 68) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z308,(R (R Z4035 u56 56) u120 120),(R (R Z7696 u64 64) u92 92),Z308⟩,⟨(R u93 Z1497 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5525,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,Z6138,Z3079,Z3079⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4361,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1756,Z5251,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z5643 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z6390,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z4539 u56 56) u120 120),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1962,(R Z5338 u20 20),Z1962,Z1962⟩,⟨(R Z2679 u120 120),Z5750,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3559,Z6582,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R Z6876 u68 68),(R u1 Z104 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4802,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2221 108),(R (R Z5450 u56 56) u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2991,(R Z6007 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u103 Z345 103),Z4232,(R Z7758 u64 64),(R u103 Z345 103)⟩,⟨(R u93 Z1530 93),Z4903,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z5552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6190 u74 74) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4396,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1809 103),(R (R Z5273 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),Z5662,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,Z6432,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1110 24),Z4602,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u103 Z2008 103),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2754,Z5800,Z2754,Z2754⟩,⟨Z3613,Z6618,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z6682,(R u1 Z11 1)⟩,⟨(R u24 Z1158 24),Z4688,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2048,(R Z5387 u20 20),Z2048,Z2048⟩,⟨Z2805,(R (R Z5849 u56 56) u120 120),Z2805,Z2805⟩⟩,⟨⟨Z244,Z3876,(R Z7285 u74 74),Z244⟩,⟨(R (R Z1411 u75 75) u92 92),Z4826,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5480,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3028,Z6052,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4298 u20 20) u56 56) u120 120),Z7844,(R u1 Z414 1)⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2471 80),Z5586,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3234 u64 64),(R Z6244 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z931,(R (R Z4456 u56 56) u120 120),Z931,Z931⟩,⟨(R u108 Z1855 108),Z5304,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),Z5710,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R Z6520 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z6730 u64 64) u68 68),(R u65 Z30 65)⟩,⟨(R u24 Z1215 24),Z4724,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z5868,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z286,Z3999,Z7540,Z286⟩,⟨(R u93 Z1485 93),Z4848,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5507,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,(R Z6100 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R Z534 u12 12),Z4336,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z5610,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3303,(R Z6358 u92 92),Z3303,Z3303⟩⟩,⟨⟨Z980,Z4503,Z980,Z980⟩,⟨Z1934,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1934,Z1934⟩,⟨(R (R Z2653 u20 20) u56 56),Z5738,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3501,Z6556,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z6842 u68 68),(R u65 Z71 65)⟩,⟨Z1310,(R Z4785 u20 20),Z1310,Z1310⟩,⟨(R u108 Z2176 108),Z5434,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2973,(R Z5980 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R Z322 u39 39),Z4047,(R Z7725 u92 92),(R Z322 u39 39)⟩,⟨(R u29 Z1501 29),(R (R Z4885 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5530,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u108 Z3084 108),Z6152,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4368,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z6400 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1065,Z4551,Z1065,Z1065⟩,⟨Z1966,(R Z5343 u20 20),Z1966,Z1966⟩,⟨(R u49 Z2687 49),Z5759,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3566,Z6590,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3847,Z6957,(R (R Z139 u68 68) u75 75)⟩,⟨Z1360,Z4808,Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z5455,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2996,(R Z6014 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z354,Z4244,Z7773,Z354⟩,⟨Z1553,(R Z5196 u20 20),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3181 u64 64),(R Z6198 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4407 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z5675,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,Z6440,Z3382,Z3382⟩⟩,⟨⟨Z1128,Z4612,Z1128,Z1128⟩,⟨(R u103 Z2013 103),(R Z5363 u20 20),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2758 u56 56),Z5806,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3618,(R Z6626 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z6688 u64 64),(R u1 Z18 1)⟩,⟨Z1191,(R (R Z4694 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u103 Z2057 103),(R Z5401 u20 20),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2827 103),Z5854,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z256 14),Z3881,(R Z7354 u75 75),(R u14 Z256 14)⟩,⟨Z1420,Z4831,Z1420,Z1420⟩,⟨(R u45 Z2298 45),Z5493,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3032,Z6066,Z3032,Z3032⟩⟩,⟨⟨(R u14 Z465 14),Z4313,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1595 93),Z5220,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2478 108),(R (R Z5594 u56 56) u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3258,(R Z6258 u75 75),Z3258,Z3258⟩⟩,⟨⟨Z936,Z4468,Z936,Z936⟩,⟨(R Z1867 u68 68),(R (R Z5308 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2613 113),Z5715,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,(R Z6528 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z6769 u68 68) u75 75),(R u1 Z36 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4770,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2146,Z5418,Z2146,Z2146⟩,⟨Z2942,(R Z5875 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R Z295 u78 78),Z4005,Z7544,(R Z295 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z4855 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5516,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z6118,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4349,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1733,Z5241,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z5616,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3312 u120 120),Z6368,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z984,Z4512,Z984,Z984⟩,⟨Z1943,(R Z5327 u20 20),Z1943,Z1943⟩,⟨Z2664,Z5742,Z2664,Z2664⟩,⟨Z3519,Z6564,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R Z6850 u68 68),(R u1 Z90 1)⟩,⟨Z1322,(R Z4792 u20 20),Z1322,Z1322⟩,⟨Z2205,Z5440,Z2205,Z2205⟩,⟨Z2982,(R Z5990 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z332,Z4197,Z7735,Z332⟩,⟨(R u29 Z1505 29),(R (R Z4890 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5535,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u108 Z3092 108),Z6160,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4376,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1787 u39 39),Z5261,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z5653,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z6412,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4573 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,(R Z5349 u20 20),Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3581,(R Z6598 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,Z7029,(R Z164 u20 20)⟩,⟨Z1370,Z4812,Z1370,Z1370⟩,⟨(R u108 Z2274 108),Z5461,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3005,(R Z6020 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z360,(R Z4258 u20 20),(R Z7786 u64 64),Z360⟩,⟨(R u29 Z1557 29),(R Z5202 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5573 u56 56) u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3196,(R Z6212 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R Z906 u20 20),Z4420,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,Z5283,Z1828,Z1828⟩,⟨Z2575,Z5691,Z2575,Z2575⟩,⟨Z3412,(R Z6448 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z1142 u88 88),Z4652,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5370 u20 20),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2777,(R (R Z5811 u56 56) u120 120),Z2777,Z2777⟩,⟨Z3633,Z6658,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z6696,(R u65 Z22 65)⟩,⟨(R Z1196 u88 88),Z4700,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2065 103),(R Z5406 u20 20),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2831,(R (R Z5858 u56 56) u120 120),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z264 14),Z3886,(R Z7374 u75 75),(R u14 Z264 14)⟩,⟨(R (R Z1438 u12 12) u20 20),Z4837,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),(R (R Z5499 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6080,Z3038,Z3038⟩⟩,⟨⟨(R u14 Z478 14),Z4317,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u80 Z1648 80),Z5224,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2490 49),Z5598,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z6272 u75 75),Z3263,Z3263⟩⟩,⟨⟨Z962,Z4476,Z962,Z962⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5312,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z5721 u56 56) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z6536,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z6798 u68 68),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),Z4774,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z5422,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2958,(R Z5958 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z299 u78 78),Z4024,(R Z7611 u64 64),(R Z299 u78 78)⟩,⟨(R u93 Z1493 93),Z4859,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,Z6130,Z3067,Z3067⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4355 u56 56) u120 120),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1737,Z5245,Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R (R Z5634 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3316 u120 120),Z6378,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1019,Z4529,Z1019,Z1019⟩,⟨Z1951,(R Z5333 u20 20),Z1951,Z1951⟩,⟨(R Z2675 u120 120),Z5746,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3546,Z6570,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z6861 u68 68),(R u1 Z100 1)⟩,⟨Z1330,(R Z4798 u20 20),Z1330,Z1330⟩,⟨(R Z2212 u44 44),Z5445,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2987,(R Z5996 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u103 Z341 103),Z4212,Z7745,(R u103 Z341 103)⟩,⟨(R u29 Z1509 29),(R (R Z4899 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5540,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6172 u74 74) u75 75),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4383,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z1796 103),Z5265,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z5658,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,Z6420,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z1099 24),Z4584,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1975,(R Z5354 u20 20),Z1975,Z1975⟩,⟨Z2742,(R (R Z5785 u56 56) u120 120),Z2742,Z2742⟩,⟨Z3589,Z6608,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,(R Z7136 u64 64),(R u1 Z195 1)⟩,⟨Z1382,Z4816,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5466,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3012,(R (R Z6027 u64 64) u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u24 Z369 24),(R Z4271 u20 20),(R Z7807 u64 64),(R u24 Z369 24)⟩,⟨(R u29 Z1567 29),(R Z5206 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5578,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3205,(R Z6220 u74 74),Z3205,Z3205⟩⟩,⟨⟨Z921,Z4431,Z921,Z921⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z5699,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3422,(R Z6500 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z1146,Z4663,Z1146,Z1146⟩,⟨(R u103 Z2026 103),(R Z5375 u20 20),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2781 u120 120),Z5815,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3641,Z6666,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z6676,(R u1 Z7 1)⟩,⟨(R u24 Z1154 24),(R (R Z4677 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,(R Z5384 u20 20),Z2041,Z2041⟩,⟨(R Z2786 u120 120),Z5845,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7168,(R u65 Z227 65)⟩,⟨(R Z1408 u92 92),Z4823,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5477 u56 56) u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3023,(R Z6038 u75 75),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z394 80),(R Z4288 u20 20),Z7835,(R u80 Z394 80)⟩,⟨(R u93 Z1582 93),Z5212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5583 u56 56) u120 120),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3211,(R (R Z6232 u64 64) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4449,Z926,Z926⟩,⟨(R u108 Z1849 108),Z5301,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),(R (R Z5704 u56 56) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,(R Z6514 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3724,(R Z6712 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1203 24),(R (R Z4716 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R Z5411 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z277,Z3989,(R Z7514 u92 92),Z277⟩,⟨(R u29 Z1476 29),(R (R Z4845 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z5504 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z6092,Z3045,Z3045⟩⟩,⟨⟨Z530,Z4328,Z530,Z530⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z5604 u56 56) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3297,(R Z6288 u75 75),Z3297,Z3297⟩⟩,⟨⟨Z971,Z4496,Z971,Z971⟩,⟨Z1924,(R Z5318 u20 20),Z1924,Z1924⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z5734 u56 56) u120 120),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3496,Z6550,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R (R Z6835 u68 68) u92 92),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z4782,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5430,Z2170,Z2170⟩,⟨Z2968,(R (R Z5968 u68 68) u75 75),Z2968,Z2968⟩⟩,⟨⟨Z314,(R (R Z4036 u56 56) u120 120),(R Z7706 u92 92),Z314⟩,⟨(R u93 Z1498 93),Z4867,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5526,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,Z6146,Z3080,Z3080⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨Z1757,Z5253,Z1757,Z1757⟩,⟨(R u113 Z2519 113),Z5644,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3321,Z6392,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z4540 u56 56) u120 120),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1963,(R Z5339 u20 20),Z1963,Z1963⟩,⟨(R Z2680 u120 120),Z5751,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3560,Z6584,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R (R Z6882 u64 64) u68 68),(R u65 Z126 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4803,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),Z5451,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2993,(R Z6008 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R u103 Z346 103),Z4236,Z7761,(R u103 Z346 103)⟩,⟨(R u93 Z1531 93),(R Z5193 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z5555 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,(R (R Z6192 u74 74) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,Z5275,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z5666,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,Z6434,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z1111 24),Z4604,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2009 103),(R Z5360 u20 20),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2755 u56 56),Z5801,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3614,Z6620,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z6683,(R u1 Z12 1)⟩,⟨Z1164,Z4691,Z1164,Z1164⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5388 u20 20),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2809 u56 56),Z5851,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,Z3878,(R (R Z7291 u64 64) u74 74),Z247⟩,⟨(R Z1412 u75 75),Z4827,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5489,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3029,(R Z6058 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4300 u20 20) u56 56) u120 120),Z7846,(R u1 Z420 1)⟩,⟨(R u93 Z1592 93),Z5217,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2472 108),Z5587,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3235 u64 64),(R (R Z6252 u75 75) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z932,Z4460,Z932,Z932⟩,⟨Z1856,Z5305,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z5711,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R Z6522 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z6740 u68 68),(R u65 Z32 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4727,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 Z2122 109),(R Z5415 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z289,Z4000,Z7541,Z289⟩,⟨(R u93 Z1486 93),Z4849,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5508,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R Z6102 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R Z535 u12 12),Z4341,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5235,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z5613 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3306,(R Z6360 u92 92),Z3306,Z3306⟩⟩,⟨⟨Z981,Z4504,Z981,Z981⟩,⟨Z1936,(R Z5324 u20 20),Z1936,Z1936⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z5739 u56 56) u120 120),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3503,Z6558,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3795,(R Z6846 u68 68),(R (R Z87 u68 68) u74 74)⟩,⟨Z1311,(R Z4787 u20 20),Z1311,Z1311⟩,⟨Z2179,Z5437,Z2179,Z2179⟩,⟨Z2976,(R (R Z5986 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z323 u39 39),Z4048,(R (R Z7731 u64 64) u92 92),(R Z323 u39 39)⟩,⟨(R u29 Z1502 29),Z4886,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5531,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u108 Z3086 108),Z6154,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4372,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1762,Z5257,Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z6406 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1070 93),Z4553,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R Z5345 u20 20),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3569,Z6592,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z148,Z3848,(R Z6987 u92 92),Z148⟩,⟨Z1363,(R (R Z4809 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u108 Z2270 108),Z5457,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2998,(R Z6016 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u24 Z356 24),Z4248,Z7774,(R u24 Z356 24)⟩,⟨(R u29 Z1554 29),(R Z5197 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5570,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3182 u64 64),(R Z6202 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4408 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R Z5676 u56 56) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,Z6442,Z3384,Z3384⟩⟩,⟨⟨Z1138,Z4616,Z1138,Z1138⟩,⟨(R u103 Z2015 103),(R Z5367 u20 20),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2768,(R (R Z5807 u56 56) u120 120),Z2768,Z2768⟩,⟨Z3619,(R Z6628 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z6690,(R u65 Z19 65)⟩,⟨Z1193,(R (R Z4695 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2058 103),(R Z5403 u20 20),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2828,Z5855,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z258 14),Z3882,(R Z7356 u75 75),(R u14 Z258 14)⟩,⟨Z1426,(R (R Z4834 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u45 Z2299 45),Z5494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3034,Z6068,Z3034,Z3034⟩⟩,⟨⟨(R u14 Z466 14),Z4314,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5595,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3259,(R Z6260 u75 75),Z3259,Z3259⟩⟩,⟨⟨(R Z957 u20 20),Z4469,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1879 45),(R (R Z5309 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z5718,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R (R Z6531 u64 64) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R Z6770 u68 68) u75 75),(R u1 Z37 1)⟩,⟨Z1254,Z4771,Z1254,Z1254⟩,⟨Z2154,Z5419,Z2154,Z2154⟩,⟨Z2946,Z5879,Z2946,Z2946⟩⟩,⟨⟨Z296,Z4009,(R Z7545 u64 64),Z296⟩,⟨(R u93 Z1490 93),Z4856,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z5517 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,Z6120,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,Z5242,Z1734,Z1734⟩,⟨(R u113 Z2511 113),(R (R Z5621 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3313,Z6370,Z3313,Z3313⟩⟩,⟨⟨Z985,Z4517,Z985,Z985⟩,⟨Z1946,(R Z5329 u20 20),Z1946,Z1946⟩,⟨Z2669,(R (R Z5743 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3524,(R Z6566 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R Z6854 u68 68),(R u1 Z91 1)⟩,⟨Z1323,(R Z4794 u20 20),Z1323,Z1323⟩,⟨Z2209,Z5441,Z2209,Z2209⟩,⟨Z2983,(R Z5992 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u103 Z333 103),Z4200,Z7739,(R u103 Z333 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4894 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2361 109),Z5536,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3095 108),Z6162,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4380,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1788 u39 39),Z5262,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z5654,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,Z6414,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4575 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,(R Z5350 u20 20),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3582,(R Z6599 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3855,(R Z7035 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1376,Z4813,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5462,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3006,(R Z6022 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u24 Z363 24),(R Z4261 u20 20),Z7789,(R u24 Z363 24)⟩,⟨(R u29 Z1564 29),(R Z5203 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5574,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3198,(R Z6214 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R Z907 u20 20),Z4423,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1830,Z5284,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z5693,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,(R Z6494 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z1143 u88 88),Z4656,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5371 u20 20),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2778,(R (R Z5812 u56 56) u120 120),Z2778,Z2778⟩,⟨Z3635,Z6660,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z6700 u64 64),(R u65 Z23 65)⟩,⟨(R Z1197 u88 88),Z4708,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2069,(R Z5407 u20 20),Z2069,Z2069⟩,⟨(R u103 Z2832 103),(R (R Z5859 u56 56) u120 120),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u14 Z265 14),Z3922,(R (R Z7376 u64 64) u75 75),(R u14 Z265 14)⟩,⟨(R u29 Z1468 29),Z4838,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6082,Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),Z4319,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5225,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2491 49),Z5599,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3291,(R Z6274 u75 75),Z3291,Z3291⟩⟩,⟨⟨Z967,Z4487,Z967,Z967⟩,⟨(R u109 Z1905 109),(R Z5313 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z5722,Z2626,Z2626⟩,⟨Z3489,Z6538,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z6809 u68 68),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z4775,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z5424,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2959,(R Z5960 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z300,Z4028,Z7625,Z300⟩,⟨(R u93 Z1494 93),Z4861,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5521,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6132,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4356 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1749,Z5246,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z5638,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z6380,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4531,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1956,(R Z5334 u20 20),Z1956,Z1956⟩,⟨(R Z2676 u120 120),(R (R Z5747 u56 56) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3547,Z6572,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R (R Z6862 u64 64) u68 68),(R u1 Z101 1)⟩,⟨Z1342,Z4799,Z1342,Z1342⟩,⟨(R u108 Z2217 108),Z5447,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2988,(R Z5998 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u103 Z342 103),Z4216,Z7746,(R u103 Z342 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4900 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),Z5541,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6178 u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4385,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u103 Z1797 103),Z5266,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R (R Z5659 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,Z6426,Z3353,Z3353⟩⟩,⟨⟨Z1105,Z4588,Z1105,Z1105⟩,⟨Z1976,(R Z5356 u20 20),Z1976,Z1976⟩,⟨Z2743,Z5788,Z2743,Z2743⟩,⟨Z3591,Z6610,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,Z7146,(R u1 Z201 1)⟩,⟨Z1383,Z4817,Z1383,Z1383⟩,⟨(R u108 Z2279 108),(R (R Z5469 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3016,(R (R Z6028 u64 64) u68 68),Z3016,Z3016⟩⟩,⟨⟨(R u24 Z372 24),(R Z4273 u20 20),Z7810,(R u24 Z372 24)⟩,⟨(R u29 Z1568 29),(R Z5207 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5579,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3206,(R Z6222 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z922,Z4436,Z922,Z922⟩,⟨(R Z1842 u44 44),Z5297,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2586 49),Z5700,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3424,(R Z6502 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z1147 u88 88),Z4668,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2027 103),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2782 u120 120),Z5816,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3642,Z6668,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41857 ok41857)
