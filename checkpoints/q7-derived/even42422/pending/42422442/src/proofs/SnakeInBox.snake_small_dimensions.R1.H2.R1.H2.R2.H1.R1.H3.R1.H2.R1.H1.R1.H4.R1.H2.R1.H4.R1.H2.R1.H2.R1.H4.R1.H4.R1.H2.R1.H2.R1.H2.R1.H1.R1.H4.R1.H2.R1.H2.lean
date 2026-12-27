import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563658807279808) (lf 9445831951809099235396) (lf 57349)) (node (lf 1297071879068287000) (lf 138552693194836) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228309023) (lf 882790748645785614) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9003074032256896827400) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004101) (lf 3309881) (lf 13490004101) (lf 13490004101)) (node (lf 1053937981860438154) (lf 6715389548831227346974) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333745221) (lf 1130522264732368932) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 6789077440436839301140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 138550143057966) (lf 106114751783085) (lf 106114751783085)) (node (lf 1089988771796639890) (lf 1130534361507938372) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084202545) (lf 8560262110191096102934) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 48932092846103) (lf 123155906297886) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 1130480481410842632) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 6789068426640514777096) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 9445795906519405789222) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 9076897092324469669996) (lf 4630585349)) (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1130494775867523092) (lf 1581121) (lf 1581121)) (node (lf 1594336947366314084) (lf 9445471633052583362572) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9887797121270128132100) (lf 3162439) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 9298077834343338311710) (lf 103915728511141) (lf 103915728511141)) (node (lf 7181279307) (lf 1130511269750145062) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 9002803822876323872788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 1130538760896692312) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248952557) (lf 7231916400593078714404) (lf 17248952557) (lf 17248952557))) (node (node (lf 119309428007063) (lf 139649520484396) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526425) (lf 1130511267736879112) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608356753915930) (lf 9076473698983914684424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658288700) (lf 8707836077074692112432) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8855337958876459368472) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231119024) (lf 1130538756333289492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 9076770938758344933388) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750407) (lf 3490135) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 8855247897879028072492) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 972874286937866288) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 8781623037976501747732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84022336846697872777953286) (lf 105563317338136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 116561118134336) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667543) (lf 1108015258624950299) (lf 7986667543) (lf 7986667543)) (node (lf 2007157) (lf 9445615761434799013924) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 123157382692916) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 698139315498287116) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 8781532985775163473976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 15637881009) (lf 9371720694350722990108) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276696404100) (lf 1130533258909286422) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274535) (lf 7969822180245194080270) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1974477) (lf 1044936279022436408) (lf 1974477) (lf 1974477)) (node (lf 17114734831) (lf 7231916392896497319958) (lf 17114734831) (lf 17114734831))) (node (node (lf 6715326495144419672198) (lf 112160655638556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 8855392030659290234956) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 8707493781512778776584) (lf 48934106603545) (lf 48934106603545)) (node (lf 1103514964915290292) (lf 8707691956389057855526) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014031999119) (lf 131954281152576) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 1130533258238197772) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 8560172030501967134728) (lf 14832803997) (lf 14832803997)) (node (lf 70926084087873) (lf 8560262135479863541828) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1161938600137375748) (lf 3219847) (lf 9076843038133824847960) (lf 1161938600137375748)) (node (lf 1315106070263595045) (lf 1835104) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 8523341855) (lf 1130531059349127182) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 9076870015751124008968) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270277) (lf 1062939682415673380) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 8707538824106122330132) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321931657363) (lf 3342709) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 1130538759554515012) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084153393) (lf 9445777883324803252246) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31337759285257) (lf 139648580960286) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331252) (lf 1130484879457419272) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123709622493337) (lf 8707529810309797806088) (lf 123709622493337) (lf 123709622493337)) (node (lf 1144050110474928310) (lf 7969822198936891752496) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 6715425574329711493144) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8657575985) (lf 882790749048438804) (lf 8657575985) (lf 8657575985)) (node (lf 1925351) (lf 7969786150348663422988) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3293511) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 131951999451166) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 1130531060959739942) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 7969822183543728963604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864371) (lf 109963377180726) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 1071984265065775208) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175145137) (lf 8781442902787499622436) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428007049) (lf 109962840309806) (lf 119309428007049) (lf 119309428007049)) (node (lf 516139) (lf 1130531058946473992) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413)) (node (lf 141304224719037) (lf 9445705840024416354352) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1543577607) (lf 1543577607)) (node (lf 11879637129) (lf 9298113859841822457880) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 747682760361295894) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879698046982) (lf 3359067) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906480269) (lf 1062946279485440048) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 8707908119275567382548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 9298239982621621616704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1153059509154873452) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781667380) (lf 9076770951952484466724) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1946329101) (lf 139650057355316) (lf 1946329101) (lf 1946329101)) (node (lf 2056363) (lf 1130493675819008012) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 8560081958509419560968) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 8707836081472738623544) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230564) (lf 7896026204447548293148) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 179227241136200) (lf 1130538756467507222) (lf 179227241136200) (lf 179227241136200)) (node (lf 7986798631) (lf 8560172033800502018062) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3309929) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173961) (lf 1130534360702631992) (lf 15101173961) (lf 15101173961)) (node (lf 16040943791) (lf 9445525681745670045718) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551489900678) (lf 1277980) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 6051171642093026263048) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 8707745999584586399782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459918) (lf 112163608428616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 1107970729880502284) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 9076680864566774104072) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304359002305) (lf 9076770969544670511172) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 9076861052532334362712) (lf 1138823)) (node (lf 11611185285) (lf 2064508) (lf 11611185285) (lf 11611185285)) (node (lf 17114341567) (lf 1098963530759962638) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 9445840926023005159432) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476787339) (lf 3473729) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 7527091324072197799966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502109321) (lf 1098968479434702884) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 7231862348601457147924) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880044) (lf 8855355988668131672116) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726246480931749908) (lf 1130531064315183192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194349) (lf 9445804904922567524374) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972893705) (lf 105564659515436) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 1130493675550572552) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 6124994647185017716744) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072827) (lf 7969876242132420296752) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 7379517368183718068248) (lf 12282290311) (lf 12282290311)) (node (lf 106115557171377) (lf 1044920335634071572) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 7969822179145682452492) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 6641611587432091074604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 7969876226739257507860) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 9371909859828724056118) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1108013062084804712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 7231952429390097743908) (lf 7986913395) (lf 7986913395))) (node (node (lf 7969822186296669536392) (lf 131953073193006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 1130534357481406472) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 8781388844198808289288) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 9445795912016963928112) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 138548666662936) (lf 15637733513) (lf 15637733513)) (node (lf 11953940565911115702276) (lf 1130504671606538262) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676901) (lf 9445471634152094990350) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 7896107278036934131756) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958091) (lf 1098975076504469552) (lf 1958091) (lf 1958091)) (node (lf 9298226494919463764140) (lf 9076861015148939018260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834823) (lf 138548666662936) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 7896125307828606435400) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 1153059509289091182) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104664576181) (lf 9445840941416167948324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 846763051944411276) (lf 131953610063926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 1130500272888872972) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 9076590792574226530312) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841377) (lf 8707908139066776682552) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205143286557491204) (lf 3424565) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 9298077833243826683932) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 179227241136134) (lf 1130494776941264932) (lf 179227241136134) (lf 179227241136134)) (node (lf 15638257831) (lf 9445615749340171108366) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496403) (lf 3309933) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446959) (lf 7896026214343152943150) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1153059505665212472) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 9002839852772854530070) (lf 17114718383) (lf 17114718383))) (node (node (lf 13745439023113) (lf 95668115193886) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 139652204838996) (lf 135802505322663) (lf 135802505322663)) (node (lf 103971162662587912732344344) (lf 8707502788712033533960) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13798700558169410289718) (lf 9445615762534310641702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6509813789) (lf 116561923440716) (lf 6509813789) (lf 6509813789)) (node (lf 16980091053) (lf 1130484879860072462) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 8781623031379431981064) (lf 8523604055) (lf 8523604055)) (node (lf 141304224686305) (lf 9445777908613570691140) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1089541) (lf 3178761) (lf 9076861061328427384936) (lf 1089541)) (node (lf 15369281669) (lf 6641530511643681980440) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 1130485979774369812) (lf 12819226783) (lf 12819226783)) (node (lf 17248821465) (lf 8707529812508821061644) (lf 17248821465) (lf 17248821465))) (node (node (lf 42333143932939) (lf 3195205) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 7896107270340352737310) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012041) (lf 792724804284579878) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 6789194534027151147028) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3391869) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 1130534362850115672) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363505) (lf 7231871364596804927524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094462613) (lf 123156845821996) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 1130500272620437512) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 7969669054559328321544) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 9002893910262034235440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 7896071238244798824472) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 1071941933398343700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 8707745985290935238668) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707914) (lf 3424597) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709976289488437388) (lf 7379508371979579588652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 828759098861748272) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823917) (lf 9076680871163843870740) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 94568200896536) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1071986464089030764) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 7969876235535350530084) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 1130538755527983112) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 6494001586253917896712) (lf 1728667) (lf 1728667)) (node (lf 70927023792239) (lf 9445840948013237714992) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 6641602571436743295004) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 1130522263792844822) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7231916388498450808846) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 1153059505128341552) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 6494001593950499291158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 95667980976156) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1153059509825962102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 9002803832771928522790) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1130522263121756172) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 8560117987306438590472) (lf 16980386013) (lf 16980386013)) (node (lf 70927023611969) (lf 9445795916415010439224) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 9298239962830412316700) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 1130504672546062372) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365787996326) (lf 9076842997451894620174) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369155862660497452) (lf 8855301942174068244526) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916691) (lf 1130531062973005892) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 8560172038198548529174) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410071) (lf 109961766567966) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 9445372551661757775880) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310323415) (lf 9002983976757023670310) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 4362313753) (lf 138552156323916) (lf 4362313753) (lf 4362313753)) (node (lf 4362592303) (lf 1130494775464869902) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 8707908112678497615880) (lf 1843423) (lf 1843423)) (node (lf 1157564759124345056) (lf 9445795923012080205892) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 9445840959008353992772) (lf 155653)) (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1130511268139532302) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 9076861008551869251592) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490135177) (lf 3359035) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1044925283906158628) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 7231799298206673846292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840616371656237074) (lf 3195253) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1098986071620747332) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 9076770944255903072278) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 131951999451166) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 698136016694919176) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 7231790284410349322248) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050111280365750) (lf 9445831935316424818726) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 9445831973799331790956) (lf 1409392645)) (node (lf 1324114369164197927) (lf 7379472332187444281368) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4362543153) (lf 792718756500865044) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 7969741114352389636108) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 116558836432926) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 972868789379727398) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 9076590799171296296980) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 1089971177462849682) (lf 9298023804341949300790) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311307415701) (lf 1153059507812696152) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347121) (lf 7969786163542802956324) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715094446217) (lf 98967723868206) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 972862740790706184) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 9445408580458776805384) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672121417788) (lf 8781623053369664536624) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532105) (lf 109961363914776) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620096901296) (lf 1153059503249293332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3178841) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 1130522265537675312) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 9002983966861419020308) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 109961363914776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1108015261108060268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415253) (lf 8560262117887677497380) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 131953475846196) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1130484879725854732) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 9445480638052814864392) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 9076680890955053170744) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 11208351879) (lf 11208351879)) (node (lf 15637815433) (lf 7379508363183486566428) (lf 15637815433) (lf 15637815433)) (node (lf 1026937276964839556) (lf 1130534358420930582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 909415) (lf 8707691943194918322190) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 131952938975276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843401) (lf 1130531062167699512) (lf 1843401) (lf 1843401)) (node (lf 140203907735727) (lf 7969786155846221561878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 9076428662987640897544) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298262528114529304756) (lf 9445561719338782097446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 855771350710796430) (lf 1572928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 1071941932861472780) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 8707745983091911983112) (lf 16980353229) (lf 16980353229)) (node (lf 116061638510497148122693696) (lf 8707836088069808390212) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 9445777919608686968920) (lf 1106053)) (node (lf 1315106069726666756) (lf 1966192) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575607) (lf 1062934733740933134) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9445804897225986129928) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3522875) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 9297933719155262193694) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012101) (lf 1130533259848810532) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 9076473705580984451092) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 105565196386356) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 1153029267149291588) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323242032) (lf 9076861016248450646038) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 48929945329673) (lf 95669054717996) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405154423445291032) (lf 698140414741495816) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311307448473) (lf 8781316786604770230280) (lf 119311307448473) (lf 119311307448473)) (node (lf 9372058511608756486326) (lf 8707691961886615994416) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 7379508360984463310872) (lf 12282355879) (lf 12282355879)) (node (lf 96718788228421268288241712) (lf 1130511268542185492) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 8560081960708442816524) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 9298239963929923944478) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 1062940781927301158) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 8560117993903508357140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140480991253) (lf 8855401025763917086774) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1130534363923857512) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952497) (lf 9002803831672416895012) (lf 17248952497) (lf 17248952497))) (node (node (lf 828746454143238280) (lf 112161863598126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 1062934733338279944) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 7231862342004387381256) (lf 1810587) (lf 1810587)) (node (lf 141304224653501) (lf 9076843016143592292400) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 15637815463) (lf 117657945423896) (lf 15637815463) (lf 15637815463)) (node (lf 46734412128261) (lf 1130494776001740822) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3473755) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510375) (lf 7527136367765052981292) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1130533260654116912) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9003056024455457079316) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421443301511) (lf 123155503644696) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 9372026958916594040896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1099009161364930670) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 9076861023945032040484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127663780156267462668) (lf 105565330604086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 747682759690207244) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 8707655911099364409352) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 8781623057767711047736) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188963496369373188) (lf 3244337) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044931881714614408) (lf 105563585773596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 179226167279622) (lf 1153006726825377814) (lf 179226167279622) (lf 179226167279622)) (node (lf 843815) (lf 8707745986390446866446) (lf 843815) (lf 843815))) (node (node (lf 14161436819) (lf 3342697) (lf 14161436819) (lf 14161436819)) (node (lf 1450033) (lf 7822230230848925761582) (lf 1450033) (lf 1450033)) (node (lf 16175079629) (lf 1130537659237564472) (lf 16175079629) (lf 16175079629)) (node (lf 17114718439) (lf 7231952421693516349462) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551422750854) (lf 138548935098396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 131955623329876) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 6493893499862860808200) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975162423) (lf 8781532975879558823974) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8191210140077751713934) (lf 116561655005256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1153006726154289164) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 9445615746041636225032) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 9445705851019532632132) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9076870059731589120088) (lf 1204359)) (node (lf 15369347237) (lf 2080894) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 1130537656418992142) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 5534689831825006821388) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624270987) (lf 3522881) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 8855256897381701435422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 1130537657895387172) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 8707601874500905631764) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1062968269717995608) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 9076897045045469675542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155865) (lf 109962706092076) (lf 5973155865) (lf 5973155865)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (node (lf 977398781112287384) (lf 6493929528659879837704) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089211) (lf 8560172052492199690288) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 7896026202248525037592) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728441) (lf 1130531059751780372) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3490125) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 7084333445201925619756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052438445024641036) (lf 1130537658029604902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639757) (lf 8560172037099036901396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3178881) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1130538761970434152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 7969822192339821985828) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667656) (lf 1425454) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 1098963530357309448) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9002749773083725561864) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 9445804919216218685488) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 122887) (lf 3211559) (lf 122887) (lf 122887)) (node (lf 12416589989) (lf 139648178307096) (lf 12416589989) (lf 12416589989)) (node (lf 117111478853765) (lf 882790749182656534) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7231871352502177021966) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3408225) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 7822338316140471222316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663119) (lf 1130537658700693552) (lf 1663119) (lf 1663119)) (node (lf 9298240007367613317292) (lf 9076897043945958047764) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879239) (lf 139648178307096) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 116561655005256) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1130538762775740532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 6789194543922755797030) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990878240020267148) (lf 1490998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 828747552983023628) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 9445525674049088651272) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841345) (lf 9076843020541638803512) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188989885655097350) (lf 3473717) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1400875) (lf 8855392004271011168284) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 792723704772952100) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560262105793049591822) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3162479) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 8855256906177794457646) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 972885282054144068) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 9076626829067826954262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31337759301653) (lf 98966650126366) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 131956428636256) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565912) (lf 8781289765007005958152) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140204310421719) (lf 8560262118987189125158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 4362330137) (lf 123158993305676) (lf 4362330137) (lf 4362330137)) (node (lf 16980091037) (lf 698140415144149006) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9002983960264349253640) (lf 6376054815) (lf 6376054815)) (node (lf 141304224686273) (lf 8781713136357328388164) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 872488965) (lf 3211529) (lf 9445840978799563292776) (lf 872488965)) (node (lf 99517413499013) (lf 7379400274593406222360) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 738675560972320788) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 6789140486433576091660) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3227973) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 7896125284738862252062) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 1130500274633703462) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 7231916391796985692180) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 9298239976024551850036) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1130537661385048152) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194289) (lf 7969741127546529169444) (lf 16175194289) (lf 16175194289))) (node (node (lf 119307280507029) (lf 131952938975276) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 828747552714588168) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 8559964864919107715080) (lf 778323) (lf 778323)) (node (lf 70926889558125) (lf 9076680886557006659632) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 105563317338136) (lf 127005338427527) (lf 127005338427527)) (node (lf 9445602264933595545776) (lf 1130534358286712852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 9076680866765797359628) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 7527082324569524437036) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1130504673351368752) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091597) (lf 9445615752638705991700) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 95667712540696) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 9371846814931498893376) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986683991) (lf 1130534364192292972) (lf 7986683991) (lf 7986683991)) (node (lf 16577880243) (lf 8560172045895129923620) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 109963242962996) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 1153006725885853704) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 7231871349203642138632) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634747998) (lf 7969876246530466807864) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 15637880997) (lf 7527046286976412385308) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276964864197) (lf 1044920335768289302) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449944167) (lf 7969786151448175050766) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 131404458746023) (lf 8855392013067104190508) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 882806692436803640) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 9076545764274534137878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488007) (lf 98966515908636) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9372026963314640552008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 9076590809066900946982) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1044920335097200652) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 8707691939896383438856) (lf 15101304989) (lf 15101304989)) (node (lf 70926889525345) (lf 9445804923614265196600) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13490004103) (lf 3178809) (lf 13490004103) (lf 13490004103)) (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 7047159881) (lf 882795697320525860) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 9076861011850404134926) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369155863667154990) (lf 105564793733166) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16309215443) (lf 1062957274601717828) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 8707745990788493377558) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5972893719) (lf 112160789856286) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 139654889193596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 5534689829625983565832) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 9076770953051996094502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6509797401) (lf 139651667968076) (lf 6509797401) (lf 6509797401)) (node (lf 4362592287) (lf 792718756098211854) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 9076842994153359736840) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345024) (lf 9003083072441500418116) (lf 1157564759124345024) (lf 1157564759124345024)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 8707908156658962727000) (lf 155655)) (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 1130522263255973902) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 9445795890026731372552) (lf 2089183) (lf 2089183))) (node (node (lf 900803497552822404) (lf 3391803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 7895981169550786134046) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1130531060825522212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800392) (lf 7969669061156398088212) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 83418980840614172431630340) (lf 3277173) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 7084369478396991160372) (lf 12953460911) (lf 12953460911)) (node (lf 64327403610181) (lf 1130537660042870852) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 9445705825730765193238) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825410069) (lf 1294366) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 1130481580922486792) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 7969660047360073564168) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280234678) (lf 9445840942515679576102) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 9445840980998586548332) (lf 2483134469)) (node (lf 1324114368627269638) (lf 7527046284777389129752) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 70922862534705) (lf 1130500273425743892) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 9445480640251838119948) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3227975) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 1130522264866586662) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 9445525680646158417940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1062977065811017832) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248952553) (lf 8560081973902582349860) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280490633) (lf 100067235512366) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 1130522262853320712) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 9002983982254581809200) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 9298059816646293913624) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 738675561106538518) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9076842996352382992396) (lf 15906709733) (lf 15906709733))) (node (node (lf 1215988393071165446) (lf 3211609) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 34637770711055) (lf 9297969755648862617644) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480325) (lf 1044931880975925296) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 9076770943156391444500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87421443301523) (lf 112160387203096) (lf 87421443301523) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 1108015258960576620) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 8707836070477622345764) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269899) (lf 1474612) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 698140415009931276) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 7231916385199915925512) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 9445615772429915291704) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 8855247889082935050268) (lf 15637880969) (lf 15637880969)) (node (lf 6912925769) (lf 1130537656955863062) (lf 6912925769) (lf 6912925769)) (node (lf 7449927719) (lf 9445561706144642564110) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3228009) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 9298239971626505338924) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1974473) (lf 1062950677531951160) (lf 1974473) (lf 1974473)) (node (lf 17114718443) (lf 8560081966206000955414) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026205551489900690) (lf 123155772080156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669479) (lf 9298113888429124780108) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 5460875831733246869512) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041811574325428) (lf 7969876236634862157862) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 999886538786652302) (lf 138551351017536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 1098963530625744908) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 8781532959386884407304) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002353) (lf 8781623064364780814404) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8781713147352444665944) (lf 1138821)) (node (lf 1315106070263537668) (lf 138554572243056) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575599) (lf 1071941932995690510) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 9076897037348888281096) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 1071946881670430756) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 9445408587055846572052) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235091) (lf 3277175) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 7822320306140008218676) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762089264516544363790356) (lf 1153059506470518852) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 9445795897723312766998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846101) (lf 98967589650476) (lf 48932092846101) (lf 48932092846101)) (node (lf 1405158271937331224) (lf 1130485978969063432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709622395033) (lf 9076464691784659927048) (lf 123709622395033) (lf 123709622395033)) (node (lf 1024123) (lf 9076626843361478115376) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 98966247473176) (lf 11745419399) (lf 11745419399)) (node (lf 106115691389105) (lf 972862741596012564) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 9445525676248111906828) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1130533259983028262) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 8707691946493453205524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1099005862830047336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014896) (lf 9076590807967389319204) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972861642219094152) (lf 116559910174766) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 1130533257969762312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 7969732104954111623176) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 9445777897618454413360) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 73735) (lf 3309861) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 123155503644696) (lf 12416508041) (lf 12416508041)) (node (lf 11953940561512800755716) (lf 792718756635082774) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443613413) (lf 9445804899425009385484) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3490139) (lf 10671480971) (lf 10671480971)) (node (lf 97318524510351) (lf 8855301941074556616748) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 1071953478740197424) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9076843000750429503508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130537662861443182) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936101521842143284) (lf 9445795905419894161444) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 103914386137229) (lf 109963377180726) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 1130494775330652172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 8781442887394336833544) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 9076770962947600744504) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 7822320292945868685340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 179227241021446) (lf 1153059503383511062) (lf 179227241021446) (lf 179227241021446)) (node (lf 16040927463) (lf 9002893891570336563214) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079625) (lf 1130538758749208632) (lf 16175079625) (lf 16175079625)) (node (lf 140203773452463) (lf 7969822184643240591382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 9298239993616737894484) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 7231763262812585050120) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975031351) (lf 9002893904764476096550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612377) (lf 117661166649416) (lf 2080612377) (lf 2080612377)) (node (lf 16980091061) (lf 1153059502712422412) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 8560262102494514708488) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 8707908145663846449220) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 9076897081329353392216) (lf 1204363)) (node (lf 12148056197) (lf 139654889193596) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 1153059502846640142) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 7231790286609372577804) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 100066161770526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 1130538757407031332) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 7231871355800711905300) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 9298077846437966217268) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1130533263338471512) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194345) (lf 9445840933719586553878) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846089) (lf 112161729380396) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526455) (lf 1130494775062216712) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905540248) (lf 6789077433839769534472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 8707746005082144538672) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 100065759117336) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 1062934734143586324) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 7969876222341210996748) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095354028164) (lf 3539277) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707709976289488486540) (lf 7527055302971760164908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1130538757541249062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639725) (lf 8707745989688981749780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830433718291) (lf 85772107743256) (lf 47830433718291) (lf 47830433718291)) (node (lf 93091568025198314593337364) (lf 138550679928886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1153049058358591592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 8707691955289546227748) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850651272) (lf 138550143057966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 1130537656016338952) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9076536749378697986056) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 9076897059339120836656) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 11879620745) (lf 86871887822876) (lf 11879620745) (lf 11879620745)) (node (lf 125907571875973) (lf 1130511268676403222) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 7969741115451901263886) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 8265060173910305767468) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826959) (lf 1107982275759226928) (lf 1826959) (lf 1826959)) (node (lf 1957999) (lf 9445840932620074926100) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 86871887822876) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 8855401035659521736776) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270019068054) (lf 1153059509691744372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664461493) (lf 7969786164642314584102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873428) (lf 138550679928886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 882790748511567884) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 7231952413996934955016) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 9445777902016500924472) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1188989885655097348) (lf 3359031) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3154485291) (lf 116558702215196) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 1130500274499485732) (lf 5973286981) (lf 5973286981)) (node (lf 16040911015) (lf 8781623034677966864398) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 3244399) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 100067235512366) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 1130522266879852612) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9445561710542689075222) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 100066161770526) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 138553498501216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691760790363645214744) (lf 9002650693891923230728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310421687) (lf 8707836071577133973542) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6509813785) (lf 131955086458956) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808193998979228) (lf 738675560569667598) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523603999) (lf 9076770936559321677832) (lf 8523603999) (lf 8523603999)) (node (lf 141304224555201) (lf 9003074065242245660740) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1409359877) (lf 3227913) (lf 9076870070726705397868) (lf 1409359877)) (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1130493676355878932) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 7969732107153134878732) (lf 843877) (lf 843877))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 8855355976573503766558) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 1130504672680280102) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 7969786154746709934100) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 1108004263508508699) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419347177) (lf 9445480653445977653284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462601) (lf 1409068) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 1130504670667014152) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 8707538817509052563464) (lf 778315) (lf 778315)) (node (lf 114852675792889672658419804) (lf 9445615768031868780592) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 7527172385566955733016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620231151800) (lf 1098963531162615828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 8560262104693537964044) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189316623) (lf 7822230229749414133804) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 882802294390292528) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 8560262109091584475156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371475) (lf 98966247473176) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401623) (lf 1099008061853302892) (lf 5973401623) (lf 5973401623)) (node (lf 16309182643) (lf 8707745998485074772004) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 112162266251316) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 1153059502443986952) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 7969741112153366380552) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 8560172056890246201400) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 10134560903) (lf 10134560903)) (node (lf 15637717129) (lf 8855211860285916020764) (lf 15637717129) (lf 15637717129)) (node (lf 954875284611965060) (lf 1130531059885998102) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986815079) (lf 8560081961807954444302) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3309923) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 116559775957036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679561) (lf 1130511270958104632) (lf 1679561) (lf 1679561)) (node (lf 16175194343) (lf 9445480645749396258838) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 105563585773596) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 138551887888456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 6493884492663606050824) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 9445525690541763067942) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563215) (lf 116561118134336) (lf 2080563215) (lf 2080563215)) (node (lf 8389107757) (lf 1130531059214909452) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 9445561702846107680776) (lf 14832804045) (lf 14832804045)) (node (lf 70926889525313) (lf 9445831945212029468728) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10268778629) (lf 3211577) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 6420241643651337650206) (lf 11745452171) (lf 11745452171)) (node (lf 5973286921) (lf 1130511269615927332) (lf 5973286921) (lf 5973286921)) (node (lf 13282160193960349040712) (lf 9445795893325266255886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465157) (lf 3408241) (lf 29139004465157) (lf 29139004465157)) (node (lf 1369155863667154988) (lf 116559910174766) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14430134419) (lf 1130533261996294212) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 9076680872263355498518) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759301641) (lf 116558836432926) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 96767426125872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 6051198663690790535176) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 9076843010646034153510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6510092317) (lf 131955623329876) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 1130500273023090702) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 9445777875628221857800) (lf 15101321375) (lf 15101321375)) (node (lf 1157564759124213952) (lf 9076870048736472842308) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 8781695132953935151192) (lf 155659)) (node (lf 1315079681447600132) (lf 1753174) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341871) (lf 1044920335231418382) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 9003083039456151584776) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8855211861385427648542) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 1062939679260966939) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551784008) (lf 8559964871516177481748) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 83418980840616371656237060) (lf 3309941) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607919) (lf 7896026217641687826484) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1107993270875504708) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186161) (lf 9076843001849941131286) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5972893717) (lf 138549069316126) (lf 5972893717) (lf 5972893717)) (node (lf 35737953542169) (lf 698139315229851656) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493385) (lf 8559955857719852957704) (lf 123709622493385) (lf 123709622493385)) (node (lf 1112522164304265398) (lf 7231952435987167510576) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 9445840985396633059444) (lf 4630618117)) (node (lf 1324114369164140550) (lf 94568200896536) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8657575993) (lf 1130504671472320532) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 6789194529629104635916) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3260743) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915728511117) (lf 9298122870339612098590) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1044926383417786406) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 7231952420594004721684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 8855337975369133785142) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1130533264412213352) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314353) (lf 8707655926492527198244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119309428007061) (lf 105564793733166) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 1044920334828765192) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 6493992579054663139336) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 9076770958549554233392) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1006706695) (lf 1006706695)) (node (lf 12416589991) (lf 116558433779736) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 1130493676490096662) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8781713105571002810380) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215997189164187654) (lf 3277145) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 61026049777679) (lf 7896026213243641315372) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 1130531061630828592) (lf 13758931085) (lf 13758931085)) (node (lf 139104127393965) (lf 9445705824631253565460) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 131954281152576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1130538762238869612) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 8781623046772594769956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 7969786148149640167432) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 8560262128882793775160) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 747680011046158471) (lf 3178801) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 828759099600830600) (lf 98966515908636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839069191) (lf 1107970730551590934) (lf 5839069191) (lf 5839069191)) (node (lf 974951) (lf 7969876223440722624526) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 3260777) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 138550008840236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974497) (lf 1130533261190987832) (lf 1974497) (lf 1974497)) (node (lf 140203773485231) (lf 9076590800270807924758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026202252887867526) (lf 131951865233436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 131955086458956) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 5534662808028219293704) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 139650862661696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 1130537656284774412) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 9002893888271801679880) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002337) (lf 9002983993249698086980) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9003074076237361938520) (lf 1204357)) (node (lf 12148121765) (lf 139654083887216) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 1130534357884059662) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695256) (lf 9445831918823750402056) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 7084369466302363254814) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906181) (lf 1130534359360454692) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 6493992585651732906004) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3342711) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 109963242962996) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632852) (lf 1044953871208480856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 9076870023447705403414) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 100067101294636) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937314840) (lf 738675560167014408) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1008925627905638600) (lf 9445399573259522048008) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1040507) (lf 9445561724836340236336) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3391763) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 7084369463003828371480) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 1130522263658627092) (lf 141300197744817) (lf 141300197744817)) (node (lf 133056612319460) (lf 7231952416195958210572) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112711552835717) (lf 3440973) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 139648580960286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1071947981182058534) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 9445561709443177447444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 9298122883533751631926) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1130537662458789992) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 9445525689442251440164) (lf 1990771) (lf 1990771))) (node (node (lf 972878684850667668) (lf 117659421818926) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 1071941932593037320) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 9076861030542101807152) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 15637880999) (lf 131951596797976) (lf 15637880999) (lf 15637880999)) (node (lf 11953940565910847266820) (lf 1130500273559961622) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676933) (lf 7231799294908138962958) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155303) (lf 7527172396562072010796) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1130534360165761072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 9445777882225291624468) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171548823) (lf 1245208) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 139650862661696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101266) (lf 1130538762373087342) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104664576213) (lf 9445804912619148918820) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572181645) (lf 116560447045686) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 792718755963994124) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9002803816279254106120) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841393) (lf 9445705844422462865464) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1188989884648439812) (lf 3391797) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432230536) (lf 8855355975473992138780) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1468229559387750406) (lf 747687708499165220) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16577798375) (lf 9076680867865308987406) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 7084369475098456277038) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429390024) (lf 1153022670079524920) (lf 131956429390024) (lf 131956429390024)) (node (lf 16040911023) (lf 8560117995003019984918) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 94568603549726) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 138552693194836) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 7969633025762309292040) (lf 53332287234073) (lf 53332287234073)) (node (lf 65427854778423) (lf 9076680881059448520742) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 4362330141) (lf 1638472) (lf 4362330141) (lf 4362330141)) (node (lf 12684992669) (lf 698139315632504846) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 8707836055084459556872) (lf 6510338079) (lf 6510338079)) (node (lf 141304358772929) (lf 9076843027138708570180) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 80273610948740) (lf 3547567) (lf 9445831962804215513176) (lf 80273610948740)) (node (lf 15369412773) (lf 6346382606463792283672) (lf 15369412773) (lf 15369412773)) (node (lf 17114325175) (lf 698140415546802196) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 7969660049559096819724) (lf 17248821469) (lf 17248821469))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 105563719991326) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270217) (lf 1153059504323035172) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 7969741118750436147220) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1071975468972752984) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952559) (lf 6494001601647080685604) (lf 17248952559) (lf 17248952559))) (node (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 792718755695558664) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 7231799291609604079624) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2056427) (lf 8781532981377116962864) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 7822284261949826400280) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 1130533258775068692) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 8560172032700990390284) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 8855220876281263800364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1153059504457252902) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091621) (lf 8781532965983954173972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650343447) (lf 86871619387416) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 139650191573046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 1153059508886437992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 9445561718239270469668) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 139649654702126) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 1107970729612066824) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 9445471630853560107016) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 9445831940813982957616) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 15637815461) (lf 6420241642551826022428) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 972862741730230294) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 9445480641351349747726) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3490145) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971407) (lf 112161729380396) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958031) (lf 1130538758212337712) (lf 1958031) (lf 1958031)) (node (lf 69826572574767) (lf 6493992586751244533782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 117661166649416) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621101206) (lf 1153056754939986038) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104664330421) (lf 8560081975002093977638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873420) (lf 139650191573046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 972862741059141644) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037)) (node (lf 70927023743041) (lf 9076861034940148318264) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10268778631) (lf 3408183) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 828752501791981604) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 9076770939857856561166) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678124) (lf 7379562416274619760686) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309199059) (lf 1044942876092203076) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 7969876227838769135638) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910025) (lf 105563719991326) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 9076437670186895654920) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135805995245751) (lf 8781623047872106397734) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6510092319) (lf 1671244) (lf 6510092319) (lf 6510092319)) (node (lf 4362592311) (lf 747682759824424974) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 9445705818034183798792) (lf 15101321431) (lf 15101321431)) (node (lf 141303419248833) (lf 9076861041537218084932) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 2483101701) (lf 3260681) (lf 9445804952201567518828) (lf 2483101701)) (node (lf 1026919682631049348) (lf 86871619387416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9371810785588483047582) (lf 747682760227078164) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 8707601870102859120652) (lf 942181) (lf 942181))) (node (node (lf 9887797112474035109892) (lf 3342661) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739125901) (lf 112160789856286) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 882796796832153638) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8560081965106489327636) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 3473789) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 139650057355316) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 1108004263844298840) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177961) (lf 6789194542823244169252) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280507017) (lf 138550008840236) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 882790748243132424) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 8781325793804024987656) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419772) (lf 8560262124484747264048) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 7822320290746845429784) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151792) (lf 1130537656821645332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 7896017206044386557996) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 1130511270421233712) (lf 13758980237) (lf 13758980237)) (node (lf 132507057627309) (lf 8707836061681529323540) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 7896161332227578953792) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667603) (lf 1130537662727225452) (lf 7986667603) (lf 7986667603)) (node (lf 9224480056519836713138) (lf 9076680879959936892964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 116560312827956) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 698136016963354636) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 8707610875103090622472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 8707746009480191049784) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 11208302727) (lf 11208302727)) (node (lf 12416589961) (lf 94568469331996) (lf 12416589961) (lf 12416589961)) (node (lf 1026932878649892996) (lf 1062934734277804054) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 860263) (lf 9445525677347623534606) (lf 860263) (lf 860263))) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1843405) (lf 1130522266074546232) (lf 1843405) (lf 1843405)) (node (lf 132507192058031) (lf 6789194535126662774806) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 139651399532616) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 6789032397843495747592) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513849524) (lf 7969822193439333613606) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 86441664369572064459407374) (lf 123158187999296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 1062934733606715404) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 7969876220142187741192) (lf 16980353237) (lf 16980353237)) (node (lf 70926889394241) (lf 9445840952411284226104) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (node (lf 15771984011) (lf 6641602572536254922782) (lf 15771984011) (lf 15771984011)) (node (lf 7047028745) (lf 972867689868099620) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551800420) (lf 9445840929321540042766) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 131953073193006) (lf 11879702701) (lf 11879702701)) (node (lf 16309182611) (lf 1071964473856475204) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 9445615753738217619478) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 117658348077086) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 6124985639985762959368) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805189939383) (lf 9076861025044543668262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6510092313) (lf 1736788) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 1130504671069667342) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 8781713103371979554824) (lf 1827031) (lf 1827031)) (node (lf 1157564758318907584) (lf 9445804930211334963268) (lf 1157564758318907584) (lf 1157564758318907584)))))))
set_option maxRecDepth 524288 in
private def p35802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198402a8226a36303740b98353044e46be0a1883590ae0d3e47b883486970d3c1d8834aa35b17fc2a751ab822e178429851a98c0a1b843e250a9883642a20b4c48b0c921a4a0b2c169002605923b2c0e1024d1d7e3b286270ebd1b4e00a80a720b91b3e36986250d9d469e48f8861920221828d2c1d301c241728d1c65f0d05468632b821ea33f0dcc1b382688a37146c2df519d8d321bca8cdc08b01654666399875ca32f1ccc8cac6530eb907a61da83af0bfa07a28c9c0cd002d46460ab80e7069a0e8a8c7c415083208f28c6c657043e043c0918017014e118a8c5c41306e946260708162a30f188c31286f2a09b0b243c7904ca30b223447551838cc201648c0c68322ff2014470517d804a0a34105517b8e66459a8bcc0e1025945de04580d8a2eb17fc2df5173811602da8b2c7930f221ff23c4c7330ec11e163c2862b0f1141c60e090710b7d04460889164a2e319dc11e44b9881a12e20f3c60703cd45be1d983bb22db0c2421f516b9262222e1d68895111545a61ad88799256244443c51678ce61f0c3c151658bc240b2855c4192155458e3c1878106e615428b0c3670aa1075e0df81d6a2bf1034379515d811602d28adc1c5037e02d2481c9151205456626c85bea2af09e400b5155809a44ba8a9c355044d45462068438a29f013400f912ea29b2064402c805114211b28a5c66b08d9452602c846e920b212c47b8904a28f0c5c1e65145876a0f1c1575143807e04a28a0c6750c5d44fe113913da0a2206289dc0e90a8e140289cc3b50b7d44de0378847908e44d648a881a91cb2394435c90b10d544ce34082252263414447048679226219a897c46d225b01bc895c8a112262062894c27705bd449e675832d187d449648e88b9922222e247ec78d11f9448e2489121806a118288fc62f0f2a1ce42df511d891e1a4a88dc3f9085544662e3879ca22f00940168e14a22b244c450479f8f1a1e7a82fd05f13b1444e02e8084a223060c0bb818f1d01443e49b81ef12811e763c6879ca21b252449f813f126d305e60b8b8b02de2e1a60bc18302ee305a885c78d07b21e7a884c66d0d2544163ca9104a20f209c42451058e6a16fa881c32d0c724406014820ca1ff18dc2408682a1fb0e2c87dc851122621ea87cc2770122036287bc7570f6143d60708128817b182420e87c8817302e400680bca0af105482b50f38ea61d3c31750f187ba1aac3d150ef8382079a874c699026116662fd90e8897309dc18082e4896b12d42cc84b8a1db170c2b4860ea1d7173c35288fca1d31e4c3f790e788221f223d9c5e30f65110e25487970c0a1b943e483bb0d4104c63c887b10f661ccc326862e825704ac00781308883110c1d78440901300fc22e48078012202440350e5811e12fc05b50e3a0822342842c3012109438620d87caa1bf192422d50dd8dfe196c34250db8c72082a293c4f5025d146628c85270b7d436639990d786ce1e1a85ec0012179435618f83cca1a70c5c1bb50d1807e04b243ed0c110f9433e48988e0a19b0a0c18850cb81c2059a3e5c7930f9521fe47b887ea193010400b4c0f89ea16fa483c5dd0b7d20c648a883091e7244c479480d901a241a606cc0f181a16fa863d0c111c5431632b804108bd430e467889ca183245442350bf8e661e1a427c0e30799203e070803d068604b2167c80f109d02560e2809485970b3c16583cca17b18dc34190bba12a113a463c8f7118d42e63c9823d0cea19dc3e550b781c2058281ac5db206942d61f781d4a16704840888016a163043408d8016a15f18b43ae50ad84ee0b920eac5e103a942ae30381c101ae07a284fc1bf213d42a63c986050de21f2244dc89b104f242c41350a787ce10fa84ec1bf213920ce47b883291df242c47750a58e661d6a851c3ed21431e443d948c1922a226245dc9271175217e48d885e917f23644604811902222fa849c1bf2125427e2f2909d87ca075a84dc89d119e213284cc5e3099d40de2f29036a127179c8495097800218dc2268683212b226448a88e2a1270fcc0eb5091860a420a47dc8fb0e15423e43889111239423613b82e08d8b19bc349421384ee1b1410982b0a117191c3ae862b0d2542263ae90698c461e0a492c6730f0523ee492892711f523fe83486a7123e1c2c409c81311fd41a61ed9068a10f410448b508587c610e2841c3a1087142061ce903aa0ff0f04174507d815a075a83dc277056941e605f82e8a0ef1e441f886c70f6941d6832842aa0e7083c1f482aea0e303a40f3486f923621ba837c4f30a8541b6057821b056d41ae3538292a0d3174c35387a2a0cf09dc1f483cca0cb2464447506387d6418608a902ca0bf250c0fc895ea0bb075c0e983eb0259416e1cc81b2a0b304740da5057838205340f350558ca61182829c84520a3244c4284893926210ac40bc8171125236e40288db0c41413682687bea09f01dc0a881b2a09b24b4432c90110c9412e20d840d0ff541260708016a08f07040f4504589ea14c247ec70b0f4623f448cc91b123120f6493883ca08724bc420c8d9108141064938924a07f0ec41bb503d873640ee1f08438a0731884470891311b540de0df80b1206b0fbc0eb4815902a20e2819c99d013627da0eac1bf022e0752818c62d0c5207040f3814f205f05343c3502d837e0752815c083036940a635083c70b7d) (ReplayFast.packedGroup 6 0x1ab637d86ac91bb012c90448d980b2488a46bc0592479233e3c690f0919b1e4487b48cb8c924472464c5e520f91e963c687a4839706e40e541df8376077a3e0c78f0f811ef63c787bc8f771e3c3dd421385fe084a3d0c78d0f411e8e3c687a28f7f1e3c3df48958902433a41dc895107520be46c882e9167236446b488d91b222ca411c88d1045202e467880a9153233c454482d919e20b2458c901116121c648888709007246c40140df9236037a456c91b11592216493888490eb249c43a488791ee2432421c90b1085209648a88248013244c004462191ba18822d0c8cb0b41221646485a0905f23342d043ad910e0eb2401c8850759037e41780de8013200c004480b9016002291ac1bf246948860299220a41f0164907437188fa0dc28bec63d22f946a63c991a8a29701648a551178052445a3d9c7910f6542162069084a1cf1e4c8735035837e40d2076c1c301d91cfe3ca873e8f8b1e4c3e247c78f261f1a3e4c7930f9107460df81d083a706fc0e941d9837e0762350c7970d411ec63c887b08f5f1e443d747ad8f221eb20f2c1c103c907ae0e081ea83c707040f147b58f221ed2934c60524d102f63c980bca0ef178c83b52b7898e117a95ac3c107760dda959c1c912d14ac632f91e108d14abe27a854ea55b051400b52ab864a1d9244ec481113944c63309131044d0ae625585be85670acc1d982b8a537120494d52a98112031a867c02b2535222634c86c890a3197c42890cf2345132e32784ca907320e41d688d911114a9e192812c914316942a7485190a22284952c22708de0d4429c8166906f1cc42a08359106d4a2e339928aa2670afc37f91328aaf197c2ab52a38cbe45fa84ac6990c5d227601590ff212a4a6a41bc1430ee2227441b52a18cd244c68988682a53f477c340529d8c6e468a0f3c2330456079a369c5e50da522de48d88b6a53718dc8e952998a762d5a410c8cf104201ca94bd1050b7e14a6074850083cf45dc8c781e68a3714a428d5295858e0892949c6350d054a46330922e859b1a74166528fa4420b1c900528d8cbe4532945c7c30f014a26032837322e1484e3269212a50f197c2365285803a062c0385283819e005a940c53d08dd49fe29181a70b2549f63309208a4f7023c2df52798c6e196c37f8680a4ef18d48d1521b8e66194c90d52758d3616fa939c18300e149c63dc8b78a4df1e6c5bb526da12a468a935c64d0d321e9c36451859046461434052698de24382933c7050d01499689a807091bf44f4035485b90b6188444688dea4c7145c2df51b180aa46c287dd0fb071949862b48a46a42f01ac41088cf1102485a476c91511d9497e25285bea4bb18fc285874aa4b70d5487e86689053244c41448f5921623d2356c28b0c7612c43565259830601aa92bc04d02e203748d7525590ce0be2915c1a1245546be1ac8541235e483a929c5210b2523e636c885b111a23e2905c649241549461988a2ca49f19a4398890990b61d2c4468908a49b2144489887b249705e490b52498f362d32905c5232415220e49388830759491e20887ed087d49163998780a4870c941c752418c8a1a6438686cca47f0cc42858104a47b0d4c907523b834a47f601880848aeb228448988c30ae928c602c91fd241d14de0bc8a308a6714cc2d28536a3ff01648ff523980b219a48fed1fd10b548de33790be914b031c41588a4a46b17840e952338b6a16bc2a742fb844a0bec433c86710a148c61d982dea45f0d4c113522d8b6a153a265c03b099548ae2a5836702c947fe8fc91e70cd123160268899a3fe01c22bcc8990a0e245446285788d5b1a5c35652298e760f32913c5390f09079e0f39176a44b13e42df522386b2472490791e7a3ce22a2265c4cd08bd130626584c10b7d47b68f688a0a443198c23642cd859a0a6c90fc09105014876026846c86e301348fc436b86d60dc41e6490f832201ca44ec88d121d2036406889ca43714ac1a08760a433005405d5153809619a6334915280eb1a64366407380e6000403a51db8042113a865c199219541ce8ed87a704ee41cc3af521788460e3290ac66b22a947668ec86c8a4271ccc3d3875aa26b44d444c41cd839a04ba908c02123ad482e01f920aa41f19ac113520d884a0bea905c48f08c144fe0be8353227e01ca904c2bd0449481e335822708de48161a892038a721e1a900c8a923ce08928ffc82323fb2234455914aa3f714f423551f98cce14ec23751f7883a182487751f591d21a0a475c8eb10b547ce1a9833123e343f48d951ef8016194c2908460a3db244c40c8070a3d7148c0944299854e0a641e645578aae216a41ac525068204b20a0c17906a6050441a8226a3d31e143c386730b31479e4678858a3cb18b437951e38c661a0a2a4c5490a8f151c2df51e18d06477e88a88e0a3bb0afc11251db8f4e1b2c8ecc62d0eb5475e31f8505089d155e44688ab08d915562aa85ad0aad475639986530c5d474e283844ea3a3194c2909122a39f01240a1800300e147360bb8070a3970d648d948eb911a23ac33f51c98cce150423751c7a346013447491c580e20dee467882086f30de41dc837aa38700bc8b951c18eb60c6c3af51bf82ce003c04251bd86aa089c898868481870af411280c323772154415c90b105546e6007800b02c146de0058162a36b089489e8070a367)) (q (ReplayFast.packedGroup 6 0x195c2468461256e392c91a81c912bd28ce240909a90fb0cb4881814390fa0e3a06dc051057a198417d404f9e16036c73d804f262e392c808853d028628cc7bf82512032090c32f847b1e9611bc31c92da946714f4027802f054e3ebc15e866b14664064903853d08de11d4948cff70c924ada519c66b08f64804237414388e63c2c29e8e7b009e126480c865f08de22a4474848d21fe3fda06dd3171c963c2c80880db1e96050c2398a331efe094480c863900ae14f432f92db08dd28ce041847300aa088406d8f4b054e3ebc5198265203218e481489ed89ae40720a1d0111e164c5c72581431fae099480c855508f621ee29e89ec83cf19b4962414380b600bc0428f0b01b63d2c0a1887b10fe4144473930903ce4064128920f1efd079e1bf8f4b00b60a9c7d78d430cf618e413481e7261a4a4480e530980b60a9c7d7835106a63dfc128930d2032407431c92918dfe196c33f414382860d449488353203209447bf529186fe05b47a5805b005e0a9c7d7867b0c7209a4986901d0dfe196c33f88e32182440c7688423071e0cbc81090551fee11d498e4143854e4c247d740db8116016c12c824304ba3f5c7bf901903020154330929106a6215c828834f11c243fc7fb90c901b614f40a153179e1640441538faf262e0964121825d1fae3dfc80c805525220d4c42b887f2613108c9845317812e0a9c7d78f4b05664b76143899ca137190c105909b089d25e64f68943027225e2863c2651fad28761f184390a6f0eec15a42a7a5ba0a9c29b8ed104c6097c12a90191fae3d2c3309103218e4c5a153c2a71fee098c23b9018854f0a9c12a8f4a854f14dc7688473143a097c7eb91d120420cc41538e7b00a200a4320820d108a414496c9324a6534adc72552d9a6364a4402e8f0a943b4044131847b203114de50e9011034a00c41248f7f25b248ec12f805d04c609547eb83791e1640647a588d70c72214c860853708ee3fdc82a85232042117419784c7041a0094725453786a614da96cca1d092e404250ec031054e39ec50e8f0b00ba065c0708053010a11cc131824904aa40647bf8f4b0c72214254cd0c1041928ce2ad81330aaa14f47bf8fd706f206041a98a32943b4c9429e855b026615541538e7b03ba05ec23d8a99257a020c50e4a99a57a2a62153c26320320a9c7fb8477054e4b647fb5323a5c22112153c26320324c8c1248f7f054e11cc9719316854f00d412a8f4b04c640641538e4b004a18e412f8fd704923dfc02d808526523b4482a819720423c2c1978055041a414c948532984be3f5c131901900b609247bf931b202209547a5932322064304471847b262d4c6e01a808502da474491d819f26354c9e419884aa5b34b64992c26320314c8e33092dca6431494096531f8c32409298dcf0b1da247cc81052c9822a0fac2f2902c854f022c02d84d7203a196c017931b04aa4b247a5931f1fee131c8e1915d08ba005c1538110a63f11dc98ec02d0c721a0447188c12182113410584af0506470a98dc473091a3fdc96cd2d925c24b761248f7ea5b318dc96c52c984923dfc33082551e96097c7eb92c908e612347fb92e111c24b72964c4d7203a1bf481286f525914c6644e8ed0a59300bc02d8085259211ec23b90111fee186426384eea5934b8496488451e16440c0cb8ed0a62f09547a586390d054a9e016844f041a140c9534877903620648609051041a082c112822707ae0cac13a83ff100621dc1ad531580964a12989c66b00b20afc92d5311940e2824987c55d13fd4c3616e867504794c2e00b815701b14c260c0838ca4c7147c931528180ae4a02983c39708714c161e6829f853e4c0e34e92f8875b0a5443083ac914b014c91082c11149252629e8948a6030c5c1a252ff8aca281a97ec52b08c54bee31486c8a5f3023414052f787ca0f843b252f5881e10fa44dc63b0112009c14580a111361132979c40f234925260c08948a5e3105c1e648a7a3f214ec45352ef8bb21eb2976c35f02cd4bae02a9290a5d30d0429645798af22252973c5d50a5d4b969718684a59b197c96652e391c24b8688a914aa3c3197c236863723c14b7e3049046a5bb18dc34152dba22a4b6647091a2a3ab1a648ea52d78c6e44c296ac63f089d4b4e11391e708dd4b4601a864908bd46ee15e91baa59f0f9481652cd88da477c34248a7914e231c2bb52cb882a078a964c353146127364e6813f13d94b1e18c80eca58b1c4c34952458cde4912961c5e503a54b0641480c48d0f117c22e86530a611a16343861d0d094afe2fe81e48cfb238433e50558a564152253c4a701294af630381e4a57701748d750bba54218dc01590baa4fb014493e52b98cc20892950c6370d014a3e8f3920ea4cf014c911525ba402452a91ec64f08bd488e8a5866b240f0af490051c78fee11028dfc5fd208d46f62ed81d2a377031c8dd8224a36b181c20e9046a35f058c0b38415234b181c82351918c8a1a4a8b1c059240d41ce3269072a26703848c8511d8cee458a0a0c6610281030e02880c2a1ef01848df50f18cc246f2875c04b2369433e23f91c6a0fb06fc8d2506b8f1a43aa82ec1bf20b923fe3c688fea053198489949278c66499a48dc66125412456331928e9227012c92d491180b246ba486c7972051242e1ee906a906b069c41a490188f649da47bc04724f9) (q (ReplayFast.packedGroup 6 0x11fc80c5025913240640008e0308fe409298fd31f041949ce41088e8a3eb0dec8fa525984823f5a812c0011c06013480e88992032196c92c8019007600e401b8ff71e963b4431b929f0002380c026902506f649ca812c8992032407437e90250dfe3ebc37a863710b2213499590db1fae0a0c21b8311048e0aec95c8f7ea4b340740008e03009a226480c865b24b211b299bc523101149660008e03009a22ac454882311d201bc44c90190002380c00f8021003a3d2c7fb8ed10cae131c9998463091214ac8088901204127b6324848b2665226644c8faf203a0004701804d266e27b423e84791c9640447fb801b24163b4492c881b1032430482891dd1efe09147a58287040e0cb499cc24f1fad49669058ed10002380c725801b24b14cde80e88991f5e4cdc9898f7ea66f407433180011c0609148a78f4aa66b00fc82a533380764ada998c02122a9168625b88b10b414cbe1228f4aa64f0cbc993532d8c8e1a4a992c0011c0601bc035819503124044768920b225f11e47fb4899a03a2264725825704c2092c7a58fd71efe199489784730002380c00d93251a8e350c23e847920223fdc9058ed1065a0624035881b10324304828820d245e190478590210a42437c26184bb0a92163c2fc9296a25f092c7bf80011c062264725801b264a44ba994c643089944be80e8665000244bc70153278c820832992c0011c06012c1258f7ea63f4c9c082531b8a0e426a880c0e121dd22661308fd72202092c7bf80011c06012c12b8f4b003e27b444c52c5a5c220624f6c0011c0627b423c803b1fed4a468668206a20300040c78e02a1ef120c80842a780360a9a4f6c0011c0611cc23c9290854f011c8f69220800344047eb80010cbe0a9a000d1011fae0004153c265203100064f6802f000244047eb82a71f5e43dc008805f00b63dfc73d927d10a6430424b82591e964b1423b8ff7098e117405b852305063b4401490daa58b00041538faf263643dc02f8f7f00b639ec93e905111c2125c42c88a9008a44047eb81a908de1a0429c8709263e165287bc9ed005e00048808fd703524b1404249eda2023f5c1268f7f054e3ebc87b8f0b00aa099480c866104b23d2c7258025050e436c4229051241239ec11282bf13d943de87b8e4aa633072404e50f7a2023f5c1538faf04b209941268f4b20323dfc31c8661262e2114828927d1cf6000424b90f6a613067c8894a178392285a94fd29f08d94b660289318a2034c247bf866b25b2440298bc025050e082a96cc00125b23d2c3208643262d4b6696c825d2031440696c901926123dfc1bf93251e160de491788532182440412e8f4aa2034b6480c800126523fdc8e8920b20423b441989100a6534c247bf835300024cac76881a502f228d2992d2d920320a9c7d793091efe00040cf8059264a39ec904885321824ca47fb825d1e964cac0168ed1041a00c40708325065e04b42929020a65700ac196820ca6534b6480c800123a2482c8108ed104ba0cc48808f4aa64b4b6480c800109364c247bf90f780b20174000819f054e3ebc0428019006600bc7a58e4b050e082c4229051222a483c1a890f7263b14e4238522f80aa48ba98dc0010c6e18d498bcff723a2408296cd3091efe19841538faf0002016498b8ff723a21244810863526364b6402d90511cf6238433f86f50e12409430c84ef098e392c98cc08923754c5e9848f7f23030164330863708ee4602984c001092e090c7a59309065a3b44000805f24754c26128901904863d2c31c931726123b4298bc2431e96094480c931900be440c425887f262e021298cc03500663fdc9868f4aa62f0a9c7d7816d08460e3a986c637218d4c2602f80011e96094480c93092475431e0168477218e0832984c00108e612447fb91a3005a2a6447152c5892e0002472c2f911ca1a12952c3e920f5481e0a480eca2eb43044718680a18f430447191a2828723a4342404f89ea45d2000d011054e3ebc9038f4b0002006401a8031005e3fdc7688e4b08ea141c143909a800340440279207000240647a5805d054e3ebc0a1847308ea02147fb81970c92118476892b71c960acc91a8287146707244ab4143a022013c903800120323d2c1538faf028618c432186411fee408424992c520aa09447688f7f005228cc991820694670a1c9944143800240647a58143261a28cc7fb80e1005a3b448e9889f059e083419690c68287000480c8f4b054e3ebc19292a502da065c0ce8ed11fae00a4211814304194b6e02c91dd8cd64772952c05d010a09442498f7f1fee00b4991820c94670174984885311464c347fb802d25b6227c167820d146609447bf80590cd64a92519c197033a28ca986c493258a26ea984c05d1182430496d8ff709264b14042820d032e00a476852db805a113c28185071da2065c09652c580ba124c0428265032e28ce7eb832d1da100067a5865f08f618e451992c51fae1a0c47188e11182430488a91031da2065c07092a71fee0004192832f025a14ac8104001841a00042364a33854e3ebc00c8035006200bc7fb8ed11c96141c1438a32a58b067431c805d010a09347bf805908f6197c02e848d10a23fdc0709318a40f013c808825d2032481c1218f7ea40f00cc23d805d00b2481c768819701c20214428848d0c6e3fda903c0330cbe11ec077889d1fee) (ReplayFast.packedGroup 6 0xb547eb818902863dfc00e8e7b008e01ac40f887f254e3d2c9218ff72632095c80c53198002380c00e8661090a4552921c04124864682953c81b21820004701801d11320cb4881820d2032190c33681691fed496621783cca42f43ac42183091f5d43ae90b861d1da2000470182d51fae06240a18f7f003a39ec023871b10863ebc92c807121d6206c15d882521820c4414192911e960a8c725808926314a461968206a4b3210c7d78ed10e36485c0008e0305aa3f5c00e8e7b264a4064953881b1032095c86090511e96496419682bb25214c9623986310002380c31b86390c6a121c7fb8f4b20424d148085217a42e406476880011c060b549af8fd6a42f210c7d78ed10e36000470182d51fae007473d92a7103620648609051242e0aec92c52a78002380c0239324a4b3050c7bf80011c0639ec02392198cd60892421ced10002380c16a8fd70312050c7bf801d1cf6011c035881920a2080238dc8990e361c547d788432031485e18882570506082c7a542d59da20b5480c88431f5e050c7bf86610002380c00e8e7b008e4cf403791fb86f623a434190f78c72094c7a5501d8cae4072421c1431efe0004701801d1cf6011c93e885906f60b6e23f806e85ab0004701801d02863dfc73d8047113219b433582611f5e482442c837b00de11e47fb82058e2a05a2100c66b2411050e92c901902864ce20e6c641066601ac423820c8287073492c9019028600047018e7b26763ebc44c8675008e08147a5801f264a206c40e88c12182210c993902121ee3c2c0be82db242e3fdc192832d0c863b4416a8201025543de0008e03031e019492c90190002380c99d8faf040a3d2c00f8e7b008e4c9440d90c1264e408432388c1039a050c44c8675242e0c941968ed101c21a4c23990f71c964c5c321848b1fed43de9aa80371fee190c9534d478c06411a102d259048a40620e6d2592032050c73d88990cea05b40e68f0b040a3fdc1278fd7265e0b6e0008e030c92011c00f9217065a4c941978ed110324084905852b007e4454808846108e647ea102d259203200047018e7b008e081481093390002380c010932510364304993932e840b05b492c9019028639ec44c8675049e3f5c1228f4b242e000470180211cf6011c99d8faf02da226433a814324b2406416d806d103643041228f4b0c864c5c1028e4a8403071c0ee84230401081692c901926ae0c940008e03004239ec023816d113219d40a1925920320b6c036881d1086206c86088c1089e113428184af1a8e40448e98ed1006e09147a5820b0506081490c812e9a8f496480c86470286226433a8369892a1a4a16dc64708e61a4a16ac0011c060084281852521ee113a102d33b1f5e496480c81cd1e1605b473d81c703ba08042119338839b05b492c9019028600047018e7b26763ebc44c8675008e351c6a18065049e3f5c1b4823d048a0aec16d82d51e96007c035881b103a2304860886b264e40843239217064a0cb4768819b01c2404421182f5040a0a1c72593551fee120c2278503039a0f3439bc73706454d5601b852b002e118c053812ea42f0004701801f008e01ac40d90c1264e40843238819222a083430e86930002380c023836e86d3496480c816d028639ec44c867506d24cbc0008e03008e007c035881b1032430488a820d0c3a18c4349836f88e611b21b4c36906de0004701933b1f5e496480c824f1fae05b40a18e7b113219d40238d471a86485c1e682d5048a3d2c00f832f00d6408440d8819265a430488a847326aa187423653558002380c00f88990d3e082c98b828325f2392a90bc1470002380c92c9019049e3f5c0b68e7b008e485c9aa8ff7004201ac40d88c126ba3b44196932ea6bb0004701802103364044241844f26af190c997535587660c9492c9019049e3f5c0328649048a3d2c197832d20423b4401f852b26a9485e1d98325028e496480c824f1fae01940008e031cf64cec7d780470a06485c7fb8649048a3d2c1968ed1007e4d560e68017094e118a90bc3510002380c1278fd702da008490b41cd806e0732998c03b08b949660008e0308fe197c92c901126623fdc9aa801f00363d2c72584c726b94d5632f80011c064d4e23f9154a663197c0008e0308fe4cc292cc0011c0611fc32f8e7b008e453492c41438002380c73d80470dea4d549ab847f26a63d2c1208fd726c6050c80853638002380c02393531e96010432b9363091211829b1c0011c06148429190211da24d8631a935f803a0624867535d8002380c9ac85231da200748aa4143828649660008e0300de01cc00f819524b23d2a9adc639262d4d6632b804108c54d5e37a80011c063fdc2428021028601ba9aac8990e2a40620a1c37b02854d4e32f847f003e18e499f5351803645529a7c28107994d3634f8280a6774cec1259018a67739ec0008e03267611fc0008e03008e08fc7a5801f00dd4d2e0108070a6931bd4342533b8002380c73d804710324454000933b1c054d1e31686250ec14cee23f9286a3eb47d4812c01b008e01ba44cd33b1132409299dc001009a380a812c0011c06013499d80011c064094725801b00dd4d16290901d8082118244cc819222a4cec80e88992032196c23651cd8092006c8e653438092006c9a0c8e906f601ba99fd18500dd4cf6000847f1c054cee0008e031132)))) (q (q (ReplayFast.packedGroup 6 0x64019803d16fe2f04242868111d20deca17818904822f4aa17c04d00e150b64c281ed12d123362ef83ed119915d629d857523f150ae2b489eea853193c326852ca84f1784049808b0b7e0edc0eb5425a12600dc9f2542383fa07fc49a542182b2057400b540186865002a0fc6b70d5e18ba3aac7510eaa18baa0ec4150c06057c877541b8c56188c3b05419882a05340f154178c06053c0f254158c06053c87754138ca64cd42309411815a0762a07c57f27dd50364ae81f112ed502e207841d0ffd01d63888074a7171e343ee938aa8130fcc3d854078a8a16fa287c4f30ac2143a9d2c5e727494f962f393e4a80b18143e35403822a0d2a9fdc3d305da4feaa00c655043d2d562f38b54a7ff0e64118826685cf17fc26d42e385ce0eec17153fd822e48d29d3c3eb274d233e2e29357119d4fee13a8292a7f3139c3fd53f78a021ce41bc53f584560de29f9c7eb0dc64fa29c5d38b0f454fc6587838116514fbe08b852ea7db08ac95a82e0a7d7054c0d953e988361f229f3c5db20c52d5608a93e496a32b445aa86a916a14f961f9902ca7c70fcc84984c90f654f8620887ef27ad4f1e2ec93c6a38f0c3c8e353df89fa03b2848c40d21214f761f387f520414f6620693d8a7b70f9c85053d987ca42423e0c5f508121db43e053d787c20e7421e53d585de09d4354809b05254e769ce891ca7a71b5c3dfc4090bea1efa9e8c5fb0c354f3e20887e908794f362558094a74f04540e8483b87b649943a3883b12464e9a9e5c7f50f6242849e4c64d013f027c36653c78fea42828f2c62b23c94f162e787a29e1709d478553c381ca4f0639c8500a77f0d8c03290b6a77b0bbc9b353bb8e76380a9dcc3e10879410e0ee8f0c8f8304fc3e0904303bd2176441885d05214ede30290e686570cac0e552438baa490a25bc4b70b3a183a9dac3e508794ece431881503954ec63f9830f08814ebe32a86510f694eb6182843ea7571034183843ea75309d41778292a74f1aac2e787a4a74b0fcc85053a38b9e233a45ac81711694e861f981d4a73f1d1c847539d9172143a9cdc23723151ac635c86b10c5d4c1e2059306a7330f643a387a0a72f22fc2a15395872a10e2835c6d720d54e4e10783190689491e1869246a6bb0fc49ae5391841e0d129c7c6710d254e3636b87bea71720bc490538984620dd29c3c42b20ca1e8a9c2c5d90f6121e643c87bca707176c9af537f8bb64dfa9c0c5fb0fce186a9bfd035205a00dc0528109002d4df618a908f87b2423c3d045278016004c2fb85830aa2149c0d6535d8bb24d729bdc65308bd4de62ed902ca6ef13e4076535d8fe24d729bac3a100ee06ca9b9c41107c61fa421f9371a126179c15590a0a6df083c1a352d587c60c0496a536d89ea15429b5c5f70b06186a9b4c3a121094d9e36b88faa6cb160c9b1c1530aa944be313912ea6bf17e430d535d8d7a42829abc9211166183a47dc8fb0f7d4d565da817718c94d162fe9056a6331e3c3b683152631423e8478334a67b0f04158533b88724ce61dd82b0a65f025c0e5532588221fbc21f5321824640b253cc6ab14f14c668b587c0a5ab103421f52d38a2a16fa95cc5db259d4a9e3b687bca5370c5444152438bee490a932c3d70b96026c07f81caa48715ec30d48bf917e24ba90bc88d124109ee157827b0d9147ee298852d23eb00fc91e514f8c9a1d74897c62d0d9140ee2058391207544ae292875ea1ef08ac16f50558bb64272824c5db03ad4086205839708794066026805900ae3642808c04b08fa19ac038912b08dd3fde32193169faf191c3248ff49f5f011c0354f7f83124cac7a5c84700e53b46070819b006e4c820e7c037025e06fc0e785be9cf701848244e4ba26e4c5a701c0e30645226630190ee8003226426b80009a8b19ac8a74d41a4ca475a47bc01d250a44d494d42d58a164b52162c53906a24b4a161c65709124cca0e3c6610d05050e33090fe813f18b43b040018002380c0e38e7b008e027c7fb802100de206488a814322963dfa0e3c0011c0644bc04fc2d502863dfc0008e031cf6011c6a08d45013e392c0e390112416148c80c8ed11e96007c161806f08e6131c40442c38c72007c330804710362064860905121b6083447b92b9044e0c541eb82c3058a3c2e441885d05253b4616a81c72022148c04f8e4b1087131c9ac41c7813e392c0e389ed2031071e0008e03090e071c000890f1c05071e0a18f7f0002380c73d804710320dec82888e910864064330848711ee071c1138faf21ee3c2c7eb4843813e27b472541c786f623a40a18f7f0002380c33084870d05027e16a803f02863dfc73d80011c06210c80c86611da241548108635013e404424391f4813f210c80c82d5007e3b4482a90210c6a00047018e7b0112006c023852308c2117432b84af1e96027c40d82da813f0004701801b104a430404f9327041a071c7eb90eb864a069c0954ed182863dfc0008e03108640643308e7b08e6409440c9051008e089c1bd88e91e163b447eb4f0b82863dfc33082d5007e0d4c785868301c218c431c86351e9640841a1852b043e4d6481b812e9da3050c7bf80011c0639ec42190190cc2409440c905111ba47ec7d748438002380c00d82d502863dfc90590110cd611f48aa471b803a120c8e942d590863ebc768871b242e43ac21080011c06) (ReplayFast.packedGroup 6 0x2e9c382865f22ea45f2476d43510da011c1da83c7056a08041458994904b011c1da83c7056a50d44368201051616f42d58825088a12c426781c1150606fc52d83b5077a07c40f78ad51596239630c843e904b0ed41e382b5286a21b4023882504020a2c0df8b9f007e28cc5c3482584020a2c0df8035006220945198c28904b16ac2de8035099e0a2c472420180322dfc01a803300622f54a198bc704022f6c412866d09321c54996482597822f1c5ea83b50b560f0c2dc8be5069a14d447642018c761c1486d90c111c611dc32f8680808f011c43694350032135c5df889b17b619b4100847908fa2f545eb87151195080600c889b17b60134037881b103243048288825048a08045e54825978e18f4a19820b178d011e43694350032011c412889b09ae301a44dc04d0e0a18cc23f865f267d2096026828b00320224412889b19ee010401f8c83186245f44228849109a0024413837b013a03c4035489b88f2226a412c7050c6611fc32f91852049011e023863d10da50d400c88250e2a0ed455a863d262e2114828866d05160f1c15a847908fa23c40b48cf291e31c5433688f11196340a478c04d0e2a19b4478824f1196327c335920909ae3002478c5ab076a1ed410185bd07860d1c5f7832f11e22aec46584ce97df232c66d4ab580322ad256cc66d04092ad6323863d0cda1c5455a8692957b10945664ab588e620960268e4a808f21b4336828b286a00641da83c7056a16f40e185ab0b7207140238825219200f4325821504b6133c55a8ad70962336c64f8c290e2a0624025806b103241443348d070e661d8434984950a5d2ad62d585bd099e0ed40df85b90f6a14d455a8abb14b62b64569874701fe30f255ac4b119b6340c6148715066223c656086a51589209614583b5078e0ad441288f091f300fc29890de91e319b42de85ab0e2a2b5c0b484ce904b19b4258820518f5011e478886d0cda0a2ca1a8019048a135c5fa80890e2a011c40d8825014212c40b48c7a808f011c00c806f288a3eba478c245049e31da44dc4b1113523be47890c308991cbe39788da91db142c1998abc90db23bca1a886d076a0f1c15a82bb003223e437d88ed16fe00d40198bd528662f1c31d82f9041621a6860886891db1bec14582f910d223b486086ad22fa28965128041006a2e3a512cb9f006631ea47cc5bd0b562f8c5d7828b006a133c67f88e589622652436c3c7077a23bc17082bb286a0064436943311f218f4105884910d60be437a87050df634a45f18671009a392c23e84791a2e232c67f486d878e0ef447782e1286a00f40e281c321920aec00c81c1009a239437d8a25156a0a2c17c886910da23b41bd86ad00d630a40b681710312314c66d836386c646e255ac47917a9289637d81c503864324037881d10d60be41458bd50c7650c41228bda91cb0aec5f18cff051609146948705090a239247cc01928662f1c64686fb05f221a443688ed06f61ab463d803f183649cc0e181c102da06240b88c77188a0d8c0b048efa86a0ed41e382b511f250cc51286fb156a23bc5c78bef285e31ba5f7c8f9156a23bc5c783b5078e0ad4a1a8a250df650cc00c8bef047a30e41278c77288e2074435842305f9511e00c9447289301340375447803249cca22c189183600fc23c8c7a987300645c7827119060d8c6228049187201bc035848502e231ec01f8c1a9873196c31986fb06f623a4a234bef8cb219c4641804d0c6611fc99f48efa8920ed41e382b5286a23e451294330df645f442488ef10d630e435681c503825114a199435007e07140e080d9076a0f1c15a81bf14662fbaa24cab5076a0f1c15a943511f22894a1985ab0b6616f42dc890d00322f1c5bf863d0416211482894491796512e02591dca8931a5c37d8bc70c7a006410590c111c621141da83c328922f6c338824f17a6198c46d872f0c5e191c3468be5068e0cbc56054498cb6511e23f8680956b0ed41e382b5286a23e45129433156a2f1c31e86fb0032082c424886b288230e45df4ab58b5616f4a1a8035099e0ed41e382b511f2289437d9433038a070455a917d109223bc43586ad1872511606c8c0098730b0417c4ab5806a07140e08c7b09622ad416080d917e92896a198c8d0c7a2f8c00c917d109a0dec8618a25006a00fc5d78c392887060c939c04d00d5307e0df8c1e944b2f8c00c85bd037e16ac2678cff0962296c226845108f22ebc018807d187203e451248f9a86a0ed41e382b50b7a070c0df85ab038a432401e84cf11f233fc5f18c3909620a2c60fc1c914b523e62d585bd038a070c86484cf286a0ed41e382b50df600f401981c50386432400c821511f20a2c60f8b9f185249cc64f942f857e199402582f910ce0892939c1c503864324120824519b633dc0c4865b08fe49cc4934c1f851606fc258863b0d5a2ad452d8abb11e20afc861844d08a203fc60f8b87048a121461848f98df61a5c01981c5038643245ea8b7f0c7623e45e5824517b6196ca1748f9857e199402588f9044950cea21943317bd510e143828b1911303660682c1057a32ba606c5bd0b6616ac2dc8bf7057e3032a20c1c503820362a1fc66b00b2482426b8c0aa87b11e48aa543b890a50e632f9154a86f4304471867ea86b070c0e28016a8670a245e35431838a070c32d8017285f07140e190c917aa)) (q (ReplayFast.packedGroup 6 0x2e5c00d8487032a01cc40d837b118243044748789197a18dc8eb90ff17de334432c865b19aa1934399909519991e260e181c5159e005a0dbc081013a331438d804713de120456a8d168103070c0e28081002d01b6a1a806d0e3602746628047187a06dc64c878919aa23dc626847b187a22545f748f799aa05b40ce8b97090e307c0394789987a00640b6824d172e121c0398789103632f4860864f1872114c4f741b7987a00640b6837f16fa06dc3308acb189a06740cc8b971846121c025807311ee0dec65e88e900822fbc43b8c7280db1c6c0e181c100da058c0b083670b72156c8d64f4b838606fc2d585b902524ba4093406d80da50d268bc4730902341e65e8c6f8c9e2892036c71b013a01b2565cacb090e12045cb8ad5806a32f2565c661187a1a0c44ac8e311d223041bd8895172e05fc0394789848201cc639881b118243048eb844f041a334428183250c9a1e22036c019189a331432f847b2502015c45188ab1182208c44a8b9702fe01b244ac035006232f444a8c22921f32f423b8aca8e37027466294350e36243c23f8b96921f00d423b8cbc8e373304565809d198a50d461e871b003233045cb804d00de2b544878cb8987b18dc31c8cbd008231ca487c81b2182230400c8c1f19aa243c61c8cbd187a00f461182d519a21ccc19f8760987b00640df8c73008643ac1064c398032010401f8c731846083419283330f123342487d0c111820064281844f197a0104639890f0419307e1bd88e917df19743414ad586f623a440d90c1159e4a7465e4acf808200fc639910318451c6ea1a8019198202746628bcf008e07140e086310c9e19443268cbd18e633445678b970086121456a85032162113c44f8823059e4c9c65c806f0096012438d4ad5998a2e5c2428b9718e606fc0e0827104d6069c9df812b189a0c94106884d06f64732567ccd118e632f41da85ab078616e40188c230a6a0d342858333137d2b2e24b89ee956b193c2448a25898a117a487c5230a42308c1998cd0813b07140e1809d002d2436026872f832a01c204fc6290da1027604e8cbd0032011c32283c7076a1cbc660809f0e1a1a644868b97006600c41578c7318461b343218507095e114444f82cf04ca4cac65c490d813e19b402386450d3218bc3978cc1013a32f4241890d11970134241881b1032230488a921123f233443998cd48e3731349df8c98813f027465e872f1982232c5cb84830032011c32283c7076a1c7c38d803d055e31cc321890d103623048609211089a113c1068cd1095e140c192809e921b243c660471b813a32f43978cc111962e5c24180191846062c039881b11821c6c30e943c91971cbc660809d197a16ac2dc8031184614bc2838251199a0f1c1de8c9905c251045fd82c713591cbe04e8cbd00322f3c1e383bd0e5e19643368671199a3264170943d172e00c461181bf28822fec0e482c712b11cbe02383698c8a1c7c1b4409d808e010401a803f0e5e02746118b9703821964338866f193233540259257189a232c29c8267034246e41a8920f11e3216445484709197070c1de83c30382058c0b581a106ed1cbe01f8c23006a2e5c00c8cc103160274338866f1932335416dc53b2021027638f8168808f50d40238cc9179e027465e88cb008200d400c872f198a31cc8be884d06f62e5c02682da91db1bdc33f472f808231cc6648bcf22fa2114828803f184600d45cb81c10e5e19c4337804d1932335490792570cd20d446268cb9034246e2397c64918e633248be88450c7a081466485bd0b6616ac2dc890d199a18bc34b86630e5d232e01a8b97198211f44654847908e01aa465c035172e00fc6118cc1031601046398f4b22f902760238bcf199250d431d84b1013a0a346398033172e006423c844d112e227c8288823007a308c0198b97038201cc0b681710312313465c91b904820d449078c98813b16ac2de8445099e011c5e78cc909620ed41e382b515ad011ea1a83b5078e0ad40238bdf013a2eac0199433006230d40df8a32813b011c1da83c7056a50d404e8cfb00322f7c465943b1a49232e67d847919f620946449449103244548a58245195520967fb884d06f6013423c806e840321341bd847900e502765ef8019008200d401f943319122eac61a809d04022092436c47f00e5209600c944288ab01240b8806a84032f7c40d881921824454105820726b64a4430e86310c820c946928ce51a7a11541008d1288ab0ed4290845b28361d7c46587250f650806026847d03160dc42378a231a860e6429c9236813b00d45d580411912006422a8453013a206c40c90c1222a082c103935b0c820c946928d3d091e344c1b887610e66350a04ec4732891011ea1a83b5078e0ad44368047104a23b404085ab006a00c42de84cf04020a2c04e84b1183e23c4616409d8b7216ac01a80310a5e00645128c29051645f44228849104e135c600808900a602744cb80f5001123b641283b5078e0ad4a1a886d008e08045d188ed096228945cf863d22fa43044718ad9174e1c1432f847b0d0123b6023886d286a0ed41e382b5040220944768ba3051600644788a2522fa21244138ab509ae2e0a55ac089014123c62de85ab088a11d42678ace91db50d44368047076a0f1c15a82010b7a16ac47884450962133c47648f188e628945cf863d0916) (q (ReplayFast.packedGroup 6 0x31fa622c1bf038248ec9848c1b188a07240ee895493d3070c0df81c5038225bc4ab801703da01f449c499980da011c04c8a25037e07044f484df12de255c0f8899894af27bc52b8047013228941e383bd19b632441704cdb808e026451283c7077a135c16f8c9184a22f5252bc047013201b41da83bd28822efc52b82c1057a2f8c5e58711049a30e621c812494af070c0df81c5038225644b881ed002e01f449d4075808e026403683c7076a06fc0e09435006600c403e82af14ae01d4648944118722f8c5df82c1127625640f68970987306fc0e08cdb050e25bc61c893899b706fc6468bf518360b040e48958992327bc02383b5078e0264a1a8033055e295c03a8a2500da0ef41708251049a2f5421c8c1113d20a1c63bc477190530460df81c1132225bc0f7895694af011c60887110e42026403684e7076a0ef40df81c1087e16f41e385b309b65104170824d14ae277ea0689de987307b44ab4bd597aa11dc5ed4c11808e193432283b5078e0264a1a8033055e28942d586cf09de1ec430c8c10985b12044f74c1193de2fae608847717d5304667b847b19e528963278035091a28925fbc4d705c12fae23a8d0e93d32fac5ea499393d2257c04d899297d70a1c63d4af988e6209246fc1c3038a23dc8648abc912b0e7c13348258c8a1c34884481d80de44f48ee465b8096237c8ee40a1850e262a04cc65b01422e9c0368bdb003620946948047078e070c1da81c5009a225415d8af90c9e43242628017055e320c01f8287186202640788d0f08fa4a1489689ef103a34c4229886b24260be43808d3495f334a43318ba7003650f467b40f1891230e204ccc3119060a1c026801b076a06fc1e18d2d069a190419981cd262e2aec52c80f1108a026400440a1878e0ed460f80a095972f2c65788a517ed2af600d802117a9028641280470142137438f8645078e0ef444a938f05c1295e211842919dd225641294410d2b16f42d984da824b049434a899105de278234ac2ed05e2266a092c98b024a26c2153d0af0d95028641285bd078e16cc1de80a1049e0b84a2084da824b0bcc4d340a1808e1c7c44a81c5038619143668017003218a409280a1104a0f1c1de8695048a00f4170869308e61254a2082a72892206c40c88c1222a2af452b8acb19e52af66a5922118210a9e039881b11820a9c5ea8a5717c90a9e55e8a5719fe0a9c6004abd9a960a9c6084a5785aa48446164695808e16ac1da8895038a070c00b8019024a028403681bf078616e402183470d2a1254296812b02da11cc24a8a5718f631fc6488073226a484252bca572892206c86093271a063fdc5f24895838a070c023871f002e006436781250142209403683c7077a1e9c34a8473112a510415d82e1048a093c52b8af9157a512257ccc8d15d7198c8aa4abd903a21ac55e8be317d61c049064abd903a21ac40d90c1050e3fdc17c8cff0e02342a52bcbd319b631dc02686431c9522562d988250b7a136a34ac0470e3e05a632286cd0c521a4a092c71f0c8a1314366862902d102864128baf16fe01b41e383bd01422e4c170866528824b645c140a180da209402386450e3e2dfc44a86cf0d961a540e281c3002e295c5cf8baf0142093c0e281c3008e191436580170c5a2dfc0368245171e010c1438abd20e604943ae40a1895e009ca20824517062e3c04482870c864c5c88380a094af2e7c5d78a57095e198c127824517362ecc31f8027076a0f0c5c78347050e0cbc98b8ac5108a213446d90c30e86114252bcb9f176618fc5d783c7077a2e4c17082bf28822e0c0288a5717262e3c98b905323b9295e5d98b9f0b5616e401e8b870a6a142c4d64895973e2ebc1e383bd112a0914170825b0e3e09145c982bf15d61e9c52b4aeb97360ed41de8bbb08761c042128af894af2e6c5cf85ab0b722ecca1a803d042a2e1c29a850b06622baa44acbaf112a1c7c5c78287049e295c55ecb9b076a0ef45dd843b0e022af252bcb9b171e0ed41e187a717660d1c1978ac2912b2e3c1438baf078e06fc1de81c117260b8415f8ff714fa295c424886b03de0bd2412c0470e223d2c44a8824978f11f423c8cf291ef007c00d8bc6912b191403a866d09ba1a4a412c0471e96225432d806d17b62e9c67b801b11ee209464148f78e22194447b8651230a01d28d6c03d2801461626e89eea25b01348968370a2eb21ac17a50eb878e0ef484ac6f32053135c16f4f4b876a0f1c60fc2af038a070c60f4d178cda0da247bc1c50386432423988f722122e9a47bc47908e6442467b465b808e0f1c0e183b5038a23dc32d8d1721920abc44a465b91ee11fc7a5806d16fe2ebc5c786ff0cb618e4a1b935a9e9723dc0e181c52192345e23f8c3d88ee2e7a60fc211002d23de47b8c3d183e07140e190c917aa0084a1c4c3d91ee30f45e38cd1803e50e244ac64f112930f660f88f69873148422d4c298c5a1b4260fc01b287123de47b8ad589ca27ba47bc06d11ee2b525bec05920512b565d786ff1415229604488a491ef23dc5cf8acf89ae47840298b8291ef2dfc03681c3038a43245c7935b2182238c0e281c3219223dc5c74acb8ab605b40ca818b19b630a401e8f4a91ef18e48d14895898a01d23c4c04d08dd1c6e0e181bf007a04a20dbc343025d027634c914080db011c5e7809d198a1c6c0368cb9036e) (ReplayFast.packedGroup 6 0x6c28180dd02e232240e6c64106664c7a011c1cd195627bc07a8cfb01e2011400583c7076a0ef41e180bf0046317c02e8bab08fe11f46928d1313da192490591ef17be30d469e801b0102322415b834d16fe0ccc1308cc905be0af4a198ab08103482c4f683c7076a0f0c12b825b056a0d248d0402381ea33ec078800b05a2008c5d5801f003632245ef8657256d008e07882d1026603d467d800b0b6616e457c8bdf00ee00940118c89186a09640408ce51a2615444a442d181ea33ec078804515f22f7c04481dd08aa01dc5d582d12582206222ac0f519f62be45ef81bf038225540e48c3501e2002c040893702f6344a168c0f519f603c4022800b00d611540b6817f186a0204689420195f22f7a0e6c9ef01ea33ec078804500be01945d58c5f08fe11f46928d1313da482c8f78bdf186a34f400d8171048a073464440f593de03d423c8baa81eb03c4005805b00be01746058cab0cd611dc23a8d251a26097462f8cab078e0ed40df81c501ea2f7c0598263056103d60ee81c3076a06fc1e1808901ea30d40d28129024e14941a382610186332207ac1dd037e07040e4895481e30ed40df83c3040234946088bdf008e03c467d943513de12145d580310066097c61a8c8919ca0d140e4832d12b503c60e181c5002e07140e190c9191200d401f8bab186a03c422c82011a4a30445ef8025008e06fc32f847f009a0b446058089204a257c4f5881b01ea201a168c1c50382036415d82d108da480465540f1807e30d401a8bab078e30441da81c50386432415b8c8917be080469281bf0786264c2438d1301e2194c69e834d066631de4ad898d013626f2078c1c503864324644803f186a30445ef83b5037e0f0c0788d3d069a0ccc0e4895a98af194c0784c118402349457c8cfb286a00bc5d58b9b890a27ba57cc03b098e456a46fc3c7076a06fc0e280b5017200e4158420184022be45d5420191be27b467d8c11186a307c6448643173632ac1278ce5031208049954b9b878e237c5cd83b5183e0ac46448cc90096300444b905123ba50fc69c4c4588f211b260fc1c3038a306e01c80169823070c0e28037002d2e6e4f68cfb0042092c12b826119563224672804b173621341bd90c318020c246088c35006e456c26f8526982300840c4847900e130064f68cfb004206fc05c84af08f24ca25cdc643037e0714105932b050630d401b80b291bf27bc023824b1956016457c8bab11be11f423c8d1319f6482c1308649038a070c8648b7f991230d41da83c319ca0d140c4806b103620648609051264e19a469e8d430e6614843b04af9878e0ed40df81c504ba098c03682b1005e02ca579c643005a44dc10549df8c661a02293c1bf0382149c0df81c113bd26064c081ed12c92b3e5048a5794261f644f14a058ba60f7c3d149e982ee196a4bfca2508ee3002448c86111212396819896890d7159c09c8c568a4f149c4aa81f712c9149e0fe81ef130102060e181bf23d500260368b9700122e0c0318081008a2eac5bf828b09ae2e4c5cb8baf05eb1bec17c4081810201b40048b8300c62e4c335806117162e5c02283c7077a191429386f510d62ebc17082bf05ea19bc349836908e62e8c8ee91e7250121ae34c80810cda149c37a864500da00245c180611716018c5c983c7076a16ac472825b055e1b2c349847311b22edc435813091cb01845c5806317262e6c1a98af9146121ae3e180d50de5149e040806d00122e0c0318b930cd601845c58b7f172e01142d983bd078616e44358287171e096c5cd837506a6239438685271746154429e8b2a91cb2e4c5cb83c7077a2ebc17082bf05f62bcc212871d177521ae040806d00122e0c0308b8b00c62e4c5cb80450b6616e417c8baf0e1a149c5d185510a7a2812293cd1701010be615f925523b9020603680091706018c5c98b9716fe020415f84d7175d02065c18063172e2e9c040826e85eb2e2c5c985b3077a0f0c2dc8bb706fa15642a0835915e102065c1806317260114335822510aa21ac0408bab10a643049ad8b8f0ca201845c5800b037e0bd4141821f073e0cf45c381c902de24d217acb8300c62e4c022866b044a21544358061171606fc0e082f905ea1c242108bbb1822083c38a895503fa07e44c089370a4e18644bf853d17451c560f7896881030a2c38282f8801302045cb89e905822ebc4728ba316fe0224036800b078e0ed41e18009048209145d387150cae2ad4244846123de0ad42918349043d1c565cf8c3d159d002633a806d00ca2e2c5bf8b97008a002c2de83c7076a16ac1e182af171e0a1c0128009170e295c5cd827124161c5424a8b9f265a20945d983471756133c19784b11575295e0e181bf034e093c0948ba70a06148c61e909b173d0026012828701ba0024422935b25222e9c1278b9a93d301b4040822d00da02040328b8b038226660ee897091cb01b44728065010302045c948e58ab616cc2dc81c1171602662a881dd0a7a25fa040c06d172e19ac5bf8089008a46ea03ac17f0a7a4042036c09901020f1c1da8c1f0132070c0e2806d0066005a036c075013201b41da81bf077a070452b899913d20a1c622803100fa306c0e48955126a07d40f9818712ca25744728c7e988b27bc036828718ee311404c4c7781320f1c1de944109ae0b841288c76988b27bc5fa8c4508ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1876026806f1032445482883690402232c4a491550c3a198c5f18e4b048a2ac2465c06d00c6232a4a4c949181a4862465d21515d50da6011823506d208042938cbd15e612540788cc1004201342d985b900da01bc89688191196335482891150cde458c64c823100ca15443c34af3804608d41b489ee8a4f122c637436988e611e46834235801601b401d8369197a11e4005806d006e0da4611803918e600ec65e80190046080402685271972093c64c8af30cda08d415d8b7e95e7326466688dd122a2fea293c81b031247144264369804608045798369076a0ef44f784e30a4e093c21c43698ce2002c036803b06d22f1a579caf3004608045d5800b00da00ec64f847900322bae5758cae95e7002c036803b0402008c110804b15e62f1c5d588dd181a2efc40c905124312efe00c806e97571c7c005806d0d3219b487586f104692bce110802315e608025bfc66b24b52bce0058a658b7a16cc1b4866d139b136c46ec3c7077a0b84a2042358c8a0ed42d586990e1a18bc37982350d9202bc365481b8c864caa1b1c363127a03e44ad436381fe03ec49a420186c611fc1b18201004611cc265847919ed0d8e5328363194e206c33589cc903723dc100436394ca080401181bf038a0d8c46e8c8286c72bcc67b88f7006e30c4321804d0042008c0e0806f1efe206c40c8ce11182430488a844f05aa474c10685031a5a343c192864d0ec21ccc69891c918b606841b14af3804600ec266915a9597002c0784a65840250e400c88f6903b0ab440e49cd8032455247bc0f1004523761568039103b132405d4201804601b400580450402018c03088f715e6207446e8c991796312400d865f00de20641bd911511d24a045328ab519452376036820100c623dc0118af3103a01840228661139a2af400d801d179e2f1446e8be317822df489f863517a6486c5f249cd8cc2455240ec06d008a33145ed8ca71a52006c40e48f789ae080246ecbdb178a2f2c5f4847f11b11c3e34c83b50b5608d611a870f026108d62d983bd078616e439f87a70f8d08060368045046a11fc32f88dd00ca4d4432f847f177e453410048dd88fe01b402288dd00362f3c5df92231795237632f9352889b18dc226423580da01140058023198a2f6c603801b159601bc40c9051046a316c0328ca7114b19ac46e4235804633146038bdb00da002c56588a51a521a64022801b00de20644149115011208d43288069076a16ac09991c900ce34c433a914111ee0aec38781310e221a6437986c909ba1dd43b989cd01891c3e34c87c30e1e1bca47bc02300162b2c022801b00de206441492a8846b23dc0118af3287201b4034826b046a019402288f700462bcc0378819222a206c8608cc519062f6c6038c5b1fee392c45291c919ee19046948d3123aa34b2579c06d00162b2e23f847d08f2343c55a8cf695632fd49108c8c94cb329c6579279193d08060399025040127ae26290c492932b2c64c480d8f4e1c6e21b87fa88ab0aac26480b885a3203492e420182ee2f12097c1c914c903c6264915a810328945f54047a21e24d2011c02301e22eac24c8d25010233ec0238c890c8611cc936802301e22eac24c8d25092e344c0408cfb008e3224321802d08e6070c0df844f23a6140c61a8031025e0c9486340f1809a020467d8047191200b4011847300de008c1008d13092a349432f804d010203c467d4201809a020467d8047191200b401184730b6616e42ad820118be15440bf8071004601a4040855b093a33ec0238c890c8600b423983b50b56206c40c88c1222a48442278371250234f42818d430cc6191c39992451a721d6c3e190a08403008c03480810ab612740268cfb008e322401684731a8a01bc5798cab10360a0c03288c10496300403640f5904601ca023c0f500662eac0408cfb004601340238d13092a349432f820101e303c440c4201804603d40198bab009a00640dbc47300dd011e07a800b0072011c01180330102156c12b849c81eb020467d802308e603d46928499092a2eac6898021009a096c6728245032a01c49628caa81eb020401181c30b5616e40e280f51756125c0db852d04021c6c03cc079002d080601180f51756125c689808119f6197c31b84730386071461a802b23a6225c88a928118be017400b41b7804603d45d5865f092e344c0408cfb036e227461a41b7838606fc1a18083024d03d632f804d010233ec010802308e603d440c806e81eb01340408cfb01e3445462240818402008c2468bab0912344c0788c350316020464481c50386432400d804d0916349432f8473038201c440c9051222a1e24940853918be01840328c0b195649f49078cc906a2094c0da816481e302046448041004612345d5801b009a1224689848b1a4a11cc0e181bf01e201c41bd88e9120234f429581b681e30104011848d1756122468981c3037e05b40ca8127067a3392040c023091a2eac00d8081186a00fc011848d1756006c0408c350916349431c84891a2611cc0df80f11a7a24044719343219e430462f816d25560832078c081186a008c2468bab0916349431c81c3037e14ac094816d219d0206011848d1756122c69286390912344c0c590ce804703c400580f519f627bc0118c0b00b601845d58c5f08fe11f46928d1313da192490591ef17be118461a8d3d0102) (ReplayFast.packedGroup 6 0x103c81e4c899f463e7c37b8fa0987b09c4134805f22e1236e2f88c0c8d731ae461e476b81560aba1adc13706b51da62f08c888cfb1da43b588db0cf932466488b74a18f42e40b350c3920a1d2a67bc609083a33da85cc31901c20d12857c77d0f9542b637087caa1370ee418c90739a4a411a837c7d716e53f5e08e834a9eff19cc3c54f4b828a3492725c6a30525352e10a834a9a8b0eec15b4d178dc2345a6a1c11906891ece35d87b29a7b016c03081ac9a7306848774107888e12d2081c1070006040a69ac5a50b6a133a371c6e3017934c60a787369a5b0ee41a24d2982964ab2641c0b11905349606991929a2f18143e44d138afe13d48d54cf381aa4a0a068c0d119e5343e08f94109a17080c1a24d07a2ee002c8b94d038c12415a67fc75b069133ee087811f002d33de85c806325bd33ce065801699df43bc838816699cb0c6c39f42d185a20b52670c319002d320e2f281d88ef71dec6414cdb821e005a66ad02d03ae00dc05b4ccd83ae40b401b91729993083c1354cc5883642b2660c31b079932e631386230f0d3136626834c995f019485c4cab8076118a653c01502cd328e8608208993f1ce43174c998c0a1f12648c7dd16e53236304841d0f95322609181d88ddb1bb43174c838eea18ba5bfc5e116fd31fe27b852c98f7162c9f74c6f87de02c415a4c5f90c24fea62dc3eb17ad314e35293c4989b0f0415b433986720ada624c3eb205931161078270987b0fa4181821d04ee0ac25d3c40727792e8e5cf8ba690d7178c5d1444f88ee113a406c66b10d51c8e391880c93bf19844ef4c39837e509a397c04b0e5d243623e890c986b11f48964579890215e2618c48125ad308e23b91e0828301540a046d3801a1b4a608c03f23192af63298abc981b101c9c649af8bd626ba605c63517dd08d63208234980f01346224c0180ee4ffa5fdc4f5281d2fd61f8937097e70fa49b74487890e4c525f5c0e725d906f6028920881bf06f406f4be982e647ca5cbc2ff172d1ef62fa87bc95d7100c5754be580b248625f1c6451fad2f7e2e6939897b70f9c9e742d580560b525ebc5e126412f562ec938097a7015c8e44bcf881e46fa5e5d07522152f1e37d866305821a5c36c48c9837e23225e2c3e503a91cde3038ab086770cec39b48dd8ca623725e0c3e7278d2efe2f394089777124c9684bb3808246825d5c791037e0fcc3da86c10d6616fc27d862e974f182405e897f20ae19cc3c34ba38f22131425d913921412e7e2079414972f106c376822f21192e4e2fe85890c352e1e0eb9425016d2dfe81681d7011642ca57cc12103b11ef620487bc95e708ac8c54aeb8be24a9a565c5fb082e1f1a55ec45b0bca504a558c41901ae07aa54ac3ef26fd29965ec8bd70b7d27a60af92ca939b1fcc85349af8aba41ba4d4c41321ed25fe304841d0f8d25e637080bc92cb0f041d88949841e0ac248ac3e9267a0d1a3c4c06322e1113e0108637219e197c31b91a30042238c47088c1222a113c2b08788921f463c87748f7803e18e4867473781c61cda46ec03f25f9232e2ee84a5009d21ee02e80e1032e059a435d28123ce48ba412c13902762a5240ec64d23b11c3e3d3861d8c321fe21e3c1ed03ea259211ac33304190806129834881e314145a940c386a644c205dc4c50d910206030816a801302ec10080811746002401181bf099203c457c80b9003200dc01c8b9f05062e1c5c78475263502063878023010203c4036408180f602ec01185b30b72030c036805d0aa208d41e38c4d1982020443d43c78176030c03683bd00be0f1c02d82df0c3a08d42d985b900ba154401181c10102207403b8978903b312415e8bf28c3b16cc2dc805d0aa207044d489af12e201dc435893a846b030c0368023104a1872061c70f11ed02ee1008023046a207405d8009099630f44f740bb8e1e207411a80bb00462894078806d1196030c48748cb80b625fc4f740c380ba017c32f89ef08ee2f5464f80c318a5207605d8201004633145d3870f01e201b45ed805f00b601746538c0718b619ac061c08903ba030a11ac49704691c3e005802f00d91afe02c8b7e86d3016448a4235846a02ec1008ba70cbe08040048b9708e612245cf8637004613240df80f10172006401b803905062e1c5c7870d21362134860850b2186238c5d986810c9a1c245dd87a706d108d624b86f508e602ec1008023037e00245d3865f15f2132411a8b9f017200e49508283171e238c34ad0c10e1902ee24a80ba86d300b43219329089e12bc28191d88177008c3228369271e008c412836904020f1c1de82e10d2a1afc00580450176016c606870f103a0f1c1da898b04ba0aba40ec3b5077a0a0c1328c388e1f008c56586be8177080401181bf038a00245d78b93099647745cf88530992430405d8283055a2e3c386c02d0c86082a35fca6500451a562de85b3172e273430ec5bd0b66016c26d43698e3e008a11ac1bf038a02cc35f80b48403008c100871f0046187410082350ce211cc8c842358046080430e8473104a008c11a861d06d20804293870d08f21a5446e8061193e33fc4f48c528c3b08d410080230c3a1c3600f8021037e07142938abd103a31ea30ec235004603c4011820113de187426b86450cda1a64317870d078e0ef446582df0de6137438786c8919709148a284dd2481)) (q (ReplayFast.packedGroup 6 0x1fb410d946928ca4e9c8bb805b00c6225235cc41b20ce1ae410791c1073e500a44ac20f112951a6270946d0836086c3f694689c5338a41468f22a8df07dc4c2546d8c0a1b843e5946d09c2033c272860b28de165c2c78115274e152c05b802f073e06aaa37c7ed043651b427080cf28ca04549d380b7005e0e7c0da546d84361fb427094699a0e51a2a35c01b113551a69d3946499830fac0df862d243e33025b2c5c70b8a170c5b254678aba2d02a32d46503ea07fc4bb5465926e07dc4a054638b6a136aa30ca4b0ac6290a920c3490e6633fe9208cfea8bf15942b58b68a597246450889f7246f4e8c4ce4ca78022329a10dc41d0fca086c96581ff129e4e9c89680ab07d610748da80cd0c0a43bc3708c8d2156316c0df87e5029e40c48968cb9246d4b2e3f689e2a46f0a04660875b073e48da10dc41d0c0a43bc8da80cd231e42ac3708c8d07d61e4c0df83170eea0d9c0ab83cd25960a0410d8d24a597316c31292cb261551760ff894ea8b717cc09f81de8887177c30284430f5a428487983af0dd61f22981c3f90bea1f5c3c782f307a209d460689291262217c401881726060c9c2155443a8864bd2a2ccc0d210e314aa2bd0870f45515618a8802a8a7054411b8378a8a3179c098544f8caa1d72a26c7330eba188c85f4bfb8bc22feaa24c5e103ad511e1ca839b064544d602d9135010951161b683cc810350f4040476b84221daa936c3f324d950d6055811303a10db61b69434a88725fc1f291c5083a18248778367236a02f40df8793286a0f341848090a87f0674877533f88224cfaa1ec0150026036264fcc9f0b7d50ee8da943989ae02f2a1bc26904ce020c3494ea1865e0cb475053e98c024fa2a1ac0e728671cec19150eb874243aaa18c3a1087950be26b8f4e90b71794089885aa2d3051c8b4489391262baa832c3d507022f7c832911a875709d41d55427827e222a9dcc39b2771504e0a9805b0365320e1f78c8295f317841f780ab15f11e7e5fa92f4850b0f5c142832f064e1e7a19ac3d10669216e05681d28447216c111541185560c42a07c3d50f4550262f0804ea8034b6489e51e19a4a478400b53b187424ec2401c27507ae200a97ac3e525e90d6e18a838306b54ffe24b923aa437188c328921a895312a436653fb801a005409653efa7ca509409653cf8156076290cd3a5177e0fcc3c881bf081e471484993e5087e0e5419d8305061248629e3c40b072a10f29e2c6070bca2324252907119b502be10880aea77f0fc41e653bd833e43ba9d6c6530ec14e6e26b91b4a7330abc34c86510d914e5e26b8c8ca39b428435a91cca5370ffc94d53958c0a18bc3bd86eb0f9502be05782aea71f1cf427e8322a71b0c7c1bb538185fe08ac209908c8e7f13fc39f537f8f2a0c841e65371802a003c05a508f8e8e173407d908e8f771b543dd536f8ff24b529adc40b27294d4e1ec8c52a6a3135c0f1534d805e02d2841c40f21054d0e09d888aa67f0f8c21f533d8e661e0a995c40d275942be20b90aea6531f944bc53218c0e0ebc823531f8e66506c3c1531993520f045795169863a2bca169c2d306210b5e27c84f70645024616b809087570ffc36b85f126310a3e1d58327051d222e201876d22d22baa3cfc88b12461e7a153c64d054d4c6e32582b2a62b191c3ae49cd86760f323a6c3ed23d610f23a4c6f109b50c1e20683071399187e3a6861f0e914c0e1e98290840308041a646ed8dce1bb297ec3d305254bb634d84daa5d3002c09452df869200f41a352d98022002c05b4d43842a350a96bc3ed0eae177c3da52d1a36a106421f82d301794b2e3ad9236a42f12d490b93a2a58b42dc81652c18c12035c378914ca56f192c323834aa55b18b43148786a55719dc3c352a9a34e1e7a953cf8b1e3e0a347135291a34e0a52941c6510d9549e611782e2a4034804171415b82b6055c00b4cc18f2a3302648c03700720d2a5a2cc911689303e2ee8c0ea4e7169c2558cd4a3d747ac5df409181224d32936c5e7274a473434c80bc9a1f17941f58d0ea0e713f42df4cdb8c0e41ca369cc5b07d606fc2f292c911921b4c66d525d86924904882875a99b7336c624525b8be21db4575856109e604ec9cb5241868a19541a4509b8c0e426a91bc3eb023e0d2c01c81d0a44712ac05b47a587ba0a4c8d387a4a43709a4138805f0479486698183cca42b00c409452138bc61aec3da4d4b8232352a68bc4111a2d484620887ed27ad0b2620386d7059148362079046a413181c82b52018cee1e0a8f9d21f0799345e3f68d16a28b19b48a251eb86824f928ddc6e52375479e8bb800b22b947962f393e506821ed28f0c14b257947662f3909305561ed28ebc2a30689475602d805f05bd474e0a8939aa39b25fc05e86730261472699c843aa38b103c21e51bb8dd61d528d5c5af2343029404a51939a4a4af28c8c607231f43bc0309046a31b0fa408f80ab03a1462e48b9185a0822baa8b1cd2503c54496892879ca2b7168c8aac5a709b544e61f49138a29b129426d416180ba05828a2c66f0f9544fe87c9177056944f60178084a27308743238346a26f19bc3c15135801a0362898c5010b7d3dfe8f28f7ea25b181c8778f4b208d086e1f4821b023e0d12887c05d02cd442601782aea20f104421e4915843a245287bc309207943ae1848440a193) (q (ReplayFast.packedGroup 6 0x1b0435986eb193d1ece1f387f30f65481e1c0842aa2d71e3c13a916b181947965ef87472739476620481de989b11fc626518987e2476263dc5e118f541be3ec906e8e1f1c84387490d803e24328b4c40128b545461cc91689a970e7c6a54b9387ca471239fc5d5172508d6014823486430c8439f4877805221da428c05910a12eae2f38baaa27f17649e5513387aa4e2a7d1c061261520de02c88369ceb05148994aef87d633ec670834c8807100c5774e5b83864dfa72ac1fb14a92456323891485830b0472a8e75057e396a160c2c11f463d524a4c10b240d018e38b80628adf17b42f78988868701948c4406380c615bc1a1860b09ca2522031c34300c6456c831946c9bdb4e8c4c849499bda165a2b7d1510ade44fc1868948a27f45441a1913f25a545c620f83cca2a345441a19171073a2f5a8b8d15106860f1a8a8c56f22a2086c30592a4a2a30fa435e91e4992317fc2a8456f8686018c648856f036a06cc08c810b022a13843958725017245441f09307210245c41dd8153279a005a8b8c1b328f201941375151868632442b7913f836a04545eb45ad8b5a518a542c011001602ca2b7c56f068637b22b7c717150a13942b74a8586860f1c031834309ca1cac3928c9109c25234137872104361f341f5927322b6136c62481d728ca27bc2ff810f25b21fcc8a8903b259646bc89f917103ea2a12655c4cd19554b4e1a194649bdb316c1e34c918e420d0c10d839b192109fe13f86a0989b11e47c94c45989a11721a1c0630c0e48341a149498e4a31123fed2cb1bbe11dc6f643438686182c10d87fd0d7a018c30383e90e56411c1dd89489b93372423b8dc486871c843958342a5630fb43da51778772411a864c3b9075e0d1a1a1d0c925621c9427080630436182c1a18271042a02e43039155208e4af41dd93cd1a510d0e3fe83ed0e4a09c438b86070bce1ed41a19176a45b48b426d52b180c6181c906940d0c0e018c10d860b07d6411c8f2840f0ff9484e00a800f016d04a60728128a3cf179c3da4c918c161ff41f691e517ad033e29d92b080c7018ca4584e10e561c846488c5b019d3246a45872b25a61c8427080631922484c10d860b0ffa316c8f38a1ca917484c96980630436138439584d50e42134c96b860b0ffa454430592d70ffa0f84683876908720ee41de83bf291e0d2428e948aa91f1da408e83c6a2a30f848a8548ba0b20f1a909d2d324260f84207872b0871520e0fd89688ed30fac3b443c78c160f1a2b7c56f13dd4b4e031821b0c161c8496b92a587361ff289fc94512a625442f688cf1271324635e92d680c73244031830d0e421c9486483e907364214a45913ea4bb33ec81642fb857e0bea648c60b04361ff492e8c90819f0fa40678277254a0ac401c80b4a427484c64852cb88fe11e47f04c91a8ca182c10d87fd019a034c8aa8cfb27c928e6648917280c713840318a390fe649765aa8bd724271cac1cf872504e20854a41520789fa481a51cc063073e086c30587fd061e0f84841872504e208548b993a728d917a62e285c313e1018e395921309ca086c270872504e208548b980630fe6424c8aa406384de018c138821522e601b426984d50c161ff41f092cb0bd240f41dc840f081a28e492e52cb8c161ff41f08b6504e208548b9826f00c6165c3e6903b207a075c0e8840f0b4a42dc2a892d325952a162aa8def1b3237d42a08a84a91b431422d88090ca60d2aa45c06304dd2e1e2f3909301162e1aa44c6470c960d1a909c60b04360e6c90942fb8cca0bea965d47d0bda4b2c30754878c921182909c7fd22aa0fb4849942527ca45cc1a0921286bb100c1ae48798eda2d0a1aec87906b952160fe8968967f40cc53d4a39a87a04a251bca39146e159459f4a398ad6157451c5483a8ce3d2c0d55481934226dc17689e6989b010462643c7930a0f1ca3fc1f1126951f64c481f512a551ee4b4947183f6253aa36c98528c307c44b4545f8632517a614c6271851517e1e2831b22614ef64c2928983ea253a10dc21b28e21caca30821b0fda51b43928bd70dc21814305841d191a035c06993bd28be0e7c137890f8cee4a2448753bd883a32349de945fa8be1652a36c7ed043651b4a30858b22a951863f6821b28da51ec1cf905900fa2f5c553c41d225915be2b7894e953708540214a85950a2a9c3558a9aa40f0c64903409f8c46027a97fc5c70b8a27e2969d4610aca15bc5ab49d9a5fe253a28ec51d25a5257e4ec81fd12bd51ee3f6821b22a951e60da81b3021605aaa3bc1fd14a951d6327845a9957193c655547380620d323bac4170eea4e32a36c21b0fda51cca3648df91be01b2a39c60b04361f9427085e90fda1b8430284d317ae1e4c0e0841d191a43bc2df90710e72153428052cba596234aa38c7ed28db46d45eb52f18f260c5c978546980aa030aa33c11902163492a2fc54b21dd31361f4803b007e3132a06c39f22a9292ea2f8a4b0aba291aa01c3c107660d328aad42313c54186a338b4296a715ac2b78b5297af50340fe81f712a9086e1f58bd704351ae61f581bf19c20f3210dc6050dc21ae410d83eb0fda51948aa9060a62350ac4ff51c18c164c428bbc3eb04e2085426d85a721ca0762160c2c1057a3dda7d1c2c71f45419e31586230eb51ae6395946904361f943f6946520ce06fc3c986b8a0cf) (ReplayFast.packedGroup 6 0x20860a18b2b04ae318c3398d33177231a423f92eb02fa208442c4c63828640645958257078a0efc1ba87930cf2318c1a98b8d18ba1e1423f86230cb21e542d887910b6e14e42a8846f114622a446088e9252631943ad85210a06315431b91da98c7196412b85b10b6e089c42c88a9229614e42a8814308de11cc5f4847f18ba52548d8901d189f148c6194be988e6050c5d48b8d08ee46c45d08b890a464072476c63311d92cc6688847f17492cae1e283bf06ea050c1e485b10b6e09bc0ab8be90cb21a2433682e10ab22cac6768cb519ae31a46a7835329392cae80c83bf078a0dd492583c9077e0b843c98c4f189632c41ab854115ea2cc436b8b2a989f19a41aa8859115250a46318af5057e313a925c3c9077e0b841e28375197632746288ce906b21504a50502986aa2fda65fcd0d08f22ef25fbc7910f262c8459a87d3166d2fa60a1826f17b3192c597c7970f2a18ba57dcbb908f23422534cb9508f23282484c3b7077e1e443c984390ff520de64e8c5111b233b23a2c243174a11e467a424388ea11f45d041578f2a1e4c89b41438486095412c814302ae2f643a28837078a0efc1ba85b10f2616dc2a88784910f11ec66f483788e620dc5ff901d106e148c8e88bf70ce6197c1e283bf06ea1e4c3c28539208a15fc4438c9b197630948d88c4e910f197c3c88793110e4144470867f0dea1fe457d4887876e0f141a48909110e312c6108cb302e64942484cc9d19d240a48ee488780b2235c62791dd18c520de1e283bf06ea11dc62a8ca119ba0d4c65f8ca107921e541df8793124a0b84a4e8d008ee314943ad474597b2055c0a1847304b20954121924b0e8a11dc92647458b6216dc2ac8033076e0f1432b901d08be474428185230692087c641874519da32d46348c4117d2354a3a2c3b7078a0d2432f83bf06ea1d1464e8c51184e33ac1ac854101ba20dc58380f714d11d1632f87451896308465983570a820cc4583474586aa1d146328c190c6a0cc43988909241d1d169758857110e15041aa879123622cbc58387710e8a30faa50c2bf15e1493662a8ca119ba32fc975835324991c5638a89e2a93f0d54a4ec2bf15e92f6612a824304b2050c0ab847300662f64984924b8cbe526423d8ca51986337c690949700b219a4319870511d52f66925949917fe2f64a4dc47b1985526623b847b19e92f66311867307920efc1708473076e11dc23d8ca519be346467a82bf144a4ccca4b8439056a2f64211828b1565492e23980332611452e3c9878497ef18cc31a9493144a34fa57dc7090dfe35420abc14304b20954121825d0f26338c6548cc700b219ac0ab8afb06a20d546998bf70ce634ac8ee885911524c743c24bf78f2a1e4c5ff8bf70f152bee6638ce3076e0efc57d843908462c8257dcca907920efc1e28377229619cc1708d2b198e0afc67183b7077e10e42118afaa2971e543c98bff0f022fde67c854b08ea34420abc25d048632a412a825919c6317446b835310ae21fc663924b19c5050e0ab825d0286090c9708ca882af050c88a914b0486055c0a19115189628c632f805708d920163c18cb482af197c0ab88050285055e02c824304b209540a18a31222a00cc1e483bf00a62fe45fb949b293a014c5fc805d02ae50f4a4c816282af014c5fc81571a49526e81483b7077e10e4211949aa93b020c4f7549ba93627bc0418a3aa9370614610887b293314e4234502980b23272518d2e1193528be1aa920e82870954121825d11c2050c6638c9b0cc21a0c8f186371996289465f414391c2096412a824304ba0efc1e2814319c632a402c8a310ece47fc46c83550cd20ddc6888c5d10b2067c45488ef0a7221ec6198ce3076e0efc21c8423030a28ba518c25d0486095412c88e1028628c435f8ca894630974699824319521e543c982bf1a5628c41a8892497ff1e5c3ca86570c5d088e15f86970445124649392931a7d050e1e483bf29361244814865f0286327426b926717fd050e3cb8793028619cc9a486f282874a4c4938793293248e468480011aa64a840a187091a421c3c6ac5499a8c63282248c0330f2e1e5432b862f0cb219cc2488927144a32b2248c4912932249c8ff8a25000152666768bef0c665262248c9272526525c24891d108be131469f549b8cbe43744938d3b28c628946805499944a339aa4bca251a29525667c84791751524e31b86351a0913a680e84e926b1524633581bd291f414c38652d387ce4b4aa46c2890415522e1448e1c90d3082c17ec86905f951e6a3c8a0d0d5627d2a3cc6a90d4e27e2a31c63708ee468aa2dc3e503a150a602b854108e150361f1830d087d4f362fe840f21dd241e2528906a1fb43f49074ec79d8e37dc0c68d8e9d8f06540c48ec690cf219c6fb84791fd5219e23a847d1bd50bde02c82bf23ba219c17b514980b60212477c66b22911ab6258802711de1ab29e5c02d264d187e0168505065e187c993539da22a11c29c5cdd702f636529bfcdb70f3636ca5b0c3e528912b6e56d86ab16c14d0e2fb936ca5d3004c97451c987c64722482c3e1219210f230fc9050c3d4c2e1f387ae97970f4417986a717954b4e3fa87b0a54b176c0ec50458baa15ec8225275a8521b243cb9274a4e70c549a146c187ce1fd421f45c98b9225a2359c2f30855110e252860903821e4422180bd12fe)))) (q (q (ReplayFast.packedGroup 6 0x5254162882080931c64097868b1952012c0a1826f00ea01243c986590c4620843398d2b106e1e141a8822710b20dec1518bdd00360da60a1806f00d611cca4a847d031240746278d10854734ac0a180390546087c4628c0906d211cc9999494918b0a8c01c83b70b520184045925d233520de29c854b1a22065423e901106d20064010801b003a302467c8bdd186601841518c1123352086097868b1952050c1378075077e0f141bb8d3306aa208418790290e5634da410c8211a4e1e443c98b33166e2cd435387cf159234dc18487fa8d171c6403a804902860edc2d883bf078a16dc12b8bd90d1219bc3458377106e244c2a789090876231451c8a4316520e1459c4a398f2a0edc3c883c50afe066c67f491392121e443c98b2916ba2d7c5ac8b570f9e1db46ac48c5a7e22ce241bc837203a0f141df8377076e11f4484843b118a244c9058521069229048148c9b184228e46594a4199ae31046a98a39884a0cc458549139a4240a465248c580820f241db83c51a46482c290852713da0d2415a8bb2906f0f141df8377076e29a457d8909087640a465f472fa51e23ba38cc12f00ea050c5d482570c962cbc5ca8b9907920efc1e2866f0cda0ddc5dc82e1293e2ec21a7c54b0f010b1633580590f2a1e4c3c082c50f0504be0a1812f069e2e548c08ba0899b00e41519172869f04bc0a1867b04de0134611847f0cbe0dc41a7868486e311fc02692a2869f478c37a882119f90806070819b02cd04be03a81430cf609bc0978201099a012438c80e108fe0d3c1b8801b106e18cc31a8d1b1a7e23143974837803611fc0e390cf11d205b40ca837b10a240940308c04899b1c64295883686e3050c33d826f06e22ffc3c886330c6a2f9c69f82a3099a027a1b8c075028619ec137812f04021c641a7847f23050d3e23f8bff194a0d3c00d8bcd05462ecc8d68cb31202238488a8371196a19cc658922117f2131c51c434f994a06541a790cf054a18d48d68cb28e3311fc0268719194a308400e9285069e23161bd882111d24d2238cc71908fe2ffc02088c5003a246c61782a3098e47fc8b98c4117e219cc1b48c3a906f195c3ca87910eb51c660ca8189185d0d3e6528cad032a18cc8674201825e11fc02686570f2a1e44100834f10da32ca1a7cbff0cb20c2e8bf9292840304bc5ff8657028619ec13780750f2a1e441a7867310da2ffc32c83b7078a1c641008bb306160a941518913123623140b68836918b11fc462491b803600745e149139a9a4d8461d483788fe20dc61f8d3f0912062437b8a408e33148c244901c869f04bc23f8bff0cb201d41a787191aa620de97192928e33195c3ca879110d90d3e23f9238825f195c0a1867b04de01d43ca8791172a0d3c436805917fe195c0208143076e0f145da86350912407422f85030a462e24100833117660c2c1518c83170204bc9278bb8825f19cc5d88c63025d0d3e0a18bff174a11ec8ff8bb90ce62ec463192e480eb01d466e8bff0f260d3c67182570d1219bc3368cbb19da33a44848cf10e0249c21a7c07519ba2ffc0a18b9d193a012c33d847f04de4b3432c86f51042339c95191e280eb32740a1807504de338c31b8143173a11e4335804b253e050c5ce844f19be1e443c986f51042339c381861d19e101d60a18b9d08f2327412b864b19762cbc336931319d101260a183bf078a0dd4595825700922e7464e8ce318a2198438c8ced08fe01d466e88370f2a1e4c95086f5104224941a78ce6906f198402588e111d2414488a837b241e11bc09d880480eb050c5ce825719c611fc02592a317fe19cc674804102862e7412b8ce308fe1e543c8883719d601d4107944e906f198431a89010d02337c37b8ab519cd01d65d983b70f220f148d68c27003a01d466f852124811c6659582570092338c0a18b9d08fe1d9c41b434f8dee33a2024cb2b04ae0d3c5f4804919523174025915302fa21641bd871919f20084035471984ae32a48a9885906f605f438c8bb3064a244a436c5210eb51c6612b8ca900960a8c4368bdc80932cac1a783c5077e0dd438c80491042246c6258cad06ae1bdc599491b8092208432e8be90096454c42c905106f623844768c6102fa244c192891b100a33f248dc82117660a8c5f0886d803601aa024cbe90dea0c2c024847f0d09012647088e711d2414443f837b22a6312c024835702fa0e2c40283251766328238cc34f16562fa41e283bf06ea21b4187891b189632c41ab871917ee32da48dcbd3009611fc878486d97a6208448d863318c221b4656491b88fe3424025891a9a13312c1ab8b3297a7197437a88211a1232b4625863308fe1a0c470911517a5342637a88210cba012c334905111c221b4630847f23c520863cb8791104121b6025866910b20dec4364be984ae050c5d48b95171a198446c854117d2319623d8ba498c71e5c3c886f50dee2eb4410c2a525052016242934a869f2cac12b83c5077e0dd40a187950f2620845ff834f15f629a4a4a87450f16197c29c847f17d10d3e80c87950f260d3c3c18bb8869f318c1a7880498c71e543c9878318d10d3e1a9817d11ae1e543c9885710b20d3c1bd91cf00e214e4010878b1a1120163ca8793100920860a190191656095c1e283bf06ea1e4c32c882119522e546258cb508fe21b440c9115244e11ba436c17d10d9) (ReplayFast.packedGroup 6 0xf7435385c70f450cf60c6838a861714bc9bd853085ab18f4a4642c38bb24b4a15ac53d18d90a8e381926e84a716c42db854f172a2ee45d283550a762c92122cd4f0a763462120ccd70a76330a11fc04b05e908663c88793042f1cac38d41c78e5603d20a1c7950f2619dc1b2878281eb1e443c9861c813b16dc2d4852d0b62153c69f8cfd1a2a027400040f1a22a301a04ec5050a762da2039c61900e501d639287fa80e71e443c987250ff1015e23f8477174101261e3898112950106328809c804f291451e86ab1445006e024823f048a050c00d8ba91732197c0398041174a015c4709115004e2e845ff8677177214ec23440278092050c00d8041174a01cc12285a90b6e111424e80270caa2ed429680f0804f050c00d8049048a2ea432f8041174a090444e8b89007a111424e863700ea01cc11f8b9900ae238488a9281171a019447188c10f2e1e543c980f5004e2eb40e38b5b228218bc5d882330cee1a5c593867d1771071e5d28ba90cbe2e6402b88e1222a4a045c6889d1712038431b8717176248843568b851702022c00b40278e42009a07acb9d17320edc1df843b177a109459c40278f2e1e4494186c9055a12bc5c08027089901d60a1801b009209145d4823f173201cc02b88e1222a197c3cb87910dea1c145d686510d920cfc2578ba1212e4a1a02bd1a328c61a14318833f174101060398049048a050c00d8ba90cbe08fc5cc879300822e8431b8057115223a449392930d022eb45da87090e1e2ef202bc7950f2e015c0a18049047e090400d8245175201cc2ad804100ea2e3407a8bb90c5e2e84a3188e710fe197c5cc8b9d076e0efc3c88793046619d45d886ff0872108c9438469217a425c29f85cb038e1ee43b68b23071a0e240c291e4838f2cec2728b4a80eb01cc02482450286006c5188ba880af0124122814300362ea40208ba100e6197c11f8b990c46194432a8219042e2ed424888e311820b545c482a30cbe015c85e8b8d0a06066c8bc40418092090411f83b7078a12240204073809209140a1801b1752090411f83b7078a11cc23b847b17422e94020c0412039006e0248241047e09140a183b7078a01cc00d847308fa525480e8d110083148429183490081006e024824500e60904671804d00ea2ffc33b8d3304a622ac41181c700362f741618d11032a15d4281884284a701d45ff8659243901d6024824500e6013467c802100ea071e024824504820da46714075809a206488a80751a66199c23640bb8872459203ac04d00de14e42354073809208fc3cb87950cbe11fc039865722820dc43cb879123c61a1437a807521ba02ec69d40758f2e1e4405d8cca80e711fc32f804d0092090411f8075197633740e392a10dea1c2403941c780424d0203ac04d184601d207ac54b00dd01d603a8d0501ea05b40ca818902fa33d46158c550a4a203a07ac47f0cbe013423680f5115501d623f865f009a0c2a037c7950f2601ba039c90919e101be33b87808093050c03a8073172a01bc6508485253a238c460807300ea050c5ca806f19421214024844f194a0ad465982d5184200f40e38503034e0cf409680e118960134474837b02ee2012037c073009201d41298c9b02862e542438ca508fe0134037801b003a2f3461084c711ba32cc951890080df01cc024807504a6326c0a18b95090e329423f804d17fe096c3ca879100de226c1bd8cad11d21314480809f19663324a2744878cae122499989eb179a51ac65642a382862ffc6118ba080e7050c03a807305462384828920f06a244542438ba50f26016423d91f911de489c5dc448780ea050c03980490cc2094c5cc82a311c2414493e8b85241e445447189031182121c5dc91cb171a016498e806103420ad45da87310c6a0d441db85a90f26432c5c4902d0aae2e8432d88ef0eda294c53d80f701f21d2a32dc473218a137c2ca455788ee0b52243c48706a20d9c8d98b8c890f1e543c9892525b62ec219fc7970f221bd438280bb17590a8e039814305462e8432b80750cc21e5c3c8833f23c61a145d686f501750cfe039814305462e840248253173201d43308473067e19fc31a82b517690cfe38289eb17590a8ea31807480e701d4039847f0096155a0e3c637090a476a039c07508fe01ca097c73111da1a5c81c4041976601041e483b7025d01ce02487950f220a8c03a807325c6524c0e342b58f2a1e44151407380ea012412982b500e6012c93b8cd3251a195c3ca8791067e1d8c2958521184a121c661407391d20dec025806f00e6006c5e882c30322330a15ac07500964a8c02591dd17fe195c02080750092096c12981430f2e1e543c8865b056a19cc69d8ab5098a346436889011992513c6a642b58cb649f432b87970f221a2c15a80010e2202ea345c67917fd196e38289de856b302c5ff87950f2219e426b8c1305470cfca2740758546012412d8ca904a6331c989926700ea34aa151c04904b6050ca4a84730092096c0a18ba904a6331c1e483b70b52195c80e82a308fa34440d08523266627ac6198bdd03b2349c15a828b0306285a151c04904b632a462e8473203a010412d81431752094c66383c90f2a0edc3c9847d1a220b0c55a8523056a30cc48d8bb302e2495c1c9865b1a662494695412f85862ad415a407589ae3022024c68b025e01245ff8ca90286)) (q (ReplayFast.packedGroup 6 0x32fc860925324fe355411a8c4286fb1e543c982c58cde1e0215ac0cf1a6e081415a824f196d0ad610280cf1a6e1e5c3ca82b51aa219b41308cd90c5e006c64b86490c8a34344898d48856b033c69b820504c24c4c66c40cf8036325c31c837d1a4611ec15a80cf1ab10ad61be8d2308f608143c98143196e0b1431183890f0a0d441b382b50e5d0e263968d5106fa348c23d801b192e18e45be8cd90cbe081429c88ef04be0e2400f8bbc8e5b0df469187950b621e4c2db872d196e44741be8d2308f616c42db8d590a9e4a62396c47b0036325c31c80590e5a35645f791df23f11cb623d8b5886fb197c00d8c970c7219ec10287950f260df40a18cb70d062ef442884771a1a097c5128cd91a921c14396892506a223ac907472d8036325c66c8d4905120f241db82b1196e0efc6a882e10e5a0afc55b48518d062ef4102837d028632dc00d8c970c720b143398d5116fa097c66c468388fe27ba1c4c01b192e1e5c3c888a31152430447490db07120a0c37a86f70d9635221bec37d177a11fc00d8cd1192d0df66ac820506fa2144126868290a3097c1024683996e017410281a90036325c66c8b810d06343489e8bed26463fda341c05d0352006c64b863923a23554605885111c6038486086831885236601a930886fb3564102801b192e0f241db85b1077e0f142db8c6d0ab2150447b8cb706fa23641ac84771a1a097c5128cd9056235241448ac691ef093410246838036325c01487950f22083411a8325232a355219ec26517790b6e01a819d0109081610286831a6d0816678801b192e08145de83b7078a23dc69182db1aaa0d1c197847d161d0b6e19e8d59040a2ef467888f71a46065400d8c97003e1e5c3ca86470c5e19c416d8cb6867b0cf40ab48f7867a23dc0ab8d5891ef33c45d9833d040a006c3cb8795076e0f143b88347161e2c241aa8cb70ce218bc3248cbe867b0cf41028cf10036325c3cb83c90f2a0edc1e286831a6e19c431786470c921914a44824b1aaa32fc6a48cd905620cbc1448ab88d07006c64b8205177a33c40c788f6867b0d44678801b192e08145de801f077e1e4c1e28cb706ee0dd4907885310b243041bd9327121a35546918af70a96083492286391a6d081667883c90b620efc1e285b70d063364102805b00be017460a82df196e31b41ba82bd06a62e246ac85590a822bc2102ccf1040a0cf45d98ba104a20d3e3ca83bf0f260f141bb83750cde0d3a3b8c01b0f2a0edc3c883c50ee12ece00d8c970f2a1e44192832f262a35525d0c33d040a006c1db87950f220f145d087718c8e1dc498a4ba182ae3564678801b076e0f141a38251196e2d7e1aa8b0895ef006c64b8791064a0cbc1968d552256310a19ecd37040a197c3418cd919e2006c64b8639067a4304471867f28c61c146868a251a910cf600d8c97220648ec6214205840a32dc69189ef0f2e1e5423d84751a6e343433886490c5d08166918cf1040a31b446b880d10a643045d0420599e21a0c66c8d2316be215c43f8853218208841db83bf08760f2419e82051aa20b8415f8ba108462bda5d0c01b192e11ec23a8d371a1a27b45128bed22fa35225c4c01b0f2a1e4c89b8c3c867b08846918cf10036325c2d883bf078a16dc6ac83770a9e0d5443d8c43065a0cf2102c673058a19cc23d84751a6e08146864b5f8cd601640de91dd182a135c6a846838d06098c69b8b5f08f6348a5afcb5f04c634dc1248cb70d0633c400d8c972476310c881884520a24bac6368b81a61200d423b8d0c96bf098c69b8249196e1a0c678801b192e0edc1e28013001601dc02e8c6d08ee11ec46b8d0d1a46214c8f790c1068e440c621852302591a0e3418249196d1a0e34182631a6d1a0e678801b192e18e4330868311c62384860905122064bac6218c6d16bb00c402e819701092d6e311878096b319cc1624b5781ca41c41d7902c969713d42bd852c967744446c0816f1b292cde65593ad0f6901b660f806c965f003c8db48b9822a4e42457c8b9115d2cae3b389ae965317b4593c75d18192c962fd87c49647105c3e44afb9a724712564c609148129ee203936694d317b46064a45881a0c048464a418fd2439a51ecbeb079928e62ae875c9463101c8b54a238b8e4d5c19f4a1787ca4c1a4f5c6a9174d24061e4890093bf173427980fb23c926062ae860e92cb0e5c84247718ee20d1248dc91b1bd5252ea2b87be924f1fa4853491b88ee37f2489d2e1108a1a12481cbbf0a4a4f92480c01b05611c3e387824d210923b602b9494918b0c04387489b87ca10e20c4c1891d09210e35d93a48d7b1fcc35e93da906f0fcc0ec4821883a5052407cc530d4a247c45884b4900b0f6483a8bde8f7325945f94763862e0e4420583748ebb438c307474b8bee154238dc40f1a8d1c661f1933a8e230d4c87d470f881a44a2345c4270d151b462fe86ad8bb6186a345c4291f0d1a16144870c8cfb0a24a48467589ae3f9232dc5a32059195682991028ca30f8c923461d850e38fa2bac4791fcd155e23e92ca8a7f18042df450588ea11ec6f0449189ae37c2243c5f90b7d1216829932688db0c5c1f4939088d31864800444f8a16114217cc6ff05f111360e48185020510967d385411dc50e2e31186290d990e2631c868086e30c943ae436987ca4eaa1b2c5fd0c350d266268dc8867f) (q (ReplayFast.packedGroup 6 0x27ba02bc02700ae0264124801b190a338c6549113001e00c401a8c3319f2206c4229051222a028488780f5145e34ca07ac5390a96344423a88ee814332a41a8920e8133006c642802719c60edc1e28c5d01320c941a38345266a33e41248643005a32a4106884520a2235a04ccc5d00ae006c642802719c60264197832d1a5e30cc99a803119f2092465480850062004c09685251a2211d4406409980ae009c1248c5d19c60efc1e2837519520d4c0bc8a2880af033c013872b01ea006c6428ce3076e16a41e285b71a22015c0cb8345186640b4196809919f214bc23a850716190266619801b190a0f241db8035144a0ad469384c717ba0adc0e4828d14b1015e688801b190a338c1db85b1077e0f142db8c5d0aa206bc4f7853d08ea092467c837519524cd41a983471a5e0cbc5834027819e1e443c9802700ae085c0978ba90b621e4c2db8cc7013202840b6819d0352068c62e8551186603741268ca9073224443c28d328143016c00d8c85227a02141268bdd006a32a41438cf900b21c34422905123ba135c6954099981204bc5d485b1077e16dc050819d035250fc62e80991a2102866638c09025e2ea400d8c8507920edc1df824d19520b7c15e821900ba44f45ee82af0141086660485b1077e31740f58998825f1e443c9812f042e331a0a1c04d08fa229a097c01b190a007c09781431a66086468880f50c321bd439091651a4e1084144863d10d1086600d8c85003e30d2097c0690441015e013801b04320bac097805700d209aa0ecc08500620762110c2eb0441088e4c1896703da2532102c4c722e5015e067821913de04bc00d805708f60df41028bb9196a32546908d4f03521a1c02c82f8840b033c02b89ef043204bc23d837d08ee009c3ca879304461e0c3c28623040a152c598949900ba0b6a102c2eb07920efc17085b10b6e43bc2a880f50c321bd4390916508420dc40d485970c66090402c82f723ba081442a933311ea44d467e8bc7180509061db85a904823282319c3b70b523404120c523205a0122111c0cf00ae27bc10c812f05d6090423d837d004e088c30c839522c90dc65ca8bb1048a0bda111c2eb07920efc170847b166232941b88d19057e088a1bec7950b621e4c2db871701ea348449291612515088e2d883bf06ce0e541cc90ef156628840f98a7c80af033c4f780570ece086406785b10b6e11ec111837101ea18640d4865c86e3006c64082890c69088e23d80cf043204bc1b882eb0482197c00d837d190218cc31c874104450df60678219025e0dc41758241003603d430c81a90dea1c5c8b2837d08420bdc6474241876e2404120872101ea5262343c5b10b6e0a2431a80f50c3219763908595040a156402e913c8c6b525ca4c437d8c720df2319c5bb076e16c42d485b72932346c3299335266640b46178a3314c90df623d80cf043204bc1b887670cbe009c3cb879506fa526411194970ca61c143178ae30dba19e2111c79315d211ec3b385b10b6e153c68d949915be1cc4a4b876d04461c1468c871715c50df651380cf0b6216a42db861922ca1654570855903f6017452f913d21390dc6175801b076e0f14638847b08ee329465086190352165c1208a2506e2148c656834d1966308414483331585088600d826a825f033c0a1824d0d062ee44f780578cba006c5c8863900ae11ec5d280f506e21c5c3908bb5176204bc5d64219804e033c10c822119361a0c1268b988443006c110837d04d50e263c8879327f245921bec37d293627ba1bec3890cc20df407a81a90dea1c5c390867f199e332c47188e1218241448be8bd1227a011402d8225058e2ff210cc219019d0e2600d87910f26085c63a437d80361e4c31c8633067a31d43918c8a86e31e543c8865310d90cf600d86390c6a324a15ac5a90b6e1a1a122c01b17220a245d64205803609141028c8a848b0a241438be08483006c1e483b7055e132c4804027849e009a102c28b1791027624189ee804f033c03980cf0f2e0f241df879304c2009c389866d2129009e00d83c9019e081413083b70f261e442d88797056a0ac413285b70a9e1e5412287250ff21fec26f839b07424c5419e8745013a009c1b88b51262609021b8cca503222e5219ec5a90b6e192447c845e848b006c1e483b7056216dc2d8854f199e2ec468c8245067a11f4568433d8036323c1448d3a856b191438e86cb0d92132415742058b6216dc0ab837d06ce01cc2a840cf856a033c69b820506e20e2419e8d22871308140678d37056a0e2400d8c9707920edc2d487932416310c1308cd913da2fb415781d9050e0724530438984ca32fa1b8c0cf1a6e08142d885b707121cb40a1815706fa32dc1b3866b06e21542396c389019e34dc10285b10b6e3564333872d049e153c65b837180b20ad40678d37040a006c64b826504c22ef465f8cd9003e1924905933318862fb414383710e5f4e7442243718036325c3ca8791046a081c1b88d548e5b356415a80cf1a6e08143968c6d067a348c1278265196e2ef465f925724fe310a19ec47d06791cb61c482b5019e34dc102801b192e0f241db83c504ca09845de8cbf19b211f43248d230342494c93f93331aaa310c1a68bed055e0ccc1438abe87130ad40678d37040a006c64b8539049e32dc1be8d590a7615043b68d2318da483c13281a110a6) (ReplayFast.packedGroup 6 0x2c3e34c92ec92f700bc02d915d152a44f217ec33321860832143c28705f925864ed896103de25ea583c1d103a60ebc57bc5a321dd2bc6203904c8437086c4bc4aed87da1d82164c27505912b7e1de85b30f9123f635388fc95a341045304ac78b8e4d5c5ef4ac587d24bc2453c41b114d2b062f187b4957f09bc01982688cb7196c8774abd8e421e9c40e4633833e18ca33fc65f0cfd2aee27b890695731aac90b44c1837e180427a84c117f52ade181907a95670fcc8f34a998c8e19143d64a7d88be1184261c4c30976144c2df44838042120c6a04a69801e002c0b34a678c3212542ca41719d5205c46eb40cf8c12033a227c02b089d29961c1927294c31f54534434f8fca0d3a061c57b018529662ea8b4a946717d48ec4a2f80362e42514c01b18e9289e00d8c96867f1f6c19f4285851a0a12510d18f19dd26661f3913e932b06ec98143ab87ae0eaa492d475188924561e1945e9227105c9ca490d8c8a486a147c3a5051d2426322891486b710041ad490187e2473247fc39f1a8523e630086350f8d23de30088f587ce104447648ef82663242476c7e9038e290217cc7e705f123ae3c893be91d3106c1e648a9883622a2471c41122bd0cd61c08315066922a637882e086830d041d148a78bf61f22451c513227522763e88aea910f0fa41a2486da7f21cfa434d3f906c91fae3f5897890a317ec9f94837862a423a15ac5e7106d094e42882b504a63b7a15ac359056a3d4a428cf8d056a3b9a41cc7cf1819203641c92648f2f3cd47c582871c651de60c28d7a8ee31dc40c38191032636023b8c7711bae06146c24771831e060c75447458e8a1dc40bb81831d091dc63a28d8502de36623a2c187032205ec6bd472d831e05dc77643a9923e248c430881725fa0ea421547278266222a357c32d21f91a861d78374869f1abc1a787c90b4616bc85083b30d410d3e1d783bb2142169c35042e58ef20d3a020c41304ee0b940df83ef079a0c7418f80410e4b029405580168e4701f410882668e3b51e44ca899b0d4a267a05ac011001602d237ac40f0bfa463c9e68bcf03821e441f38bc10fea1b0421e82cd14791b963638c6e8b3f12cc2cf850c8dbb10648df46cb88320cf2343c2ed22351a0632390a48cc31034182903c838f071c3e3448187ca176c824848120591976303863da08e463c5bf46358ef21dcc3174633a21e003c9844481a79a090c5e74389894a0fcc36390770162137455e909886fb103c9e2404184ee0b7c83d8041055d0dc62fd87ef08221f1a1abc6f119890d3e30087c4867b17f48df8e7b21dd0be62fd85d90f8e071c3e442f78bb64f4216dc6eb0dca18ba15ac35706a63d6a129cee706aa3b6203cc07f00f1090e04580371cf5090682383af03ad08862ec85fd07e640b48249425237e43bc0458e7a838f19cc87490a081e300a434090bb11c603ec54c40cf8f26107483840c38bee4aba05dc03b1956118c050c6530f6901d6078881880ab148c8684027819e01540e380cf00aa186401383b7077e02ea039c5cd23c9015e01a845c80ab27bc067802700ae015423f8c65076e0924050405580ae19ec013801b04da033c02a872b004e006c02b867b04d1015601380cf1212015c01380cf00e601d402a80c3042f11ec4f740f58ebe465c29740c380360f141db87930f222d741a2879519be32946179103108a4144061835106aa422469040c3a41e329203ac05500ea337c6528c5925d6214c8609103185e4cd4a4c89ee80eb01540618c9d1896060403a8c21266a30b465040758f221e4c03a40c3878a015400d8795076e1e4406180f5068a465400d83c5076e0d142d487910b6e14bc3af40f5a66a30b466e40c3818603d460c9335185a315207ac7910f26063403ac07510f9030e3c8879303020d4c975885710fe0e3403ac4210ff5015600d83b7078a31e46408c7100aa0d1499a8b5d18fa311c31b848128d1015600d8c710cc231e464087950f2201546238b5d183a227403a405580361e543c8835300aa30c403ad19518f901ce02b802700360cf40398c79190231c403a80f516ba311c02a847b018501d600d8c7918e2320403a8c4703020d4c8f840758036324c64083c5076e0d1c2d485b716ba14c460e8509162d01ce01383c50f261e442d480cf00e62d7407a801b076e0d1c17587fb163e2c7458c8305061240b45768ac314ce1b5c47f4073804e015c4f7888700e611ec6528c5902f20d4c87e407388f6085a02bc05700ea098c039421799be0cbc68d415782ae085c55d86a51581085e35586a71621055e58a8ac50d522c6a039c057019e01d4013807302ae2e945ce872700361e541db83bf0f220f141258217176a4c5499683450cde4cd41bb824304a5085e5ca801b17222e743cb8795076e0efc1e28741065e0d1c10b8bb90cde2c3c31786490e89085e3b3835506ee2c220abc01b17222e741db83c50ee2092c1a38bb5172a0d3c197815716be2ee2039c057019e01cc00d82171902086623e89ee842f27bc02b802700361e541db8791078a1d1410b9335068a4c5210bc01f08fa337c68d812fa64e01340c7884680eb015c0678027077e0edc21c87910f2601d207ac01b01ea31e46498331183903d6893832f0666309a02bc027019e015c1db80a1877e10e41c44057819e015c4f78ba908fa071c688409991da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c00b477f8ad6253a3bbc77f0eee18ba637c27705fe0aba201c3fd080e100a632c0a518c92d7e7e284791bb9246e5af891a894f455c2534c6581565082631c5a701291dae13b82ff0ed5318601882b498b304b400b80a505691dae1f7876a98af16b4648414982a60522627c6c30ec1310e1f785a509fa298c81680ab0259304e042930900b6079203ccc1303e201e44b44c35802e2f9e0a9937480f32f9c9de83ef00f242446214c1397ce26124a4c1f713c505260a4801680f32f9c9de80790f9a310c1f78bc5182640844a48c1d0bce4f948498b5526e61ec45fa8109014a4c7c2208017034e4d8a60eca110fb6282a568caad0fb62aa24a4c6bd0ca223be50987d1142121064c181f512991ce64b881f5127501e65f3807927790e5e49e81f512e501e6621903707de182c5e28c13129226cc6218bc513fe310c477937314262f9c6218985080a304c47793e50212424c052801702a62f1481b846326e61af42f785e91416298449788b30c1e156c98888411922155403c839709f61ce43c148ef9366310c5e289ff11de2b445098c4308223072568c9c514222f7c48b8ad1141523be6218bc513fe310c3288a13138a30d4508484198ae310c6098841116643b44f788ef014a313a62bc149021206ba477cc1328b6298c08485a50b4e313c13c8095017e23bc0ef4949a0c62d5408a839d12924e9c2d285a3014a313c00b81530ab249041dc9081061a13ba627c585002e01e49f54c4397ce3106a3789e2986b17b4563856915a92f9e61a8c4117de103c5f387cd281a310ca218c4d988e312e50a87db141d311e3e887d514192f9e5f78a11173e180c4a7840f21de056438d8be711ba3494055945b01de27fc4e2856b188e166c0394c478ad62b1a622c747148d310e5f3871a9883310441bd45d13c50e0e1c18836980b2f848c691931a4a0574a10915718092f9e5f08be6988330d46108c3da82a0ee4a0b814f019a47845cc93de91730fbc45c4c35986a30eea4289e2986b2e7ca3d42c5863e0b12619c013001604b2618c6072202336a617c22b07324e32616c19b257d30ae20c8220920f4f94089890721251ce6337849c8a531ce42944bd98d861ad43174591949616447d4473b8742471a32dc36b0e764aaa068c41904ee0fbc610865b17b2034469491ab208d196e0a281090cb5309e02e816a984b0f8c18490829847176c61083ef152a40b40088b9898430fbca1a4c1f8a66115e3c986091576115a485d1a7121530761d083091135306e8438bde81db02942d291e11a5203b2310c80b0c41133e303885b0bca2c5c95e84cf04810a8614b82a1079930662078c132259305608a81ae9827044c055945a98231e5486a46cb8bb61b2a363c6c708c1302e18486f498134cc440491bc980b12ac8d046d3a3221b4a601c30923912cb609b8b2c97ff10743c881c107ce2b243f48ba3012248a44bf4bc7a572176c0df87930bf616641b887ef05ee13445e393c30b7d1b7620c86dd21de05140684b518bb64124816803715f710545a8808b237d249e2088926956f1ac455b4af7a31a418c9d381150b4a02946948af7077203b48f04907814a2e6237ac40b072a226a35ec5e70d791b1e00785008a5717f420783e70fea1bd457d8bb286fb103c3c8860706fa2c4482344cf814e34a21c4c7ef215102c62f386c720ee12941c480b1190614ac26746e584ee0bfc37243698fee0da236dc5df21e61eb222cc69b21410d3e36d834e88af115c22c82db120e4532370c6050dc12fb6207860317da1c6a0f5c603284207aa5fec4c708c502b605380ad002d2fe6323864515652fde0ea83af28292e065c093e497e3022c0d68d3d005e005a5c0c60309ea04845f48c3928422e025f4c60309ea17840df81e5208e0904a1083bf24f52c5e0668b168ed313d42f08be90eae4b5c0918769099614d25f7c6030e36103c84993e517db090c8774be98bce13d43ab81230afa14c247ac5e711e92f9e8c68d248dc31f1c3e586e110012f8627e8159021e4b1a47ac60511e92f76207912c97b3106406881e2920f241c27c8d2497a718144764bd1a16648d25e6d2251a4923761f2840f0c79118e1f985e701760ad401f88dd08c6193c55948d5902223543074bc9a3ee424c9f2824323692f1e30885db259e06fc3c98599115f1344931450d8bf22eca259c4b3115e14325e1cb1d18ae1eb25dec4d30b7d2ece2ec87f50c352ea6a1092be974b009c2df4ba188be296245ac8b509691b2e1f79035014a40b405586ca973b17643f8861a973304248f042f988360be25cac5db07de40d4121902c972316946484a058d4a28125c4c7ef0c352e1e20b82f89703180c9b64b7d8c0a42b255bc27707620c741588c1b156d2d7e23f84791fe128ee2f090b30a6928b65168383070a2c2a516ca2d070228ea5acc5d90f692d5e17f89a896a317f45a5c15b21dd2cc638f86c4963b1314a3a46b387a61aca58dc413060a0e549f647bb88160c1457993f504560f043b387bb05c12c5e30384a50bca349458a83bf076e43bc73d902c962b06fc5ab85be86fb0f941be4b1187e62e1a586c6a30f9a4e92476c41107ce178c4764a6d802e049c09680a52891298e1f781d6947f0c549cf4a2b877241fa50dcef30a763bb207cc0f91456286c07f8a3e945703dc07d8a6c81f3298c51580f91619) (ReplayFast.packedGroup 6 0x281c67685650bda17143058a531346183c9b78c5b07ca06fc46888d3208222dc5758aab20760e4418b8b93198e0a5c07783470e82143c4d68a6113f9268e0318a0719da294c207856507ca17b42e2860f2156234482089a3136a298450649a391a62464468904115aa26c49a989a295ab29844e185610cba27f2555cb3314c22692529c40f061a40f45294a6d95d6274a529c063140e103c1f28a41942227142b0865d13fd112648c92371421037e06f844890f321e4590498f83ea2a924c6d42522f24f92031c06311ef42ac9de47bb872a1eea462c60b26dd223664a93ee90c72a1c3558aaa906f08ac13647d19bda27923b9c8cf15591ce62099146847708ec171471b838629b2036c01b00d90e0e3e690a9056b182c658906f0fc22de2031c9f71366253c41b806328f623dc508883700c601e4a3d88f7277a345c30088dd133a1dfc38e8c1d08221c6c1ee941d141627fc4e9856b199e0e0c04b82b5138915f6208860121de056438d81c10f260f9c3f48bdb14821f1c0488773288e0f322b5c4b710c64ea2031c9f70afa26dc2be8063106e1ce449d860300f217b43e889b113162fbc46e87d5136a15ac4d6457d80c620dc2be888d0e3602fc4a98079129a29844968865059224e2446c57d14a615f403188c50bda15f40318079127227ac420457d906e2634031888d17de15f4625883700c62634446857d0c06237438d941d17de103c03c8a15189e322c38e8a0313ae248425b8383012e272415a8cce8afb2fbc62384070bda180c46e941d17de103c03c871d131e1b5c5d388fb0afa0bac81e498f80f217b450689fd133615ae2b588ce911b263c56a44b78b8a22cc44684b695ab07d4557498f83ea018c4c787d51551263e2f681f500c601e442089eb12dd26360318837131a254c41b8063131a23142f68079127227ac4a6498d83f607d452a871b017e01e44b3895712da1b5c3ea827505de17b457847d183f625622bec99f131e26341c1899680c720dc03193bd17de51ea031c94f106e15f403181fb12d20c3c97a457d80f233b43e8857d078d018e031894e8afb2544a3e89370bda20dc1f289392746245c490904111661ef43b3857d128e43b456a457d8bfe13d42be854e80c720dca3d87cd00f233ac676840f0c062374906877f19de280c50a89d7070627240318ccf23860ad2677ca110bda233c4ce4ced83ea2612675c1f5283a261250fd47f143d33a60fa8e5481e3385c70e8e231c7a38d4335847701e129e63548a7899cb101c3c7945491ef179c47b4cbf941a4e8c4cd4c4f942a4e8c4d0457d837e17fc2f0857d205a335401384ab24c52d4e35286a91515290e5a98a42985f1f3ca2c4c15a2ae32fa5e5c4f5189d2e062be8b8092f725ec8e14b9982262e62260c79309812d5e015923e88971f742254b45837e502222bc1c108ad2cc61ce8c1486730fa419c4abb882630ba4efc3e9272522e61cf88b885930bbc16447db8c8a2cc23d7c795157515862b089de8eab1f6c5a2463f84ee2d5a227c63f089d18de2ff922c81e318dc078470f86021c3a142c78d05090ea61e983a88d6f1f745e541cd80520732221c5df088518d61f994508c431f941a783ed0c421d542d287af0d6e507c31a8ce498c71b3c38e81251f6118861f687550f61112e352940e8893112c224862094874984521480d84ea2032343c3d30d0d20361ed81b9062a2032256c1f5152d0ad61f5811f03a1090682383bb18c6090213fc4ad04fd087e10f803d00720ad2630c02f18c1339e134826f00660212036c27700d9338e50987d51415334618483e326b52ade5fc8692918b294c3ea8a4e8fa329443e88a528ddb2aa43ea8aae863f33442aa42378c9a0d32109c66b08e102be1f1916f056101b611b831f00da0f32054c277015e09dc109822d0dda396c05440418602231411b8040863f0c7c11c8ab699bf42c40da453f8f2614fa66ec1550ef9336e322931a99b318048574cd78c4e41a2669c2112211334627d8782995313d42978ca9010914be01a80310a5d32a602e936c8efb1df42aa453184de32a413340f581ea14c2667c5ff21de05646924cc38aaa13ec8b34b6d8f362db22a9c3cd198650cc2a94cc99d8e37746648fce9997188c97d484f8b72330a0e1c1c3109d09ee13d82b2816b02d489e4cc983163aba663d1d703a1331637985ac988713d46214cc38b6e4e3c1e64cbf802e1c9404a429780360f8c14b92589977278c3ef8a10996f278c65ac7e114151f6e3ed87e10fbe2dda659c6eb05c91f6e5a387db169932c65a787d5168d32b61f4906c994b32944bf4cab87ee0fe44d2421d843a0b6a492c45b0ca6249222cd42127bd04c622c8130989f0fc42d284fb0f62313c8504ca98c961a4a652c54b23ed3286229849c993b00d491e4c9b8c1613ba64bc0bd083a4d4223fc47f201532560e190728e6b00d401f81ac894f1d8439a854e8153129c054801686c70d8c4b1894701ee26fa474c79304ee23a2640c8d312323202649c061216d323e1f7902c9613202499881d0946b1ad49a38ab2945b28d45168b20946b28b451a838716112c2e5858b4d0e8e2d02645c9530ad6280a642c9dd13ca2f7c4dc4a638e4a298a63acc7517f532065088c7d938a2f7c4ff4c7993fe28443a389c498eb4dec6894c7189ea32423bfc77f13fd0ce61e08338894f)) (q (ReplayFast.packedGroup 6 0x18248c791f707d21e4c5e48c5b231a33ec370909b1a4a1ae47d181d11972490414e90a51ce9086e10d8311024a1b4c8aa860b1792316c40087550b211b4e8aa821b0c1210743c981c10c16018c5f08d0f094a17948b185bf0a9a25fc37087cd13150b26177877e854b1b4c05889e31426103c9eb860b0e561fe42078b9f140e42041ce8a0b14c224ac496881110ca181c90490ef208e274c09980bf0eda0b244d7899d054a27fa395c40f27ae1cac84042a58eae4b5c1528fd68da702c4a3886d313c51336207889b07c2181c90690ef231e033467d945b099a4c0486346d38da6253a4ecc9d900c51b4e20780410da625a24f4c76d13a527662f292cf17da075a465c8cb09ba009a3bfc5ed0dae1aa447d42798c1210748c791f714d233848da83eb18b6330413c8cfe816326cc4e284210c1602c4567821b19691da63bf876913b102c650c80b116aa5212058ca19284627a40588a3693d328f4210860b062204944c58c5b052e502c2c8498b824a0c44303860b0ed22f8403184dd0efe343c25285971a4a262c4f487ff19ee0b048dd86eb175528f62708a378082253a50cd48503fe286457b894e9433108465d945d25924e9c04b8a11136326743b989f69317018c30584a509ba009c5a2859714863ea42708310917f1db457588bf135d21ce5018aeb139d174e608850084f31e4c0e08beb04f20f32142c3d7080a0a121aec1c10f26107405e897f236a262c8fb432b8bea04fc3b6835c864f15fc66f42918ba61e341eb809b05224e8c48b89211106205419542918d56026c94893a2850b09d4353878d05220c9c142887290bb10545a542918f1a217419492a90521268e007800b02d5263e6ed81831d59262e048944492eb00fc22f47e581c2450a2d9cdbd03063a5a2d5c6730c5d071e2d585b3038e2b7a093c00b024d112ea3a844a8d430cec982431d87621a82086c31d021a4dda36dc7e5069e25fc05e86730db5233e672892891270f6c9ea487385de3c2a28ecbff236907ae25581ea87a70f4c28e421f87e6179c9d7821e90df09d4176887310de21844478293161a1a1a310c7e519661882448c3fd1125200e18a8381284d1ed63ff87b482331b5c1788fb28217042c08c80168ffb179c83193a10f6b4e949e48bbe8f3f15fc95745578bee1e442ec85571765091e82a82c3178219343fa85d907ce3354366808d011e1a64123479d87b20f7c50c47738d561dcc9d1477b8d564e8c04d877398be247a3a9c4d31629147628e93a88afb1b5c4a5451d91221a1a254c51d0ea612a20adc57d02b509f61d9827d19a919463bd87ca8acb186c2abc4d30a91091e123848120aa17e468384da848f103421f843d199a091c174450f85e624e2282c5510aaa13ec8b3920088974d6415b439787e21b0c32387b486bf1ff42ab8504864324d404d893885fb1fbc1b885fb0b321e4c0df85db178e1ab42689406846f09ec1e08236856b06fc1f788e88503173c225427984f20a0210ec64105f9078e2078296808327dc0ff80410f9a087419081e306be0e5c93682b486bf45540f1c3210382087402087cd081e0e5c3c883e729062e4c3cf93a5177e4f9484994250c9a45cc36681e30d3a0f341af833a895b25b43ea8966872f087460e804086430c84674839711ea12b21cbc21d008207d45684321808208740fa86ec843b01043e6821d12f2519468b821c853304ec09c8a8e843b01043e688ef290633b490c8a5681cf0bc4505404183fe039c14c89e3008247dc09991b50c12018c0ad821d0aca0c8446e899d0bd6171430788cf11a2135c50088bb16563232190c21d0aca17ac031804102b607ec4b588cf12ad0a660fa80e7152e07d402080630822263c2b2832119d20a642f5877315110c860208ce911ea018c020898f0bd615940fa8d17064215942f581f50ee50c862e28a8b14fe200c54342998fd21d3213cc0910a1d08760318a0682b7182420e918f23ee46d40e0879307ce2b245ed80911479039e02085c500c607d4073815b22aa316c8c68a37140e25dc4ee85eb083a18248da91f7231e2f2409989e504362784352860f11a2234c45d8919135e1e743b387411a4a03346468321043a2bba0adc0e703ea0104031915507de281c4dc8977083a18245e4863d13ca15844ee40e783ea01043c980630822056c0739483037e46344c2860923ee463c6538cfb19c2516c14c903c81cf19441f1841103ea039c9b98a070bd61594520839681cf19441f1841103ea07ec3c985c5140e256c4b389550bd615940e0860923ee463c307816711a6039c48c83cd26a625ac3f4916e82b701040fa8975290606fc8c68ac5130a09e40ad4975808219441f1841103ea1714031948326e6281c2f58565072e182431e8c810c1d0e5e2e28841072e261c401d35726a5143e9568c8c82b7056c8fb404183fe0102224d0ab134d0a3e1478802868f318410882708083278c0208a12852f509461893e48083520c0318a070aca07d414b804106fa33b2020c79100c6281c35e942527ca01042078c3080830f942f685c51306183c468904115d629844ba8971081609dc02081c319e50a5e0318a070aca33b414b83470bda171430788d111a6410448c8cbf14c242ac4c588cf13690d1e1a38063140e143c22489288a1f29b4187903a868f018c50383e519da103c520429780c6) (q (ReplayFast.packedGroup 6 0xe445039417029e30f40078113160e2fc42ad83ab958e28421c8c0b1241215742f685c30c1e2b1c468904115d62cd21bec29107222c44a0b909307e6179c66a808f27ca0424a12879103820a54305860706fa464c94b86d30f6a1c845df42ed85da0eac5cf89e68757281c2f5855d215602c41d58ac716f50eae14882ed06fa279a176c391052242ac21080b105da482450a89b7290241944eb42ed81624f948498b1101de025ca0c82ec8723133c14842ed934226dc4eb827505da0f441c0886f0d0e0cd4447874110be392c55942918756100c6818391132e42ac0588449037207f44f889cf135a277413a83ff0a3a0a44500444992c60e462018821075642ac058896903fa03fc503855d09e601cc224851d136a27e44cf83911a2e2832224c55d016203fc27980731322276c4f289a726520e444f04403852a100c4cb8963037207f44df89dd173e281c855844888070eac4b4920908062e7c503840f1426181c8778133117e274a201c1fd052a128c4c889b913b61e3c30390ab20ae269c4e58403101912d61c08890875717244ff8969075607f44108a0709e615744f1851d215602c407f807314210eae4b483ab13fe18340fe81b9052a15742b48a07283a2e7c69889cb094626444dc895f134e0c541ed8a3109ca2782224c9ad2412280c4e788cf10e50eae270896903fa06e414a8449132e26fc50189dd13fa2e7c50390ab241226b41d589ce889325a40fe81b9052a12d42248b9f140e13cc8559209016203fc039899f141a28544da83ab13a911262518c8513c227942f68917208220e422444b5a41225a425a81fd094627842f6875d181a112225acb9f081e070414a87910bc60f9c855860717ba129483885bf001a140414e862d269d0f1e2ae8ac6852b0a542e184b7096a0f1c62d85a1928e07d44be43c7896e0f1c25ac325096a12de14a85c120c6172225ad0ab0b21128e4b681fd13cd12861ee88fc852b0c94168829513090b4685580b081bf04fc279878d0bde06ec352860f096e168446888d31242128c250883d117622b4629911922d226bc08384b5074a1d0c168876f00a6037a14ac1f713c6076c9de946125920454a2d8097052a48443f0871d082242041758769133a0f743d1891f10c20a4c13a866113651da63f08a10852b25243f0829528c1163e0318981140d0a560ed93bd064a182c33082950a7204541ce8c5b03b621944498769166206ac24b858e91270c3c50b486583b6198408a945b2592341c1f087f90d9e1c748108e7d0ed2410a3a6c41117b61fa41ce874d078d1fb609f88be8fc34a243efcb5528c11f668558a968fab00ec9bd477f809a47b46034769a74e4b2490992d902d51d6e0cf91f68eaf171c2e18a488eab2094886472ba036150478446ff806651ca36fc3c107664b7a11dc6df04750b2e18b83e105961d8a376c22d00f6019a369c5e7252e2aca35ccc890d721bec37f90048d73403438290068c033fa42a08ef6863f0c7c2a8459181624ef22b7c6270c461e2a0c4c1891b3112b63c9860524bd101612a930086372aa43f08a96852b281c18d89b3016216442568323095e018c908856f11de07c44b4856f095e018c08a93a7012e0f842578063073a48440f880790c021e3c20281bb14220a544ce4601880a06ec4b689a1022a4e9c13a80970c0115be0f884af00c62d544b444ad8ade07c420281bb095e018c1ce83e100f21b4c2568b55022a4e9c62680970d72283c506899b0f1e0a52256c4ad12ce255c164896c8da725a42578063073a2f6c60e8079080a06ec1f08115274e025c35c8a0d13361e3414ac27505291ae603c8a1105de26722b7c4af00c60e7403c86b9130615bc5ed8ad1130e2554502891f12de2184449456f8dda260c2b7896f13d6262235cc4af00c64e9c04b8b5500f22ab454482ef13050a5614a93a28c032854627878d052b0f7435582948b230c8c2c889f7259251822c8c32300c60c6c4d980b109c201e403185ef0c1616440fa8049129a24e44a98c5b213e1f549e98947012e24bc2e182ef116625443b4860e8b2301e4031860b0c0223b40fa8049129a24e42c889508c43090c0d94591a13e025c177432381622612177c27505de242c19f4295922e247c44188610626342c14a431b863602c419181f715490c8e5a1831b92920c6c05883230b221f6435c8621155d16461918591136602c40fe86d314aa018c54f807907d604540e880970ee62a22369caad28ee2d5403146b9952e1f7c5564591816251949648bd68afb1a9c1ee857c863702c418d8591155207dc5a345918fc2278a266d06726590e461ed86a9013615aa191c0b1152d0c6e058860b140e01e4188812528ca2f5c5aa92c90d9e200438e8fb08543418c2d48115037e0e741f0840b062e285c1509300816326cc05889c4854b32e4646429d8e7a0c8a13cc6230479086e1378abf26110856131844082b7181c1f288c9162e4832048d1b50c12107490f809120623232058c2a5083a056c87b80b082b70a940ad8609083a02c41f0839d1a064f5c28e91b519ee1fb45ee9467042a01f447f8d4b04da06d418d9145256e4cb42c5875a816302c44f1415b854a086c0ad841d21ed056e152821b129e056ca4191b5019a1074304918f07c21e4c4ec93c519f613341c8827884370a94305821b00f245548da80cd083a) (ReplayFast.packedGroup 6 0x6e6024807f060e182405881b905ba23745038757149617ac12083d908ad06e6024807f12760c1c05882410636012403f82950f3a24e41778321067e245c13a878d009224d44a281b9253624fca0e8a07062613744a1431b809201fc68b8a4e860f012403f8d17060e24ec024807f126e012403f89510b8e17bc49c8841067e0bbc49080971166427c5b0858f0b410c1e024807f143d0906024807f14a101261208323060e012418d83830161090628e84b3060e090454b8323864614761838a5686471f3485483230ad2158a037c06f14550c8e65d830786460c1c67144b58bfe315c377831e864712d42b1874d0ac60f8402487cd064512d61838c1c86474b4405843078ad60c1c024851d06450c1e2b584b500922a3418380b08ad7158c25a851d0ad31f7c14e45638092271228ec3e10f9a4eaa25acd1711dd090602487cd0dc602c20e8c67106f1012625a804919c503b6076810917320904008872481db308489683b907de0744076902c8483181c08981091732349412044b5896a012452b44b5809212d4477894f0f66010225ac049276223ba1a7ca8522790cee4f48a1282c701740b14049869e32dc1a78793064a1f342088049038225fc05e867323ee46d41b68c1d07ce2f6c493835d079a0b3403c90d9261501263e684b5009251b45fa933e809310443e684b5038e0f9c3c9804928da179c5df93a5205a424c19d83cd0d3a4cac97c404987ce1f34305902111ea012225acc1d069f345c3e6897919760d3c19287cd235251945eb8bbf0c6a4e84a0d44b38f9a25e4a3744ad8606423220fc41f0d410eae1d58b4e894734a40f240cf819e140222bcc450721112e00a844a88a74fa437388f888970e7c08589de88131f3c2be4401a662112a08cc7d702310f062e68a3e875714e443c406f80de0eaa086c3d102190b761f289d8838f0ed40e3429d864a1642075c0eb053901060b6804081530b7405441318b4e04c21d5c3c10cb50df62448bc2854f1f3c8354291891229f210ec029043901fe14881f1054e01fc5e28968862717ac1be414d86be27ba03fc99d13fe05342728a0b062610245ef89170e8e053414a82a700fe115c14881bb0bde0eac2c283dd0f1a1d7c1f2860b0d4e114c36790230ff233744e98401062a220c13a84a288a70f942f2885b213e40b405381091869102614a89c48757281c1e389c4862701fc50842c993f620e44d5407f829a13945058295054e115c03f93e5212626144e2810907560e845ed83a107ae17bc0dd8a13136610241648a3113ee0c4c18a80ad13a60544205938887570a9c1f39090829b27bc03f8295029a26144e285ef28560eaa0a6c2a708ae4f9484980ef012e053422987b313ed114ea1584530b860f945058a131652128e84889b288af01fca36445397a6326a221c987142a1fb44ea4435886a38a4145948a886b3d1430e8fa088073d947f092eb1ded0ffe4b981f112b50fd631081b487234d5c3d042a7854e278a16bc22b14562bca153c1f7052301fc4c2421b82aa416a0a6c5c5088e15a408d88d30c1e16742cd84b2823722b445b859e821b0fdc90340d7873220da048c147021901fe30582910722024406b8bc51a2e2f748da80b900fe035c1c88d170299035e0488391083a18243c9829103820a5408d932916fa035c5fb85e1022e415c85591b5231e4ff4896890f206232e406691c3007200ec8cc8a3b0a6616d469c8c9f228a09b206bc391083a046c5be9329052a0fd48da80d7083a505420e8793038247dc68181450945046e3058295052202441ff860b05220e44048814d0236086c4009438843702e430487930382182c2ef84d3179a01fe06980cd216213bc229807f1942010c12d81b4829b024430582910b1613ba08dd1b5072102461c8841d0c121e4c14881c1052a17740a6851d1a064b0422b84ad0f5e345c5ee809105ae046c5d183cd0866086c29981b5054e00bc69a421b829a0e440e0860905221ebc68b92c1174610743c982951a06177425682d701220f34219843519ee46d45cf91f70b16135c6468cb90d8a086a0a6c2910382232c14883910c12070430587af029a138420e86e1100202f4375902f192d05361c88291052a100c8fb939b191a110c0e085dd095a13e4960841d0c121e4c0a6814b229a128c06687a92162307a201c39125820a4420183110c1210743ad91b50b1634e426b8c8d23ee1074304814d195e32e4362826e89474ab4a1991f288071aec36d439185220e44503857f09ea053c64843918722128c201829103aa0ebc5e293a10c0e482416890ef096a04cc4e983150702222a25bc31507021c9a25ac9db0fa2462c4e543918946100c14893fd012e2f149d089a113f628544f387730721128e2678403933a284c1688969080606e4575892919ca112685589b2880748244e943ff83aa0ebc08b93a109de44b42c5845300fe31ec29984f7262a32821c8d0ab136d0df62b18a2285db0f4425a429185220bb45e48821099e0df45b28a070bd62dbc5b18391124222cc8e0860e87234e8c56e437d85220bb426791f7028a04cc8da841d10422f2485580b1140e17ac2ae837d1a4a044c1c88d1728b6025c563855d13f2267c38e8a0d07ae15aa1c8c55d0bd6170c30586e10ece23544d7437d8aba17ac0588ac716010bb64ff829105da17b485580b106fa)))) (q (q (ReplayFast.packedGroup 6 0x7c2101c4e70f321fec18881250d9e1cfc7d88adb0d4e1a9456941ff816207d40a8804900f2073c24081ff0fba1f4c2738b7883ff140c19287990ebe1d1c27387fb062204947db41f5809202c403c81cf03ea12043cc886d168107d60248079268a120429c80b1039e0eac3c2815103e907f695f90ef03f70ebc66641f5864a1e64281875f0e8e12040fa8fb509ce04920fac48109ce0c420f8c7d316e1073e24093450f320c940b691b5083a33dc3f580ed0622049426784e3225a006408991bd012e470c01c803b039e078c5a08b6316d62b743ee877283c71624299908b04d5073e3cc83250a061d1c3af81b99b9e3d647cc866b08f21dfa0a8c0ed009101c623980708163012403c85fd0bb602c450883f327ca078c9ae8b9d199a30b2058c15101621f349f18a1082a3012405887cd01da1ff450840b1816201e40248151184601249a2833b0a721e14240812506223ee43fd81cf03e105465e48a108163012403c848113c501ce5ef891d10e21d1c19a83d9100a0cdc17582f1040630044e84049930a01e40a880b10092284c4d987d300e642d49fe899d012e1dcc26f89f680e7012405880790bb6138c273807282a3261403c84e7016201e42ed804909c601cc2c490b527fa137c17b80970f9a26c44d9407387f606ec50589ff136627bc3ee82f109e6157c4028073050a03bc647899c816302c408cc4e700f102c603c8049016225dc4b88983178a0bf44be89890be220e43e78c1a816326cc03c804913c60bf45e285f3016240dc5058a1313fe26742e6840881630f645058a13185e27da024c07909ce284402489b280c71f9c0314049809201e44c283f320924e8421080b102a22efc9d294110f6e0c94a0d919d0232282a0a8c78f0be606ec9f2810907e6412404b93a107f21e441e887cd14160bc460689291262205c88d81b9133a40dc54a8151039f0bb44e9415182a21e3c2f981bb07a20c9429c82f1181a24bc49889f713fe205c2e584f3223620bc1bf85f9093e08c49fb81ce81634f941f990490f22108419281bf016207c45df93a500c6107a0f8c7e7142502c61f98b87142501264f180b12762139c02440b180f2137c4f1807914220c943fa80b083c71fc442141b990be0a3a0adc6751ccd037e701917081634f940849425177e179c5e2935f106a266403fcbf5088101e60208a0880c74e845df93a50c9a179c0df85fb28364d1c3b08635220a1344592404996ea0106024945d0081012602081fd12d207fca378041808251c402089e3037207c2020c969009223dc4f1804100924ef4168806302b64ef2031c079277a103c0318a0707ca0a5432e8a4680f30a7449e404992d207fc4f1804101be01243cc807f00f2281c85a930f05ba17ac2e380b081bf012403f90b513c6010403c8a070bd6171c06f930f0163183c4689041009201fc03c8a0701620b3444e8a1281bf012403f9037216a010403c8a070bd6171c05880df13ea0b2451c89f081bf012403f90b513c6010403c8a070bd602c40f189b301be27f4501897d137e1a9461786d7080e0a849b383a5139e0cac15e87c081bf0104024807f216a078c4d989e300f2281c2f585c70aba183c468904101be20e4120831281bf0124020807f00f2281c2ae89e30b8e02c4507898913920a849d380df05dd078e024807f00f2281c2f580b107b20a544fe8a03185e26b20dcc049184a01fa020c1b903c625ac0dc81e3009207d43d987f3008224d4875807e83eb06e453581e383c607ec0fa830705a22542183c1f50092306403f41f5816201244c381f512a201fc5e28079061a28045038a17088507ee4f281e38092278c35e87b300fe28da0dcc1b912d2078c18381fb12a201040fa815b130d07ee50685ed009201fc0fd8bc505ba01e497f8a01136a281c2ae8b26860f27940f1c9e303c64ef40ff804900fe07ec5e2830726d2012403f8079140e4c3c2f485ed0eba0c4e0248aeb15550c1e024807f178a01e4503930f03f617a42f689650c1e2344820898500921efc50586d713650bbe05889d684731e44446406d860609dc2098c11095a08e403686b105610b76024807f01622312168c15b00810b361868a1713a506e650980b1837202c462041b983720b42037ccf324d21bc403742958bd601241e341ff809203b403f41fb809240dc03f41b983f606e40588bc9188107de072812c838f143c4a640638092018c03c807e837302c40dc81ff13c506e605880490c1606e40e385c707b207dc14a83ef206e018ca328a070c1210748fb863d026631143d0891711761b843b389af148d0a56058915483ef071c1ec81b9064a02c40fd829503ee03b44c2429587de07540248079140e17ac2e3906116160e420fdc0b11875071e0dc8a5103f607dc0fe81c7130d07ee05889e4838f03b44b541b9809201fc4a740b1816242ac0588049277a4da403f40b183f602c40dc87e90822071c1f387930e9a0ffc5df93a527ca424c14f93c7139907ee0dc88f512d20c940dc87e90822071c1f381f1159225fc3398bdb124e47dc8da835d06ce0db403c90bf11d60b3498541b9852a06e402081fb02b625a214acced0373253c14a8c2503710a569de81b928da345c5088a0b130a012403c8bc5238240dc5b28a070bd627dc4ff8ac7138a0a849d389d301bf025c06f42418542270a0f8c1f11309) (ReplayFast.packedGroup 6 0x50543fd83af09d63332053c07909ce029a056c75f142231e44f7899d13fe27dc22386ab1fe9029e0378a0700f2029c06f80630b0617dc2ed861b0ff603b403980ac81db176c2c184f527fa14bc2608c74814f01e4273806f140e01e406f80a700c6160c2fb85db0c3601cc3fd80ad99ba284463c898513c627141fd80ac81a315d46f9406380de281ca128c3d00f2137c03c80d12742424c2ed806f140e17dc03980970b062e7430d87cd00c6020c4f189ef133a282c4fb89ff138a274c17984470d5222d4086406380f2176c1f9807316224f9406881a3032e01bc50385f70b062e74031861b0f9a03b45ac86a30226278c4c2899d1426282c4e283fb0bea265447d89b30daa0b5a076c0792126176c1f9807316224f940688197274201bc50381bf0bee1e44a1290e50b7e13ec59b8583173a186c3d384e3130a27bc4ce8a0b13ee27fc354844701d9044e1759319024903460378a07037e01e42fb85db0f2201cc849942521ca16fc27d8583173a4e841f980d117f21d845ac84c90716138c55b40ed9df6077473540df89c601e2068c07927420fcc84985db00de281c0df85f70f2201cca1290e50b7e13ec59b858301a20532053c1171a264ff42bf8bfb0faa216c0d692c3014e0522068d0930b0a4e845fe849c8177131c998407380da01bc50380790b062f9c54a406d80f22a54610801300e633cc039827700f201bc50385f70bb6160c30d87cd152a054c1f780d101be009c05d885106061c5c11d806d063d02ee0378a0702a6004c0df87fb209602ec2a940df82a61bb2068c07300f201bc5038583152a054c031863f096901ce03c84e700e502ee0a9877c80e701e40378a070bee176c2c1861b01761fec1f781d5205a03bc3e68a9502a640dc9b28c9119ba1f0c2da82e728260dfc06f8cab01a226cc4ff80731421037e4dc89e513ba0f044e540bb80de281c03c8a9502a60fbc2ed902d03aa40d42c181bf0f22018c51a80ed26ca324427d80bb01be4c7c14f8b58817701bc5038583152a054c2ed83ef03aa40dc9ae9035017632442da936509c61ddc5fc918705ce016c0a6406f80de041e9f3807881a340d404b90b5138e26f44e189bf05021a9448f88b109c6041c4dd406f80de2712048c5fd0db901be03c803900de1f3404883e5081a4ae421e81a727050246037807901a2024427387cd01ae044c50987d71415044e9d286a32126025c9d0803921562c841d58a97168204fc2f984f309c62ce42af8543117a22b408393e316790246068806f0f9a01e401c80910213139c06bc0d702121f743e98b7882132d1c3e78b4e81af2ddc5bd87d71699034603787cd215200e2048c4130bb606fc1f993a1177e4e943268761182209dc9f1827c80df00e49ec807909ce01ba036c1bf07de40d4052806c80df00e4037809101a242ac06b40d1812203440378079168e2c845a78aeb125224649a984df16790346048806f00f2034450880391856035e4c289d31006284a068c09100de01e401c82bb07562d345908b4f18564e8418a85f115d62a5c5a0832b125604fc27988110a86157c35f409180de01e401c853900c617ec04881170b1242d40ea93fd079e05144f189d3141626741c083f705e61a9c9c380d10b9e14cc26389f681a31d04885891f10261c2c36a944d21c1024603c85fb00c601bc2ed80391422024406b89ff0e8e274c4c283f701a202b206bc9ff07f617cc0dd878d0f2606fc27987470b9a2f7c48b8885093e16fc07582b5015b274c505899d07021ada048c07900de018c508878d0bf600e45a084f30b9a2f7c48b87d9107a2c840dd85f322d2221405f849f0e9101be03c85db007206fc9a2806f015a02443cc87fb0ebe26144ff8a130be606ec3c6853909e61d1c2e68bdf1aaa245c82088850f7a127c3b385f922a22aec89840ad8bb6035a048c079012202b48498a10815b284403780ad00f1024601c80911529035e9d085890ff64d7a056c21f007214e48a88399021202b403b91d328a60b1406b4109807245441f987910826176c29c81bf04fa3354608808f0a02121a048c0d50c7d01be03c9345130a051403c806f13c617ec01c841301220bdc3e485890daa267450589ff05e61734250409180f201bc4f185f3028a00e429c899d141604241d883b30226045c2c4809127fa104c1158399209e1dd41bb902b036a02b4945897b05d1044e1fd8c7d122e20f408941098d4e0bcc2f981bb0bf61e4c01c84130bb614e40df904903aa40b404b89ff021213cc3a385cd22661e9424f82730ba616fa0a2c07900c62842089c41304560e643ba837506ee04cc945907903bd01be03c80390a7206fc1f78a95184223a4009806e81630104570403980f24f9c01c89c4809301044e0403982a2073c03c85db009212040588799007221a42c48afc80734d1424080ed0f320c948fb91b519ee1fac0a28311099e138c6928113237a470c01d803903c62bf20a8c539009201e49a2850301621d1c0a883250f321d7c0fa8785039e12040f884e7062204947da83ab0fba2bfa0f8c04900f2140c058874702a20c943cc875f03ea073c9a281f083eb12049a2816d23ee46d467b87eb028a0c4409284cf09c634946048019022646f48e181b883e32f7c48b8b03230a2bd20e7c049016201e40e781f503fe07c40a88481099e080a0f8c7cd0e7e)) (q (ReplayFast.packedGroup 6 0xee407880a1008503c603c860309b612ac5d440a180660efc03c86031a4a02842ed87528143180c01981e11a4a13f42ac841d082a01e464880d309c6137c99b831f010a103c1df80a10bb2134c64a40a18c32335c27380d70d8a246c82f40338066333c019860303d6136a021c0cd08b23492019d41d2156057401983b3076201e418f81c109ce010c0f183ed07e623ac0928311078d010e0e0807900660edc30190ef237e134c22184e708ae138c0ae831f09be010c05080f10ff61b42078c07909c60c7c82f40a1851e0f841f1812b01f21b3c05c823b13263862021d41d001642ac07d823d038201e401983b70c0643bc8df84d30886138c0ae831f09be253c050828f07c20f8c0958043218a437c01a8771086209aa021c0b909ce1b3c095894f02be1a4c325804304ca03da050c00b00f2180c87784e3063e02845ae913d237a0ffa050c1c100f200cc1db860321de46fc269844309ce115c271815d063e137c4a780f101ae0282078c0790c0643bc8df84e708ae1fea050c86721be00fc05080f11bed03ee0e0807900660edc30190ef237e134c221845709c6057418f8293054e137c273894f01f6078c1f983da81f7188c22d894f19961fec14783e107c610cc09580b913de03de16488e5059a055c07b80fb14e90b2605c88e507810a4e27184df0c46116c2d285db0a9e19bc1ff83e107c627bc0afc0b90256253c472836c82bb00cc1db807903820a4c26991be82b3296401f9044828b2c6407b830681a303446ff86fd1c09034637b87031c1500ce068803281e3061c23d8d8681a3226403c8457237d028623e847e806701e444c831f09be253c8df80cd090200cc1ed409988b651d4050403380f2138c4f7807909ce137c0f181c101320f248df84d30526226422180cd0902333c271831f006603c486f84cd129e034413087710dbe04aa068c94f207a056463c80d081e309941318438806701e427384df03c6070404c83c9113246fc2698443019a120466790ab09c605740af831f129e180c1648b5d227a00cc078916f21ee0c2430b82b3009e2af41b18c7902890db61e081871c7a11dc71a40f1806600d490f86cf0c5a18a411e87830186105c47280f1086e11b2078c1590d7203c2164d0ab02ba057c1e4831f129e01e41af90c5007e1dc420f826b061210dc90f92430c4a116a149c5d5009d08863eb8a1282b315b44ff409980f2137c30181590b76136c03c84e3004e1f3406684e70f221e4c18f860321de035c9218481087e10f412f826101321b3c1cd812b04760d8c61b4099880202620acc07909be180c8df90ef019a1204204815900f246fc301941d0382134c11085bf21ee213a110c61722d9056603c84df237e180c87780cd090210240e083cd02b2169c30b8443087a105c1cd836c82b301e426f91bf0c0643bc0668481081208841498079237e180c877815903820f3426985bf09f6511a153c0790c0607042b2429380f2137c8df860321de03342408457063e253c21e84390fee0bac0ca861913ee1b3c05c8a0b04760f74149899f13420f7c15342938ba209d404d82c905250f764b5896d12ae0f7415344818bb62e5466a446d88da06140c38fbb08ee3f1a236c46d1d7a11dc758446d832611ec755445780f2070464680bd0a9a134c30b853e888718542a4441f80f2180c0e08789047a093c12680c30c46116c1af84d30c2a151a20bc8a10c35088603c822103c6102618f83ff929e0f6e4f183cf83f225a21c2c9e3070a274a1e3c12b145a0e8c1b18e98874b0fbc9e7431f863e0e4e2c18078863f01e40a780df072601f49a28821074a180c2aa831f0cde05321e0ce1508ea385a1d2c14f0e6a0e4e0a794171a4a13f46484391a18a3f5a0d8c80908ba00d40d8423787d20acc11b82ae87070e4c236435d8bea20e219fc79301ae009a19ec16f1ddd0cde29187e4866b105c328432b8a7614f47834323875e3512190c5d9072d0c6e2fa8c2e86332a5c0f68a6a862b194c5ac411382262d1a189c62b0d8d0c3655487dd15590c1e58c80fb14e50c0e2fd8b8885ef13d427e812c85df17dc2c18bb285db0fac8248117236a090c8fb42e79eca3f941638e6685bb134c51042d78f9e1582168cae315d21f3c573429387b64ecc14942cd9c320b26719818d1c7d065618289b283172cec88887788313062c0c48195031a35ea0c5cd951dda062c74042c59dba15047c242a194b61a9c538429f96a62a0c3538aa0853b218c54e429594ba29e4537423b8e3a2f0411d80b10d5207d2147c48100f10a2e187843e850b263c0c781851b1109f62f88a7a84e70f549c34241892644820a1c18d048101060208142848301042bc423b808227ca118c0410fc5087e0208570840701042b941ff808215da0fdc041149907d60208b7283e3335c36241e3838214ac9e68557179d077e0f9898483ab1fec95c87f8839f18fc26b93808377022c9a641ab84ee4e6483d40638bb6418c03141a38bfa46fc61c833c82a32e548fb41498e121c1c3808fe11fc63f943228888828b3b0c23d8eca822b0ebc29b40a580e601bc1cf88b9022a281c18c93a718420294392814900ee06aa09fc2eb0f2e0a241458e1a822f176c6244113955207bc53b40ed8f4e14b2053c06f140e505c0fd941480c701cc0378a0700f2160c2fb85db0c36018c0538821282e) (q (ReplayFast.packedGroup 6 0x39042328e3a80d337d4024c4651bd1010610c84651b8a010438f8b1d098a1f6c6e8853b09de030c5034041843211946e289ed003a372c159821908ca37144f68d5d051a192456c8dcd0cc6010436286931ba219c429d8db922fa0164397404189ce02c200ec0211b4e0124791801d0322253a010c02100923c8c24c848d1e4a3c840348f1f02863a3c038853b0a7a0104796919f1dad01c60248f2300421264792848d1e42197c87f802100923c8c0348f1f11ce231c0c981fe8083012479185390a7a0102034c02109323c942468f21049a460478b404190f63b5a010c0491e46085c79284651e422eec27080491e46085c792802104ca3c7a010c0491e46085c79284651e4219243628f2d04a23c5c1aa920f00923c8c10b8f2508ca3c8432486c51e5a14ec120850310ae231c0c98202803b0124791821900423c84245804d1e4a197c1b780491e46010429e8ed7009a05b4455882300d23c7c0cc8e8f003a01c2034c06906fe09c2020c04d02da012479181ff11864454235402182da01247918041009201a4222849d0cde01e42768021009a05b47918a2918e61a3c24180711e56206440f8733222a231c3178075202211bc10f8f170cc6140c79486810ec21a6434f85d907da11fc1b5917a80eb012479185390a7a1e1c76b839906e650da020c0411e5901260db8f250092125c6d384891e420134010865f00e901262958f21009206dc79284c51e4e01e430c84eb1e5e07ee3818a0a809306dc792804908ce3c82024c1fb0a22369c0d28e8f03523c7c8e880571e563f5c2c48331009114460db86831e4907ee0db8f2503f61a0c6d341fb836e3c940fd8ed708ce236479041fb836e3c942958f2123a228947958f2703f6165c02b86150c3213ac28e41fb8a563c84288857b0a463a3c0b781fa8a5706dc2338f248a530e543ff4511836e3c942338f21006a14449848ed68a3b1eb41518f2e8a2306dc79284671e42144478f927f1d1e05bc4a745118a3a253a0dbc1b70a22253a28ec179030a3b5c5ae8e8e836f01e427381b71b4e01e42c482411e420694747819f1dae03740d48f1f02da126c1288f1711ae24444298f2d106219bc5ab932d1e5514460db8da704ca3c7c0c28e8f0a2205e476b4511836e369c24d8b5c836f01e424a84751e42482c74786191e5e060c0be84c509d6282c79386f915b23ca203ac075036d143e50d853d0a823f32279c4f3138914262ed850e8073176c01c85088a1f01bc284d36b140d13ce50889f712d227fc41d899c89d33c548138ed51ea203740b781cc89bb1ccc2d544d989262d02267c3e3204112de8fb80bd12fe46d425b915888fb11f44be430b8baa0c2a264cf4308ca3cea260cfab042e3e9a166c5a70599123e7c984651f3d11ee10b8f9088e714045de421f88e6087a0ffc47303fd11be239846e88d711cc23544798ace27ba23bc55f13dd11d623c89ee88cf11dc4f7446588ea27ba22cc46713dd08ee23289ee81530bfc05441f18d12116207dd41703e103e607d80f883471a8c11d41218242068a114c66b045105f6247847a80a3177c0be404380a2010a19bc19b066d00e615d80388897004c22544b78a9a14a2120c649048112d61ff92b088bf00fc22f84b389be01e2054c41b015108a602c88f1045112b63248974824f004c09344a1965e1d9224fc1f3129d124e2b689ee890f2c643dc8acc890342e41a2930122ee05aa23fd0a115da1eb223ec96303de2772212c4250a7a14ec773432b86563c042a0900888f7253c2c490de88db09dc1f1840d079911665cb822f0cda291406b445789d20aca223cdbd031e3d7a221c5cd224a144220bc5f7082d046e2e5811a8863137c123429f938a048c4ff429d853e0a7220fc9e308130e1c4e2435f837e0704164c2c90631062e0c281791d0d05ce0da8771129d05c60b8817303150c1e4f7854f0d8a0d7a0d6c0e501d206260d6830682ff060c0c38df082eb093433c4171831205c40ba817f1b0105f63a78c7e82e705cc0c0817d1b09100627c8534862b48f418a845e87ff176403c43dd8036431480e84bb181d0d069d2834086930d244f743db93de11dc77043c98676281a1e3ca1114261f4c4f143c194d2444a1c2c385129d0db622389ee8683428c095433f89ea49d2183c745129d0b362d7861a80db4f9c03640f18bf2176460281f104721364078421d8a120872164c1f303f2255211ed0ab04790a9e38a8984852712dc50341e98bb646f4816913d00b607a2135d1f700c246d2110c31f140d07c6a12860317d226340f240938126498a0f5caaf0f9e2ab20afc1771b1105763138b5a827f04fc95341598f220cfa07bc1591741010e3329294806701e426f8033075e010c00680f122b64af407b840f0811055e4d381f912b103de8248c6519a903c60218033082a1074207841907760ebc0f080f101ee01e418f894f09ce18641c280a102ae3bd40b78eae82af03ec07c825f19a60494774816f1d4903ee0c181771d1903e66c7816f1b4503de078803303c2103c1d7831f1922169481683fe81e301e401984e303c2010c20a841d006200fc078855509ce27bc0f8835e81e301e401983af008600dc01e803f0062138c20a841d081e10641dd831f09be139c4f786190c2a253c1c280a112362d7c1308341055e1ec463140a1941608844f140438066) (ReplayFast.packedGroup 6 0xb3e3238649034e01e430c8a59039a013c1328ddf008219146f1864b1b560a24313868f0d1a07d402c82131bd24a2c11fc2f51bc9084e29d8a06839b069c02786490c8a1a3c10c81cd04623f8a0e6c68f0432069c313868d0c8e1914324864b0082013c0fa80790c323ce400f8289047e0b544229051114a056a0d3c079009e010413082650c96192432286470d1a069c9778dab1bce37ac6f182890399069e313868f0d1a191c32286490c96010402781f500b24bbc3188219034e3cf47f18ff917c6007c3088429048a3fcc109884520a2229426b8e6a842733f40118235041a3ad419288af18f1069e322864725de013c020864b0c921a340d383191e81069e313868f0d1a191c32286490c96010402781f5003e0a2416a884520a2512c4528213059e1c1c3cd81a6859f39c426b8ffe842739b426b8ffa834f0104130864b0c8a1a340d341f5849e09841328f691eda36ec78c801f05120b54422884d222a0dec0fa8f7100f21c1c3cd92ef034d07d612782651b7608647b2804d0c3207d437d8f6b0426135c7b78e530cce3ebc238816d0a72299a027c68f08ea013a122c70105f508c630c80788427459c3e18528809f093c132868f08ca013c1098dbd00f20104132864b049e36943228dbf0512191c6e082610d1a185430c8a991b860736383879b034f10a457280af1691013e0e6804104c2099432586450c8e1a343478845126609145178daf1b5a2e3c0d3804f09be185430c8231153236dc3db870701ae2d9c1cd80af096202dc6ad404f971e28bc0fa85970b2a1bec28f804f09a236c2122c04104ca1914318802d0e1a1a141069317050609140118def064a35840d38079016f00dc26f85f921ca02dc93193fa846318646db937f08521c1c11842138d1e09940208465039a1924828920f06a219ac0de805923ba445416780670a72084c2ca85930bf20ccc6b98bb1175e134c931433389ae13445c28b8324c5084e2488d6e839b010412782650c961914323868f042600ac0e685371b82380416a867d00b221146ba905123ba135c70342139afe35f46c48059005a0b5433e88451aca41448ee84d71b150736020824f04ca192c324868f0a161194109816d07320ccc1678dbd1b4a06840e680dd1b210cce1cf82650c961a343478845112e08d42278dad095e13bc2c486150c322a6463c42cf8cd601648289115241e47740de80670a7232e416784d71be238240d083591b3d0b3e6b78d7703420d6423542b18df61a5c15f86650db1084e285802b0082093c132864b0c62084c2288897113e414416782351b4a016433581bd23ba35a426b8db084271a3c232824f04ca1a34257894f09de0d3411a8333042621148289115056236f46cc920f0276019a158c24f04ca406402086490c8a1a3434786150c32057c54c82890562524490791dd00ce04ec6cf84d708d50d3602082650c9619143468daf1b5a18646db83198e0e282a109c4af0d1a1a3c27784650a16010412782650c96191411a8333108a414488a82130a8e36f4144805923ba12442ae42138082093c13286490c8a191c346868f0c4a188c30a86191532084c2c9853509f20ac45f2920f05760d445348cb902ca25fc6928cc48563370c6df84290e0e1e6c5a4839b1631084e29c904500ce370c6df870716d9019e02c8212808301e434786490c96099413080670082135c26984d50c8a1a3426f86150c3211bc1588a9901ae02f456f8b2524561512033c64b04c2099432486450d1a1a3c033807900820ac626f8619015e068c7ca84751b9506e656084ee80cf01e413082650c921914323868d0d1e157c30c92ef08de035c2af91b50c8a191c30c92ef0c2a137c2fc868f0d1a05643258261003a093c13286490c4e019c3e28acb0f8e13441dc83af07760ef42df82b10632253c1cf80630b12069c05c911718f206e218cc15902da0e8c1a6926322760c6438e84751f290c666e58d6b1b26077414e40678abe46d432286470c324bbc30a84df0bf2093c13082650c961a34915806711be151426884ab0f922c8c1d783bb19720ac42c18cd5129e282c18c8a108a8b1a3c346815904ca191431186270b7e15143c38399129e164c931815f0ac7282c50886a50fba2cf22b0c79b1421157e325826104ca19243478041808211122aecd6f1b7a52446d640e793c6039c4d945578f9a185c5d2455383de2d322a6c4652025151e23a84651bdd150e23a8d9c8a7f1f9c977453788ea36ca18cc7dd063114be77c84751b35086e2c1821a8a573f9410c8de48a3b2c743d391fa8a23144410b86831bdd14466fc8219200913b670284751ff113865498a910d522a02266c4cd1bde11946f144cd88ea08647f144c588ca3fb21c5cfef08ea37ea150c62b0c460e2c23f4295852a297c35482a082bf057c0c1816f1b39057e0af8e88891f05b41b144839dee05e47dd447b88ea3772237cf9d08ea374a235ce4f08ea359a21ac219086911166e384751f210fb610c84651b890dbe247846708f50dae1d79230838f071c4a042a5882609dc8ea427184e2399c2338e7284e3119410b8e68843f00dc26f915c84070cbc4e241ffa1020f841dc90c9068a047426641b7828638f42328e368287085c2338e3480df01bc50340b18162085c2328fee816340242338fe880eb17f420e914509c6135c152869280e3))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc211871d0f7226e200ec04d0d1a01b40fa807909be1a3c325801f003a08d45b384b1053a211482888f30412135c14a825112f638941588e4c852b1a3c036801f0d1a191c32286490c9601040fa807909be013400e823516ce12c414e884520a2082414a8289043a0cbc18b42959c4211d414a429d8d0a11d47288e21052b25ec6db42358d1e01b400f864b00f2137c026801d0df608d442990c10d0a50bc728401d8c96192400e8e5f08de25ec66d846b1c5908d6026806d03ea01e426f868f0c96007c37d820909ae0a747a7897b19b611ac726420980da192c3478e5108ea1a146bc884504a2445472b80590cd2019c73f404d8d1a01b40fa80790d1e191c32286490c96010400f863120023e747a0832f0512082419988450df641447ff804d09ae39c2026cf9d20024bbc26f871d0f7231e452c8a07047606f47b88251009904be00e93cb1f6d007e0fa806d0082192c32486470d1e098c125812f1bd640047b88f41003e4c9c4229051222a454c80180678c46189c907920500cd04be323864b0c9208d410e812f1b6e00b4993805905290a7623a8e0a852b211482891150cd2483c0338e1106a214e465c41f58d1e01b4020864b0c9219140fa8fc51fb20a547c7826308f50a5679b8685108a23cc14a825108f50a567b182b11fb6135c17a41f58d1e1a3403680410c961924322864700f24bbc26f80d7215207d47df8f350406098c1288f8b1ec204941418cdb12f6524473142039f7e11d46ed41f58d1a01b4322864700f24bbc26f8562827f360423a8ea680db01e430c813f00f21fbc323868f0c921a34101806c82b70a74505406d8d1e1a3432386450c92192c020813f00f201b414a825104c6056c00e8fa51f223d540169327108a414488a86230c4e016490780670cd20d4429c87871f4d056e347868d0c8e1914324864b008204fc03c806d052a094413187ef0c6207d47f38f391fc63d941978289084619ac1048487108a1bec82881bd02b507d634686470c8a192c020813f00f21fbc036868f0c920a5412882e1063240347ba8f45201e0afc0fa43198d1e1a3432386450c92192c020813f00f201b414a825104c61fbc170831906423d1c37d83328643016431186270d0a2114828911523ba483c334806706a2480c80943199ef23c6c7bb832f05121bec18bc423090d0b8637880e6852b094413182951f923ccc7dd8f891ebe1a1442288f305623f2c26b867d1cc10a563f782038406253c0318075054d080e2498479140e29644ff406d8d1e0104324806d0406375c2328dd4840708640cc409d9f923efc04e8dda80db1a3c3248645099a01e426f813f0fde191c322853f00821a341018a0b052a01b414e8075863e340c03a91b4853b2584352896b0aa6261a14ac94f070a107c18b91388407137c29f871c83730a540f6829c827f0d340dc85f90c8a04fc34780410c96192434686250c46186426f8203257241541f2803704a643948b983210872238c26d420389be18640dc8645027e1a3c020864b0c92191c10190c921ee40f405c826311ca38e471f809d1ac1080e26f81b9027e010432586450c8e0b84217831904050b8630c81b9027e010432486450d1e0b8421c832184c61332170c1b9027e0f8c32386450c96010426f82038172239470f8e49040638ca0dcc13f0082192c32486450c8e1a343ff87fb0f322fe4190861909be02e44728e391c3e38fc724861f1c6504fe32286470d1a1a3c0dc813e84a70c2499d41b98c3206e209fc3330c8a191c09f834d089e12d45fc8b5906421fd426f825315861aa458942538d1a094c1ba831084a71a34323864b09be17e4324868f04a60b840928375a1560a9a170c01d065e3e946e7809d1f31094e34686470c9601041bd83af07621a3c1288b5d06ea43bc66b82e1024a094c38a84e085c30ecc1d782e086f70ecc1d7817304c60944242812505c30dec17044859d420082238c4df06b1113e34687fb069a137c020864b0c8a0d6438c81a286b30c240d1434d8c8a191c346868f037104fe32286470d1a1a3c09f81b98ff21ffc1f381b8827f0ccc020864b0c8a1a3409f87fb06b2137c34681a2827f137c020864b0c921914323868d0d1e2fe45ac850d064202e409f834d089e11ac718809d1abd11ae258828d15ad113e799809d1b510d3605c88e51c5d04fe1d983af09be098c128813f15ae0d347c386fb024a3f041bdc4d706d50d36258834d1c4e0b7c092435986121c621a6c97b08ca38c2199c68d14150c661d7933885eb3d8c79b867d1cc907d60fa8be4809f36bc23a8f3c809b110417a846f1f8a3d046f5818f009a013a17ac7070d1649247cc42d58c8a191c5f184751c010b3e4a7823f89b207cc2498aa2825f11d47e28f41003e04ba10ec21d1c1d08d623a8dc2843b11d480041f5805a12120e6c19f165e4c220d3c02d08a106666eb84751f7505ee10c84651bd5013e00f884705a901060d386270d1e1a3432386450c92192c020804f03ea099431881cd1b56379c6f1828900f218646ef82cf0332087442990c1046a082c1048d8300320c948bc8d9702f6253a10ec66b00b247740de8de509ae35b20ccc1a700f2186402086450c92099402781cd1bc6192c6d582890c8e379c313868f0d1a07d402c83990332459c11f41999bbe37a4398853b140e15540cc821d1b05) (ReplayFast.packedGroup 6 0x1440e783010d9606fc055807902ca281c1d18a2d0c32184402a882518a23bd493183c709a2229a055c07900e6073c18083a3145a0fbc2ed81d7015640b430c80510af61d7c09680e3056a31e41e38fdc80ab1d7c0b28c790eaa3bc200dc07902c2073c180807307de09dc365876b05fe01542c08587093628b41d18a0702ca09a400d82ad05bf01e4039894e855b01ec09681c308360ab202ac07905fe1dac0b0807307de09dc2ed9149010a0b8c16f805520590c86516832e80ab01e40098051039e0c040398055145a0e8c190432f81ae08d2190c0790836139c377904b01ae0bd411a416180f2073c1808073145a01e4039876b02c20174271808482c301e40b0876b00e6324417b807a82c301e40e7807306020e8c0b0431980f2138c23c84670c01058603c876b00e6073c17f816109c645220b0c079140e1b2c03981650a1e17e42ed81bf06ae0b8c2b786e90dde134488f4137945a143a03dc07907de4de2028c079039e01cc3658051063204dc03d816101c24f9209bc07918c201cc2bd85810642021203dc07907de0be418c82ff0bee3184039807b22921d2c2828bca80f701e4630807b268601e4039813718b10c6603c807306020e8c516894f07de0be43658a0702ca0ab63c2832880a3014415680df00f201cc2c9861912050ab603c805100e60fbc2fb857b146a186418c8c43131a18d42ac405180f201cc0e78301074628b4372894f07de0be436585db06620cbc1cb876b05fe099c19982ad018619bc3c1933d00a2149c5ac42ad80f217dc03983ef22f24a941568ab3263e129a199c0790bee04dc0b8936d02590cc650381650f0a143a197c079029a138c18a432986762094779432180264fba137c2ff04dd0c5603c83ef08c62be418a431980f2186403c93851206506a0a6c49d02990c5e81a807885970b2c9c5430198160c02182cc7926a90c0603c840d06021b0450889c500f240dc4fb85cf0d964ae4077840d06021b0496a87cd210a0dfc4c28369141601cc4a782fd26a6245c43a89d300f20d6c9be87670792030c63c42f5803a1a4a170c41b08a50b561f6844485a30034005802f17a107ae0f58aa885970644396421b886201e20a8c151236906c617f927882ab43942a4413789fa1d2a00fc0790b0605549a18155073201e410d801f05a2160c27384df27ba334416581b1026d0b46810844104920c7200fc01f00f10b2e1cc801d03a10ac680b84652001074614e81d10d250a7600e86c4817f02fc0f6c119141502fe1ef89f70ba21a943e78c53122e410405f894b03da27dc2e883df0f9e1a944a58079130a0a545e741ed8f9e281c46d81ec817f02fc36b81ed8892261205fc6d70daa27dc1ef87cf18a6245c820883d0f6e1ef43b380bf07922c6c4d940bf83da253c3de876700f2160c14e8133146602fc31b429d80f207b44a785830aa90a5626b803284eb3eec0c78dde8197032c5e8406780ba019a129cdd9048f119c04e42359faa119c7e2421d88ce3e7210ac47b1f8908263fa806280e74f9c03942039f123e7c1328dc683b344f40ec41fd88ce120a0f3c01d03cd07d63f791068347068c3678000826f01e4367871d02471864026411b87c20e6c87b820f21922074129407f80f24ae409189ff13ee037c03c93e7129e415404b92b901de0a3c249836d023624a441f898500f2139c505807f03ea4f9c4a781bf03fa04cc09b8a1113a61f3c1ae903b004e0b2c4d941fd80f201fc0fa84e71416415404b8a33017e28443e7835d0f7e2ae44d986d50972267203fc4e7048e1fd48f5807e83eb01e417e8a12825f07cc4f140b78bb617f40fe409d9baa1a0c7de4091897600fc28d948680db01f404840678baa0214534857b195101360268217098901367f18467200901061a5833917e50076322864b008201b400e8c030c8a019c011812f009a1a3403686470c96010400e807909be4c2c324868f0c4a188c220890504c6065418286f30072253c14280b7013a080a05bc5f920aa1ab49da83bf016d027605c81f5167e063c6b0403980f200e405c809d03ea2cfc70f832f163d07d605c81f5163231dc36b8e4683eb101c3c781f505a209d41eb832f0652239464383ac813b02742c48c7883eb3f641978f4c825f01b4020801d088204bc346801d08e201e2097c06d00820074347812e809b01b4020801d0d1e0134033812f842a0b52033c01d00da1a340208066809b01b400e868d00821924322868f009a019c10a84ec80cf01e426f812e809b01b400e93b709a2181432386450082192c324868d0d1e01e426f804d00ce04be1ac844080cf01b400e80410c9219143478215040501363c9930b120a15840118c79138a0cbc1988f3d1d2611949318f44803f018c18f82a6803b07d400e842713c500760fa868f00da192c32486450c8e00747fc90231e9a00b4993884520a2007c73e84d709da407c13182511f624b6c7c0401f803e3ec427682511f0219ac0de401f84c613b200ec1f500da192c32486470d1e007c026801d041204bc237884500a6094482891151eba19a40338fb884130134346806d03ea01e426f86450c8e4bbc34786490c96010400f8209043a11d46db832f084626e4484871c84130074346806d03ea01e426f86450c8e4bbc3258041003e094410482bd17ca108c42a947922e908269778f1d1f06)) (q (ReplayFast.packedGroup 6 0x4241a8811f075e104c08b902c823f042495a835106ee0ec417c902d04860ba408bc3110506253c81b847912ea111c0cc8275241e063c42986951b59043e023941d140e253c3b884790eca00fc20f819880930984338866f0092434c20a80478592011a024c3250e52056412b826304c219c43378659037e042408b8c5b023e043c1f5948720ba01241a8835b256a1ce418894110506253c39284cd047e01140cc844704ea089c0c7863b10a6328c6d640498562045c084810f18b6047c82e8243290e098c13080490cda19bc1c28199059e46d431b83c885630984338866f0aaa0de450383850a1d090623a8df082b7521c120803f036901062248049042a01040ad81d704120a9c18f90570791056e131866d09661ca46658041087e112433784cd0ff6018c646815a808312cc10a84490e52188c1c4816107fe07dc665845b00820c4413190ab02b61332020c2610c461ca4224866d0966085416684db02c20ffc0fb8ccb04c6116c3378c9907ea0f1c22782b104ae010463c44498612098c2248729042a12cc19d8ccb0e3a1332227d08b20b2419a224c62304c2098c22f81b488874f1c205903e80931124221866f089e098c02444538a9a3ff2227c4b3087f2eec21f44498432110a222c21503ee0582221c66f04c637d423a8fe9096610fe256843984c205ca218c2f112e110be1f68ebc87bb0f747e384651f790f7623383dc8573330c64841c5838a0ae21bdcf73200e0b1c739404d81060e4c13b833b06f60c24367871d0099041e4ff89f71416284c508836d017e1a944b48443020e31e220dc063054d010ea478042882f046417a44079d62119c75e43ed88ca085c75943df8cfe3aca1eec2171f750f5e233846520150f2e10b8ff0867f09dc19f43c584ee0a742a743bf853a155219fc1f7067d0ece23e836d12c105464d1816b08ba06b4185407982a201e2104c20900f107d60fa8078875b155c03c40b7816e01e203ac07500f101b60368078872f4bbc03c4123824601e2033c06700f10e26284807886f71cec03c421f843e01e2185c30b00f10dd6973807886070c0c03c417d82fa01e21b8c45700f10b36166807886d3105c03c40f181e201e207bc0f700f107a60f4807883c7078c03c42ef85de01e21b2d36b00f10bb61768078822f045c03c406380c601e217ec2fd00f10d76356807886b72bec03c435996a201e21a6c38900f10d2e4bd807886772ecc03c4339972a01e2199c36500f10cc61b880788187030c03c432f94b201e2194c46900f10c1e95c807885870b0c03c4305a7c201e2180cbc100f10be6824807885ef415403c42e1a6be01e216fcbd500f10b664cc807885974c9403c42b5a37a01e2156d1e900f10a2e2cc807884ef17dc03c426f8c2201e2134c57b00f1099e2c48078845f161c03c422d8b0201e210ac5f900f107de2ea807883e3163403c41eb8bf601e20ebc7e700f107562fe807883871fdc03c41ab8fea01e20c3c7ef00f105c6275807882c3186c03c412d8c2e01e2095c61500f1048630980788213176c03c40e38bae01e2054c187030637ba028c0790b6e16a42d883cb0b76014403dc07900f602a40848619077e038c08c943102b1038e03c807b0152042430c81210af6038c26f8079077e10fc14587950f221e4c9e3830923d20f240d1412180f602a409583630f221d7c090410980f21e442c684970b0e1d7c4a7812b0212060c090cc79187d04263c8875f18f22ed2054c0790c320efc05484e5092a12249dc83250f221e4c06b8109144d02a608c80790c320efc9dc815880f701ec19280a900f218645138027092a1224084cd37261a3432054c0790f221e4c084807900f618641df93b880f701e42d4902d0c320efc2db850900f604842bd8587129e02a40b293c701c701e42738158815301e403d8587004e15ec50385a9205a148c1df85b7024218643c88793078e10f421f825f061e09840f58139171a31545cd8c5c80f701e42d481d7205a00dc30c850922f230cc9ff894f0f221d7c18240738b7e498c0fb40559d3a14ec75140518c36138c2ab401b80f2139c03c801b045e08b4115876b060201cc1f782770d9606fc51683a300a201ec16f80a90b6a16dc1e682d9182a13f407484ff0f160152054c0790d960c0402882df00e6006c11583a3045e08b43b583ef0bb602a43c28cd7267a038c2bd858108c20bd430c87b10641038e03c801b07de014411586cb060208b416f80a90f0a17dc03985db258a1542054c07900e60e8c51683ef0bb64b1403c80550bee156203dc07900e6006c116876b07de09dc1dc83c50e3601ea02ac329140d014603c83ef0bb640b403c8051037e0fbc474841b0bf60be43c9801b045a0bfc115827703864eec39281ab21c1014603c81bf07de23a42fd801b045602a464193bb21c1006e03c8073129e01e403981cf06020e8c02a801b00a209dc36582ff04de00740718691025a05c40b28161199222a40ea41618f9a0b8406b412d80f2038c03981cf06020e8c00d826f003a1dac516805500a21b2c165848b02ca45e42fb82f70a9e466452c40e380f20c04028801b00aa073c0398a2d074601ec071826f003a0bfc133876b0d9606fc1658165192617dc1ee82f7060e0b8c389821481c701e413782ff03e2139c29840aba6f201e202ac07907de176c039894f205a) (q (ReplayFast.packedGroup 6 0x3fc2024c17b1fd611d46fb401b80de0f2490482a680330ad40498bd0801b08c400d81c30356332c0c3912f0d9e003417a8cd10f0600642aa81e1140d006600d81c3001a06ac66582f5030e44bc3678cd10f060c24090814d00ba006458792f30e1e1b248ce890d0c6e06740b2401b801a1c840048721001a01240a6801b0d9e1fec18b834b05560dbc1ab80e680371c84006804900c60534849940105560dbc0258c5b0036039a025c049021200340a6872100c61eac0ec801127ca2d74849940105560d2c09081bf019e0eb464884d105990126024894f0e4200340a6804706be0154076804b01a649ac2d640558e4200348558107025a04844a7835f029a1f3401380cf0b7e13442698033257a03ac95d404b8e4204b4006852d0a66034c5ae92bc80931c8400686a30f9a012c3d38055065e0124503405580961c84006814d00ee01f409681210f9a009c06782a70236070400c85bf09560ba2025c721001a053403b86cf0ff600648da82a6803304b409086a30f9a009c08f84d301a616fa006d0c50c9e132c0358721001a06ac21b843304f61b3a006cc9d0e4247d40c4864f247a51d409080190d9e332c89787fb0d922224066923d0016003464e91f5031201ac587804b00aa0362025c1892156073c0a84019993a48f400591f5031201ac32794750f4e03dc00c90ab165e0e640a84019a18a47d491e84cb193a51d40fb92350e42012c16f87a70f56193c07b851d140e043c27b801917b204941888f9f0d06371a00cd0c523ea48f42658c9d28ea48d4390804b05be1e9c3d5864f01ee281c08780190cee08cc1e481379bea1a0c804410f82d20bd43388c6f0031012ea3a84cb23ea48d4327810f0f4e03dc025410fa8ea132c8fa9235193a0624327923d0ff6222402580cd867e03dc66c81c107860ed48a788ff237101ae8fa8c9d02e5015686b8c8c80971a8c3e68a0708f2253c15392090092332c89787fb236a1e1c9cb4049854e0b7c85580e71416284c13e89b28033196400c800b001e06240b9804b02da29a48d7836709ae19e4024867b00a9012e0c4813302e60dfc4a783990f0a0f247628df51e92405468f8d1d1ef6012c320887700d501560b9837f129e11e42d9815700aa05fc0c182bf0405015676082bf00a9002609b810f09a60bd466587a702d204b411881210d46033429683ad0012047c02092e9035904de08784d305ea332c0b48121037e0c5406683ac821f0bd466587ab0f4e06ac118867102d2079c32286c5025a048426d81b10b5a16f491982cf0a5a05d44a78211021e40b48c482c1026e07944b881f3134d04de5ae81368423136c91982a7129e043c95e91a5082a29a487a81ad0582055a0d6c263087105d60f3816905ea06c4118804102ea099409b417584620bd40208169014a04840f384db095619c439182e281a7033c11880cd09f205d43678b1105be06ac0694175846203340a6834b09ae033c27a8a0709ee05d40d5830907c6334415681ad0a662d740f0c32b08ce08e20d6c64d229e083c13d4175819e13e40968231019a05342d6805b14c60d2c27a84f70242034c0eb8ccb02ea14cc326914f0c5e083c1f48383255a08dc3e5825f1a5905d60a68b5d01ab47dc15340d3829a1fec3d385330062349415340cd819e13e427a82310242191436281e702d20bd45038ccb0b5a06ac3d387ab0a66033402d81750062455a066c2f5035a033406980410561034e21280d301aa039a069cb7f21f2087c02382af04b606ca066c0cd01a6349487790b1042200dc1dd82b1055d06b617a833900c20a9c85580cd1a4a42c45348049026f039c16a40cf8462033c0f3816905ea18ac66585ad035604dc2808295077e0ce4153417584c609741a582ae826f003c07481ad01ca452413281ae819f08c406786cf0356046e0a6810721560a9c03194012125041e092831106dd033e118814d157a04b409080cf0c56332c16f81ab0f56041c26b834b062e0a9c01980cd0a02003c07480e5229221740d7878502e9041e315814d0b6a136c33980eb0a0215545ae805d205a0a9c8d2831f283a0ee41dd808519a61bfc12f8a2d07b903ae00a800f00260ba2067c231029a16e43e68027019e061c0d58cd1225e046c075846d233a13c42d6834b05ee04dc2808295226a27144b489ff01fe041a09bc00f287a2f748a440cf8462053455e812d02421f3401382ff09ae0d2c18b82a7215600cc50380cf026e08fa067c5b5225e033c3fd413785520a6c12f85b90b6a1ad43618bd9223e1cf427f83cd17e6349420a81e100fa04da17fc5b50242136c17f8319215646d48ce43198462281c0a6812d054e018c1f7894f03b2004c02e93c106320caa17fc5b50242136c118814d025a13ec27e8bd90ff646d43e182a70aaa017453142cd829a0b3402f82ff05d21fec018807d074a46d402342cd859a0dba17fc05f049a0ba4007807d068e4aec0f2804685d3021405282e389460a9a076c12d046204840769274859f04b41188121163a147493a42cd85c6039a164d42d129d09d677b84671e0108fe073836e8473180429d853d1df906664b8895903de269a08fc00905fe510208bc27703ee32a2087c49308f22da2024c2b10e52095c13182610ce219b433786290c460124087811703d60cd208bc109022e281c13b80c324660da411c87fa822f) (ReplayFast.packedGroup 6 0x1ae220824900d501c6207816480d70c749e34059827e063c6c384671b05014e509804f92d202fc508404183ee06fc91a8c8f0b7e00ec911403983824bcc269806a804709bc2898521045e07dc43583970f62193c1da83f100d61a6c08c86cc801f008c027800f0a22034c1188041008600e44a7826701761a0c1c492b31c85010e02a812b04de4cdc01f8523098e12ec148806b0c4e04a407283930a010106095826f004605b40c18039266e148c26384bb025201aa01cc6831d91003e08c800f099a04ac02083930462099c02780ed05ea0a7464c862b0c46000400d847f074243ac220819520ce095c0218905096600e2020c00f099a08c4276812b0232010450580ed0b260bd407582e5060228443e78a12808711d47fa404184d203b417a829d0ce2000464c83c901420e54221400f8c92003c020804f08be253c05481911d7d010610a800f009e27b402090c5095a10e40294041801e013c4f6802301c605c425d82f500d601042db8043036a096c029c43505662672007c649004609bc095800f02da0e4c133817d02e212ec17a831300d5003e02a920b04de19240118291001e002c259817d21be057c14280f704d2059c597836109a64692027c037099a01640b8804f0a2227b46b08def053a098412d80531b960dc496e8dae80b300dc28884cd1bde437c029866f082d014e00080c30425013e01b8511099a12cc2568172808702442564037823203446fc80ed1bfe00dc2598169129e03446fc81571bc604641188e05025609bc5d68023141627dc380836d1b9609846ed8285084e498c1a089dd14020a2c038403782d2253c0688df902ae378c1188e05006e150c0bc8ddb04c2372c12784290e02016201bc0d11bf2134c6b882311c0a07b43808dcb006e35840448043049636fa021c053058e031c416885917c900de0688df90462381425584d302d2253c6b88053028a07b43808dcb01c2055c6f18257006e43940278017050601940218dbe828b08c47028285049e09846df81451b9503462598169129e04641188bad004619ec069933702be05d426880d082eb04ac13785bf01ee228c313845a82d312cc095823104de2eb4011836504ce05a40698df908ba116c0bd800f0c4e1344898416982da04642598231025605f40ba82f5053a378c130867104ae00040b48ddb1b7e013c1aa86af1b1105ee118811901a3034450541759c0a372c505870101da37fa0b4c36503360a7450385430a82000202ccdbf00b20bea0abc2311c0a482c142824f04c236fc56c8dcb00b237fc0a2c429048904a601f80e520ba04a2069c0d31fda1a0c6f140d388ce034a05acfd108ce3efa04dc94f02f2064c0c78e851af6125c4a7818f02f235ec0c98e850256026c05a8c8f2801026e4a7817903263a140c78d7b04623a34213826f06fe0ad404d82630316119c741803522924af4a16409b9c260ad4220804713ee257495e90ef013645241d783bb19a6264209bc4b3280104b62338e9081b705e4388922e80f7119c1f68eb104623aec12f8ea704923a540bc8e8300f6152ca168067283a0d544e9407b801e443c95d835109ae483c75b90510dfa23841ef4067826e02c403d80670462119c0b6900301b63f0c0bc81850259036e12f824d04b23e6c7b78f3f0e1210a431c80db1cde45240178e3b050e4c5a09bc07b00ce01a40b68035026e02148a4805d00be39dc7818f7b144a00040a2825f04b213047a48705051249f415e9254828b01a40bc8fcc826f01ec8e8803500ce04ac1188a25261204dc0b6803522924af40428013144a000405d805720ba05c490a81450e06088a0a2ced502de3c5209bc23104de140c2918137028a009c6ab84e90cae0a4209bced302de3c4a03dc06700d204dc03d815188ce1a0c6f4407b82da08c403d82690a42148c3418bb71c2238346c680f702de36840a28ab5001e002c26991ae828b00041cb8119054501ee58e8001203a02ec118868317722edc7088d631b6a1c0c1468133007e363415a816f0392368452f807b124a123a03dc03f04de04ac25d81710b7e15240a2807b280632b2099c4b308b9019e034816d2012019c6fd84751fde04ac0bb81831e0e3b3419b8523007e038405d905c80cf01a4804816d04de08c480d81331e0e01745ae913d1d9a0ad4722818503923f4c12f8fab085225741cd839500ce0d8a099c069201208c480d813302de05e47668fd327fe097c126805b1f563df473c92bd057a10a40ee897112ee0dac995406982da156c23c806902a202c401a808500ba155450341518432085c6fd40698ab612cc03440718f9e280a034c07108f2054410c806921be030c5034151977609942328fc303020634096cefd16ba3ae2038c16d025a37d41318bbb04a209747d38fe91ef63d2402c866b00e2211482881bd23ba39dc26b845280e33fdc386807105065002096c4751fd212b40c18ec4823f0ef41da843d06bd046e80184751c21043e33882f4819f119c38486fd1f2d012616a8049001a033a07bc1f704de144c03540d388ea37e2024c0d30091033e26686fb019d03b633682f481d7188c31582e508fe035a06cc27703ee13d403540d38e02033e2958465048101ee2dc85b700f503361868a968097012c23386831bd5024e1d1832080f7145494b406b875a16fc0b08055876e01ea025cdfd08ea)))) (q (q (ReplayFast.packedGroup 6 0x1de118804b003a057c03b408385f202ac25f926280ef0734054406b803a164c010811900ca01ac03b80cd025e253a03bc231287501ae118812b003a04644818047017a46d448082d280cb0464050402182320dbc1a4801d0b2608c40108441028a019489e91fd19ce48d402380a123ee25fc1b9863280cb0dbc118814500421104503801d0b260d2408c800b00ba004c03580471206253c09c80cc80430dbc00e894f06920084032805d00d73b842338ee480cb00841b78231069201ac7d680651dc901ae010836f04620d2410e83db00cb00740428231023218cc597839506ce25fc050402186de00741a4816f004247f474f84671d3500861b7816f046200741a4800b00b6004c010821d00aa09bc00e85930232119c65e8e9b1cb2498c0ee8aa909a2033a010c34900b601141b782590042093400e85930a0639747ab8f930c8600b4503813b026a483c42988c12182201c0d3870d011212bc14194011c5501861e4812901ed01360ce8008803f065c004401d846212cc137801d00ca0ffc0f8811900020564030826707260df4026920901c20f243c280d2803b0e4c035819b00ca4f941ff81a100c207c4133811905ea00743158671046211fc1378b1d09660a841f887b12836083c44a888708aa245454d84ab1a52007a032c23103e20464000815904ce04ac137806501ae0384026406580ca4824026406583e212cc03581a100c2099c0b6806500ee05f480e826c80ef01840f883930232012c14e80490792046a032c06b00c207c4133839302320194087804a80cb019422e845b1346188c11e406b83e201ac08c80770462012203bc00103e2099c03581190966437c14e806100ee08c4050811a80ef00041c9801a80d700041c9826f00c207c4026920923ee2ac4877801b0f0a0ebc1dd80d3046204ac0f882670002046480e8b1d01760adc8508311024a035c7dc4061833e0022026c001083500260008063054e12cc95e81d521de0ebc0048109014a3332004c1d515624af487791f72412002406f8221023200340dd80010a721e140268115024a08c4212404d8002046418882550645002600487370099007e00082a68013007c0d481a504ce002403b80830002281c08c804d03b6075490491f721de1e1400d83b9075e028476a8fdf1e2a0374030872b08ce050480182c504f2448a030cfdf1daa098c12e82511f720d147a88f8508460cb41a98b04809b00041c482a680930a740768c98803f0b84071808303ee015c1ff85a30012000450383890232007c11c846707660cac87792bd003a098c12e83af0376109413d8124803f00241c480490732007a024c0010012281c041823b01c607dc02b83ff07120464026920908fa044c1d984771f763fac0a484271f220924024404d80120e2400f404988fa0ecc23b8ef701b63d9200fc00101aa1e12004c39317220d92000c04d0742018402482670232000418281f50ebe31e41f184b30d9e1c7405c88e51c9100060248001015a0024000804d074201240f881190462110400f824909661b3c38e800e801312cc07a8049001205740f88119053a000402683a104ce027c38e845b001e067c091806a81eb012400080ad8462133a000c04d001204641e48785015a12cc00040ad815a0122000c6cf0e3a0002056c23121d501361d0804d0092099c0048119058602b43a8879107fe06ac0f183e7087a0ef408e82c306021934220830901e90476a1e821508e503d610a84b3161e1b32056c1ab07420b0c180864d009211041338119268e0c2425986cc80c30024037404d801201bc206804904ce046402681ab25aa4f5c25982d8809b12cc1a680528093002403783a1042a12cc19d804906060c140fa81f707c613ca024c215067612cc004806f00a5007e205837707624082004c1190726007c06f804d05de03b417a84490742056c00481ff04ba12cc0248a0a8013007c08c80df07420e4c14e80ed096618dc004834b07e900261c9801f0232037c1e2804d0742056c2d283650966002417a844905de2874056404d89ea0f1200fc06109660e4c0268109060e0f941c480a5199a065c06f801f0572315a026c06107420bbc07a804d0882061c259805281eb0e4c13b81f7004e13d43cf8c71032e03d2026c06109660134259848d00ad01861d08393036a12cc03080df10120532030c3930366054c028827703ee13d40e28326804f037c259839f04ce416403e826720b204740d7805d023207dc170800d25ae01843fd81210f9a009c18584f509ee13e400b81690a661d6416d827f12262a9c61341698b7216d428c839080c3099c08e83e1073a41640d7805d00fa0c2c5ee84f509f205ac202903a807704240df8043007602ac64781d3040a4c8200cc10900c2090c00c907c82ab014408481c118ca05520afc1e900622d748a492bc802707548a4808503ca004c95d4051876e01420abc4fb09ee164a0a8c78503c1051610e8fac827f015c08bc269022d04a60bb816f1b1903de6d081831d15027e04f8c290f0103ae4128b2d154903961eb83cb1fd503860e084b681a705441c540d18a8214bc34180d08137253c0c2809a818f14bc063818f01a3119c6cb40c78d063652061ceeb08ce3bba05fceab08ce3a9a054c94f046a05e477f84671e11016602c8183030a094a048c035182500ee01d803f0569) (ReplayFast.packedGroup 6 0x1c7868ef50372097c0574017802a085c7844015802a126408c826505ea03b4024829d04c63bd422086230ce23c4478a8ee90846074476e82bf07560d5411440159b46037c00a801d129e03e423a84ad1dfd005606f8da304323c12008c01d02be0a3c1188011194a035c01d803301da012a008c269284a424c9f1815501e202da005c01d05bd001e00380030016253c0998035007e2cbc3a2400b888a001e00e859302b2000c023800584de148c28981bf09860102001c11900060bac002801d0b2604ac137823100aa002c0038015002e08ac02381bf1206073c0e3801900960b44042914900220dac0418cd48033046409780cc802f002c001811901cd005600580030232004e85580e6800f001400e894f0016001400e8013008e00548fb8006802b002c0028231025600742c9863300960194135897f017a08040b392ad1972137420040138016001402a823104de00742c98119037e316c48183a30126004c0af91f7236a016453480188027002c002801d145a0e8c0018231046a10a4503829902ca030a003c785000d002e002823100060bac2208395003a0154137812b0b26002c156803d0f0a055c14582cb0a6a0ed4457400b800a08c400182eb08820e5400e894f00ce0cc41e440078792019a002ca07000a001c009800b07d9004e0038005080e002e005894f0006053402683dd08460464000806f241200240a3805d06a20014175897712ba07240db802f002e021c045808d04e226a40928199070603044dc80f301fa202c440838c8017001c002814d0006253c000806f009a00241ee84230016309c4d1801501d20dd423e895d0026072422580b3036d004e4ae80ff1371002e001814d0232001c4a7804d07ba108c004806f000207544e5895d039206dc017806d1a52022c04791b509b6279c7bf876d0161001e0028479080e05340b6816f04ea017489e81b703920ad44b44005829a000c1758119003e47f45ae8005140e11e4003815f04ea04e450588250dea25dc21882f3054a25ba003c14d003e47f402f8a0700622d7409380070026011c3b1818702a1001e0a6801f23fa4ba40fb812702320394466800701ae07ac0b040078006053400f91fd00be281c5ae82eb0ec60e6c1f0843b08220542002c01f129d000e010800b029a00dc503825f07ba001400f8255000611e44a74003829a007c8fe805f16ba097c1ee8007004a000c2338402804b119c77b400390a643040a6825f07ba2d74003801f23fa016c138805f023200940a184671eca3ce4014800303ba0502014c14d003e436c1418136804b053400f91fd00b609c4022808910aa20ac42990c108ce3ce431c8025100e082c09e828301920aec0834007829a007c8fe805b04e2017c02284c91fc23c047b98643005a235c429885911824304386820d05060c94619850308a212bc4a79401026a06dc044880a800b00e401b8a0700160534010811900c210bc0038fe108b208ec03584c9065a206c422884910964144413883304923dcc014866911ae089c0588f0106a201741e0806f00fa001471e802b09664dc2015c2bb002e05ac04591b51efe0dea014cbe51ee5001e0058061029a008400382550991001e0058061085e00a41968021006e00e4503847708ca14f477c814d023209247b390fd06a20f040378007040e0a0c083806d184e11f427c8374800f002c0a68021007201842178a0708ee119429e8ef9065a09247b390fd06a20f0403e802908b221144259051105220cc43f8be5020604141c782bb000e07bc03b802a80d709540a64061842e0182015c0c504e10016015811903921134080836d000a001c11280a305764332030c467001601ac01c8a07029a008408c825504923ce40308f6522060d441aa8353108a02c477b905117ca0aec1e0807d00e2039403b82e70f863dfa03bc00b029a0f047a5808080e3109c43e403980160534010825f00720f72035c4671d610186233865f08b23ce47b28655044d00de005814d004200044a7825f07ba00dc01cc193030a101a01bc00b00420534000825f07ba253c5ae819302f207f4780400b804201ac00e830900aa09bc095800b04be10b41cd8395006e00e416e92f2807300744a782310256164c0b280390b6a14d401e940500c100f639982ac807300744a7803900aa09bc09585bf140e055c06882ad00cd00e60e08165182d00de00e894f00aa09bc0958593006e498c51081bf094203ac5c586830a5d00de00e85930a4a0b0c01e800f0232129438e400b803a253c03b830900aa08c4137812b0b26046408f800b00b2145c2929263058600e4123818f007a07ec01b403d823212f436740398072376423a809c8073253c0bc80c7007200f497b843d278e01c201cc26d00720d0a005c01d129e08c408f83090b26046412a809f001601ec0e681e309661c7436780b5030a3b2203dc18b067a02fa005c01d0b260c244a78231023e095404f830708ce002c04280a9030a01ec31c812c815300742c9894f0462047c04f8307069e046405f8e2f1e6205bc0e48eeb14be073414681e3016a12cc367400b929e002c009942c813f0154118826f003a4ffc018852524c6241487282f7024d01de118801d0096097c11a8185013e2d74054406b84620074010806b0096097c11a8077008e004c018894f030a027e75d84671d9d)) (q (ReplayFast.packedGroup 5 0x1f5c08c8003096627dc4ce8a0b03f225a41f9816d0d521084008909321560d644d98097070a0f4a004c7b7002600644a781df0032253c2818003002a0024503401380060fc43db8503084212cc4fb896903f2253c15380df003a0c7c904802306da281c00d878508ee3fa2008c003002e077c4a740098232000c21083f3142602841ac925b13a5000e5088011129e00bc00181f7063e27fc08c8a0b096627dc140891720821f74008894f005e482450390ab004a00244eb88db1349002608c8215096600444a7802f2156281c00185a7141627dc1408923102e248440a89172082173c3ee83d500622bac4b689b705e21dec88d802b13420dfc1f480090296083c00991a509020eec077810b265e0252009c009003a004c7a54025823212cc008894f005e42ac50589f70502248c40b87dd07aa482400e8421083a46d489689d31366039c832911b138a0dfc009d46700fa05ca001c215023200444a7802f003a10840b0801300661fec01384b31042009406f8925000500ce08c84b30022253c0178013004e007450589f70502248440a85cf0fba0f5435280310d9e02e44b4903313fe203c71f8507039500ae08c8a0b096627dc1408923102e245c82085cf0fba1a94008894f005e0fdc086827313920dfc575802b140d004e08c84b30022253c0178a0b13ee0a0449188170fba482421089d3138a004c086403182120294053402f8022253c00c802d92d207bc4c2401183be00444ff81f9005a316c4b4402d938a046450584b313ee284414087dd0d4a0e1c01781f9142625a408c8923102e282c03c802d236a09ac4ce83f905e60ea44d98097019500be08c8387141612cc4fb82811246205c3ee83d508420ff4009842a802307e44b4802f03be140c08c8215021210843fd81610022037c003402f8232282c50887dd005e0e9c1fd898505da2714204908e805f046425989f714161f741408923102e077c016c119141601e4176899d08121aca015c14f0011004608c80108053046450587cf142100161e48004804b046403a402387fe0262010c0a51885007e00e83328013007400440198002018a00bc2090711005648380f0801300240d94007803a164a002c00501d6001a002c215000a0c3c3c2800102ca31a4633800701be12cc0348f030b260c240d1830109520b0a002c00102ca1e1406f81191dce001c21080691e0608c40028441002a0994076824f20323c3c1228eda802b01a47818231000a04647838709141500461168010800f00044a740058966037c00a8f09023231ac6368215002e3c1400e894f08ce1a0c77f8da30086431402b8091193a04fc04d8023000a) (q (ReplayFast.packedGroup 4 0x14c508828f060e0f9408886a5130a001414f800b26a60f6400689170636003c82089b302c61eea009c011140e046425980030002253c00487b71416014c50889ff00fe0b5c4e240118012000c01484b30f6e27dc008826900a627fc1f2807f16120db43af8c790651004610a8009000612cc008835d009d004600184b3000200340088013001e045c4ff4013823212cc4fb80131415004608c84b3001a27dc505801100271a945084011896627dc1b680030002253c249800f027e3f8a004c0091425002e1f293c680130854001818721ce0bf4000894f273650b2001c9e3001227fc00189c50016009c4a7400b801227fc00189c518b60f3a001c119002207040058a130842028400489ff00060c9400989d3002a253c0fc8a6512d2281c5c080d909a603ea00ac1190026274c1c083d10022108400580a11426005420c80e71122088200ac119042a004400989d30842002c0508a13282a0a4c87740138022000c9048415129e0a5c1e740118842261415380130005002e001800b130a0044009c017093d0046016800b8006075c1ff801f17920f3c4a7400980060024509800b00060024509894f03f225a45e481de801304640048a0b0fae000c21084b313ee267417986a90022253c00b82a7063e42ac4d9827d140d004608c8a0b0012) (ReplayFast.packedGroup 2 0x1be001c001800503c600041644007823208542598003000a0cec1f382c303560ffc0288001037e0c1c17b807f284a240c10d8ed1283601cc003802102621562002c1190006000400487b7096627dc50580290022281c2f880130a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35802 : (runProg 6 (evenMask 217) (s35802,get4 s35802 0) p35802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h35 h60 h72 h80 h84 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s35802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3316 u124 124),Z7767,(R u1 Z3 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4887 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1565 29),Z6130,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6875,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3586,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1091 u81 81),Z5210,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1832,Z6376,Z1832,Z1832⟩,⟨(R Z2651 u20 20),Z7177,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨Z1229,(R (R Z5584 u60 60) u124 124),Z1229,Z1229⟩,⟨(R Z2133 u97 97),Z6556,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2849,Z7377,Z2849,Z2849⟩⟩,⟨⟨Z575,(R (R Z4779 u8 8) u72 72),Z575,Z575⟩,⟨Z1414,Z5956,Z1414,Z1414⟩,⟨Z2273,Z6753,Z2273,Z2273⟩,⟨(R Z3046 u124 124),Z7626,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z7846,(R u1 Z39 1)⟩,⟨Z936,Z4952,Z936,Z936⟩,⟨Z1606,Z6184,Z1606,Z1606⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6958,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3642,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1132,Z5283,Z1132,Z1132⟩,⟨(R u45 Z1879 45),Z6412,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,Z7235,Z2731,Z2731⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨(R u93 Z1299 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,Z6648,Z2176,Z2176⟩,⟨(R u104 Z2880 104),Z7502,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z601,(R (R Z4812 u8 8) u72 72),Z601,Z601⟩,⟨(R u84 Z1456 84),Z5992,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2312 45),Z6777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3181,Z7668,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z5017,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1657 u80 80),Z6228,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2531 49),Z7020,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z317,Z3722,Z317,Z317⟩,⟨Z1158,Z5439,Z1158,Z1158⟩,⟨Z1957,Z6466,Z1957,Z1957⟩,⟨Z2777,Z7274,Z2777,Z2777⟩⟩,⟨⟨Z533,(R (R Z4740 u8 8) u72 72),Z533,Z533⟩,⟨Z1349,(R (R Z5735 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u35 Z2209 35),Z6681,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2946,Z7530,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4833 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6034,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6815,Z2329,Z2329⟩,⟨Z3237,Z7693,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),Z5101,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1762 u97 97),Z6276,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2579 49),Z7121,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z5500 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6510,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2821 103),Z7333,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z559,(R (R Z4759 u8 8) u72 72),Z559,Z559⟩,⟨Z1392,Z5798,Z1392,Z1392⟩,⟨Z2246,Z6726,Z2246,Z2246⟩,⟨(R Z2996 u124 124),Z7583,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z767,(R (R Z4855 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1527 93),Z6084,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6842,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3284,Z7748,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3320,Z7821,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z6148,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z6879,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R Z5219 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u104 Z1855 104),Z6382,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u84 Z2661 84),Z7183,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z486,Z3849,Z486,Z486⟩,⟨(R u84 Z1238 84),(R (R Z5595 u60 60) u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2152,Z6564,Z2152,Z2152⟩,⟨Z2858,Z7387,Z2858,Z2858⟩⟩,⟨⟨Z579,(R (R Z4783 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1435 u20 20) u60 60),Z5964,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2281,Z6759,Z2281,Z2281⟩,⟨(R Z3050 u124 124),Z7636,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z962 u17 17),Z4979,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u16 Z1626 16),Z6194,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2511 113),Z6975,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3649,Z283,Z283⟩,⟨Z1136,(R (R Z5307 u60 60) u124 124),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6428,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z7241,Z2750,Z2750⟩⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,⟨Z1311,(R (R Z5669 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2180,Z6658,Z2180,Z2180⟩,⟨(R u104 Z2885 104),Z7508,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z611,(R (R Z4816 u8 8) u72 72),Z611,Z611⟩,⟨(R u29 Z1474 29),Z6008,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6795,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3197,Z7672,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1021 84),Z5040,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1729,Z6242,Z1729,Z1729⟩,⟨(R u113 Z2551 113),Z7028,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3733,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1172,(R (R Z5451 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u104 Z1966 104),Z6474,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2781,Z7278,Z2781,Z2781⟩⟩,⟨⟨Z542,(R (R Z4745 u8 8) u72 72),Z542,Z542⟩,⟨Z1356,Z5748,Z1356,Z1356⟩,⟨Z2222,Z6688,Z2222,Z2222⟩,⟨(R Z2969 u60 60),Z7550,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4837 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1497 93),Z6048,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6823,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z7713,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨(R u84 Z1037 84),Z5132,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z6288,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u49 Z2590 49),Z7131,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z5507 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u104 Z2067 104),Z6520,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u103 Z2829 103),Z7342,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z563,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z563,Z563⟩,⟨Z1400,(R (R Z5840 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2253,Z6734,Z2253,Z2253⟩,⟨Z3012,Z7592,Z3012,Z3012⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4859 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6094,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,Z6846,Z2381,Z2381⟩,⟨Z3294,Z7752,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7825,(R u65 Z24 65)⟩,⟨(R u84 Z921 84),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1583 93),Z6158,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2466 104),Z6883,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,Z5249,Z1117,Z1117⟩,⟨Z1859,Z6390,Z1859,Z1859⟩,⟨(R u84 Z2673 84),Z7205,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨(R Z1251 u72 72),Z5621,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2161,Z6632,Z2161,Z2161⟩,⟨(R u104 Z2869 104),Z7394,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4802 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,Z5976,Z1440,Z1440⟩,⟨(R Z2291 u124 124),Z6766,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7645,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4992,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1643,Z6210,Z1643,Z1643⟩,⟨Z2522,Z6985,Z2522,Z2522⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨Z1143,Z5418,Z1143,Z1143⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨Z2764,Z7250,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨Z1323,Z5697,Z1323,Z1323⟩,⟨Z2185,Z6666,Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z7512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z615,(R (R Z4822 u8 8) u72 72),Z615,Z615⟩,⟨(R u93 Z1485 93),Z6016,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6802,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z7681,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),(R (R Z5054 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1737 u33 33),Z6252,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2555 113),Z7094,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z1180,Z5467,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6482,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2785,Z7285,Z2785,Z2785⟩⟩,⟨⟨Z546,(R (R Z4749 u8 8) u72 72),Z546,Z546⟩,⟨Z1360,Z5755,Z1360,Z1360⟩,⟨(R Z2237 u99 99),Z6700,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2979,Z7566,Z2979,Z2979⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4845 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z6056,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6827,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3267,Z7718,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3566,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1041 84),Z5163,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z6352,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u113 Z2605 113),Z7136,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,⟨Z1210,Z5526,Z1210,Z1210⟩,⟨Z2083,Z6532,Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z7350,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z567,(R (R Z4770 u8 8) u72 72),Z567,Z567⟩,⟨Z1404,(R (R Z5851 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2264,Z6743,Z2264,Z2264⟩,⟨(R Z3023 u60 60),Z7596,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4869 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1535 93),Z6104,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6865,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3304,Z7758,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3351,Z7835,Z35⟩,⟨(R u84 Z925 84),Z4908,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),Z6172,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 Z2478 104),Z6912,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z256,Z3633,Z256,Z256⟩,⟨Z1124,Z5271,Z1124,Z1124⟩,⟨(R u104 Z1863 104),Z6402,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2708 113),Z7227,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,⟨(R u93 Z1286 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z6640,Z2170,Z2170⟩,⟨Z2875,Z7491,Z2875,Z2875⟩⟩,⟨⟨Z594,(R (R Z4808 u8 8) u72 72),Z594,Z594⟩,⟨(R u84 Z1447 84),Z5984,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),Z6772,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7649,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨(R Z1653 u80 80),Z6218,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),Z6996,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3710,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1147,Z5433,Z1147,Z1147⟩,⟨(R Z1950 u40 40),Z6450,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2773,Z7255,Z2773,Z2773⟩⟩,⟨⟨Z519,(R (R Z4736 u8 8) u72 72),Z519,Z519⟩,⟨Z1341,(R (R Z5714 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2189,Z6674,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z7524,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4827 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z6024,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6806,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3216,Z7687,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3505,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z1029 84),Z5089,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1756,Z6268,Z1756,Z1756⟩,⟨Z2575,Z7108,Z2575,Z2575⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1191,Z5479,Z1191,Z1191⟩,⟨(R u103 Z2019 103),Z6492,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),Z7320,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R (R Z4754 u8 8) u72 72),Z551,Z551⟩,⟨Z1380,(R (R Z5783 u60 60) u124 124),Z1380,Z1380⟩,⟨(R Z2241 u99 99),Z6712,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2992,Z7575,Z2992,Z2992⟩⟩,⟨⟨Z722,(R (R Z4849 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1507 29),Z6076,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6833,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3274,Z7726,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z176,Z176⟩,⟨(R u93 Z1076 93),Z5188,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 Z1822 35),Z6360,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2626 u99 99),Z7161,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,⟨(R (R Z1224 u8 8) u20 20),Z5538,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),Z6548,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2842,Z7356,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4774 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1410,(R (R Z5870 u60 60) u124 124),Z1410,Z1410⟩,⟨(R Z2268 u60 60),Z6747,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3042,Z7615,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4874 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1555 29),Z6120,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6869,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3311 u124 124),Z7762,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7768,(R u1 Z5 1)⟩,⟨Z883,(R (R Z4888 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1566 29),Z6132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6876,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3589,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨Z1833,Z6378,Z1833,Z1833⟩,⟨(R (R Z2652 u20 20) u60 60),Z7178,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z482,Z3843,Z482,Z482⟩,⟨Z1231,(R (R Z5585 u60 60) u124 124),Z1231,Z1231⟩,⟨Z2136,Z6558,Z2136,Z2136⟩,⟨Z2851,Z7381,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4780 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,Z5958,Z1416,Z1416⟩,⟨Z2275,Z6754,Z2275,Z2275⟩,⟨(R Z3047 u124 124),Z7631,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,Z7847,(R u1 Z40 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z4956,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u16 Z1623 16),Z6186,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2506 113),Z6964,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3644,Z272,Z272⟩,⟨Z1133,(R (R Z5295 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u45 Z1880 45),Z6422,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2734,Z7236,Z2734,Z2734⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨(R Z1304 u81 81),Z5661,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2177,Z6652,Z2177,Z2177⟩,⟨Z2881,Z7505,Z2881,Z2881⟩⟩,⟨⟨Z605,(R (R Z4813 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1462 u124 124),Z6002,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),Z6778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3182,Z7669,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z87,Z3471,Z87,Z87⟩,⟨(R u84 Z1018 84),(R (R Z5018 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1658 u80 80),Z6232,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3725,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1160,(R (R Z5440 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u104 Z1961 104),Z6468,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2778,Z7275,Z2778,Z2778⟩⟩,⟨⟨Z536,(R (R Z4741 u8 8) u72 72),Z536,Z536⟩,⟨Z1353,(R (R Z5740 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2212,Z6682,Z2212,Z2212⟩,⟨Z2952,Z7546,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4834 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z6036,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6817,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,Z7695,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),Z5117,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1763 u97 97),Z6280,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7123,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1197,(R (R Z5503 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6512,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2822,Z7336,Z2822,Z2822⟩⟩,⟨⟨Z560,(R (R Z4761 u8 8) u72 72),Z560,Z560⟩,⟨Z1394,(R (R Z5799 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2247,Z6729,Z2247,Z2247⟩,⟨Z2997,Z7587,Z2997,Z2997⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z6086,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6843,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3288,Z7749,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7822,(R u65 Z19 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6150,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6880,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z5220,Z1111,Z1111⟩,⟨(R u104 Z1856 104),Z6384,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2664 84),Z7186,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u84 Z1240 84),(R (R Z5605 u60 60) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2156,Z6566,Z2156,Z2156⟩,⟨(R Z2864 u40 40),Z7390,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z580,(R (R Z4799 u8 8) u72 72),Z580,Z580⟩,⟨(R (R Z1437 u20 20) u60 60),Z5966,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2283,Z6760,Z2283,Z2283⟩,⟨Z3051,Z7638,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z4981,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1628,Z6196,Z1628,Z1628⟩,⟨(R u113 Z2512 113),Z6976,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3651,Z290,Z290⟩,⟨Z1137,Z5308,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6430,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z7242,Z2754,Z2754⟩⟩,⟨⟨Z508,Z3883,Z508,Z508⟩,⟨Z1315,Z5694,Z1315,Z1315⟩,⟨Z2182,Z6660,Z2182,Z2182⟩,⟨(R u104 Z2886 104),Z7509,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4817 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6796,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3199,Z7676,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1022 84),(R (R Z5044 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1730,Z6244,Z1730,Z1730⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3738,Z340,Z340⟩,⟨Z1175,Z5455,Z1175,Z1175⟩,⟨Z1968,Z6476,Z1968,Z1968⟩,⟨Z2782,Z7280,Z2782,Z2782⟩⟩,⟨⟨Z543,(R (R Z4746 u8 8) u72 72),Z543,Z543⟩,⟨Z1357,Z5749,Z1357,Z1357⟩,⟨Z2225,Z6690,Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z7559,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z696,(R (R Z4838 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1498 93),Z6050,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,Z7714,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3547,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1038 84),(R (R Z5145 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z6290,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7132,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1201,Z5514,Z1201,Z1201⟩,⟨(R u104 Z2070 104),Z6524,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u103 Z2830 103),Z7343,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z564,(R (R Z4766 u8 8) u72 72),Z564,Z564⟩,⟨Z1401,(R (R Z5847 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2255,Z6736,Z2255,Z2255⟩,⟨Z3017,Z7593,Z3017,Z3017⟩⟩,⟨⟨Z776,(R (R Z4861 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1532 93),Z6098,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6847,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,Z7753,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z7828,(R u65 Z25 65)⟩,⟨(R u84 Z922 84),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z6160,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2469 104),Z6901,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,Z5254,Z1119,Z1119⟩,⟨Z1860,Z6392,Z1860,Z1860⟩,⟨(R Z2675 u124 124),Z7210,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨Z1254,(R (R Z5622 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2164,Z6634,Z2164,Z2164⟩,⟨Z2871,Z7395,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4803 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1441 84),Z5978,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2292 u124 124),Z6767,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7646,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z4996,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1645,Z6212,Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1144,Z5420,Z1144,Z1144⟩,⟨(R Z1946 u40 40),Z6440,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2768,Z7251,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3887,Z512,Z512⟩,⟨Z1327,(R (R Z5702 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2186,Z6668,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z7515,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),Z6018,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,Z7684,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3500,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1026 84),(R (R Z5055 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1753,Z6254,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7097,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,Z5474,Z1184,Z1184⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6484,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2786,Z7290,Z2786,Z2786⟩⟩,⟨⟨Z547,(R (R Z4750 u8 8) u72 72),Z547,Z547⟩,⟨Z1368,(R (R Z5771 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2238,Z6704,Z2238,Z2238⟩,⟨Z2989,Z7567,Z2989,Z2989⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z6058,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6828,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3268,Z7721,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3568,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1042,Z5174,Z1042,Z1042⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7152,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3818,Z465,Z465⟩,⟨Z1216,Z5528,Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z6542,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z7351,Z2835,Z2835⟩⟩,⟨⟨Z568,(R (R Z4771 u8 8) u72 72),Z568,Z568⟩,⟨Z1406,(R (R Z5863 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2265 u60 60),Z6744,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3037,Z7612,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4871 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1536 93),Z6106,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z6866,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3305,Z7759,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3352,Z7842,(R u1 Z36 1)⟩,⟨Z926,Z4911,Z926,Z926⟩,⟨(R u93 Z1594 93),Z6178,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2484 u80 80),Z6948,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3635,Z267,Z267⟩,⟨Z1125,Z5279,Z1125,Z1125⟩,⟨Z1864,Z6404,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z7228,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨(R u93 Z1287 93),Z5648,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6644,Z2171,Z2171⟩,⟨(R u104 Z2876 104),Z7494,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z595,(R (R Z4809 u8 8) u72 72),Z595,Z595⟩,⟨(R u84 Z1450 84),Z5986,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),Z6773,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3169,Z7650,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,(R (R Z5009 u60 60) u124 124),Z981,Z981⟩,⟨Z1654,Z6220,Z1654,Z1654⟩,⟨(R u49 Z2528 49),Z6999,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3716,Z298,Z298⟩,⟨Z1148,Z5434,Z1148,Z1148⟩,⟨(R u104 Z1951 104),Z6452,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2774,Z7256,Z2774,Z2774⟩⟩,⟨⟨Z522,(R (R Z4737 u8 8) u72 72),Z522,Z522⟩,⟨Z1343,Z5716,Z1343,Z1343⟩,⟨(R u35 Z2197 35),Z6676,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u113 Z2934 113),Z7525,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4828 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z6026,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3232,Z7690,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1030 84),Z5093,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1759 u97 97),Z6270,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2576 49),Z7111,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨Z1192,Z5490,Z1192,Z1192⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6494,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2815,Z7330,Z2815,Z2815⟩⟩,⟨⟨Z555,(R (R Z4755 u8 8) u72 72),Z555,Z555⟩,⟨Z1383,Z5785,Z1383,Z1383⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z7576,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4850 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1508 29),Z6078,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6834,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3278,Z7729,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3581,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 Z1826 35),Z6362,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2628,Z7165,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3826,Z475,Z475⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5539 u60 60) u124 124),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2121 109),Z6550,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z7357,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4775 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1411,(R (R Z5872 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2269,Z6748,Z2269,Z2269⟩,⟨Z3043,Z7616,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4875 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),Z6122,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6872,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3312 u124 124),Z7763,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z7818,(R u1 Z9 1)⟩,⟨Z901,(R (R Z4890 u8 8) u72 72),Z901,Z901⟩,⟨(R u29 Z1567 29),Z6144,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6877,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1101,Z5216,Z1101,Z1101⟩,⟨Z1834,Z6380,Z1834,Z1834⟩,⟨(R (R Z2653 u20 20) u60 60),Z7181,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z3847,Z483,Z483⟩,⟨(R u84 Z1232 84),Z5587,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z2853,Z7382,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z5960,Z1419,Z1419⟩,⟨Z2277,Z6757,Z2277,Z2277⟩,⟨(R Z3048 u124 124),Z7632,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,Z7848,(R u1 Z41 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z4957,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1624,Z6188,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z6970,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3645,Z281,Z281⟩,⟨Z1134,(R (R Z5300 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6424,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,Z7237,Z2748,Z2748⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨Z1307,Z5666,Z1307,Z1307⟩,⟨Z2178,Z6654,Z2178,Z2178⟩,⟨(R u104 Z2883 104),Z7506,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z606,(R (R Z4814 u8 8) u72 72),Z606,Z606⟩,⟨(R u29 Z1469 29),Z6004,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6793,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7670,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R u84 Z1019 84),Z5019,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7025,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3726,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1165,Z5441,Z1165,Z1165⟩,⟨(R u104 Z1962 104),Z6470,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2779,Z7276,Z2779,Z2779⟩⟩,⟨⟨Z539,(R (R Z4742 u8 8) u72 72),Z539,Z539⟩,⟨Z1354,(R (R Z5744 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2218,Z6683,Z2218,Z2218⟩,⟨Z2953,Z7547,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z6038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6819,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,Z7696,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z5123,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u35 Z1773 35),Z6284,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u49 Z2588 49),Z7127,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,Z5504,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6514,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2827 103),Z7337,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z561,(R (R Z4763 u8 8) u72 72),Z561,Z561⟩,⟨Z1395,Z5800,Z1395,Z1395⟩,⟨Z2249,Z6731,Z2249,Z2249⟩,⟨(R Z2998 u124 124),Z7590,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4857 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z6090,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6844,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3292,Z7750,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7823,(R u65 Z20 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4899 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6154,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2442 16),Z6881,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5244 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u104 Z1857 104),Z6386,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u84 Z2667 84),Z7187,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z489,Z3855,Z489,Z489⟩,⟨Z1242,Z5610,Z1242,Z1242⟩,⟨Z2158,Z6568,Z2158,Z2158⟩,⟨Z2867,Z7391,Z2867,Z2867⟩⟩,⟨⟨Z581,(R (R Z4800 u8 8) u72 72),Z581,Z581⟩,⟨(R (R Z1438 u20 20) u60 60),Z5968,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2286,Z6762,Z2286,Z2286⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7641,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),(R (R Z4988 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1637,Z6206,Z1637,Z1637⟩,⟨(R u113 Z2515 113),Z6981,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨Z1140,(R (R Z5310 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z6432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,Z7243,Z2757,Z2757⟩⟩,⟨⟨Z509,Z3884,Z509,Z509⟩,⟨Z1321,(R (R Z5695 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2183,Z6662,Z2183,Z2183⟩,⟨Z2888,Z7510,Z2888,Z2888⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4819 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),Z6012,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6799,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,Z7677,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3495,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u84 Z1023 84),(R (R Z5048 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1735 u33 33),Z6246,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2553 113),Z7033,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3739,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1177,Z5460,Z1177,Z1177⟩,⟨Z1969,Z6478,Z1969,Z1969⟩,⟨Z2783,Z7281,Z2783,Z2783⟩⟩,⟨⟨Z544,(R (R Z4747 u8 8) u72 72),Z544,Z544⟩,⟨Z1358,(R (R Z5750 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2231,Z6692,Z2231,Z2231⟩,⟨(R Z2972 u60 60),Z7560,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z714,(R (R Z4839 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1499 93),Z6052,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6825,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3264,Z7716,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3550,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1039 84),Z5150,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z6292,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u113 Z2602 113),Z7134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨Z1203,(R (R Z5518 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u104 Z2073 104),Z6528,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2831,Z7346,Z2831,Z2831⟩⟩,⟨⟨Z565,(R (R Z4767 u8 8) u72 72),Z565,Z565⟩,⟨Z1402,Z5848,Z1402,Z1402⟩,⟨Z2257,Z6738,Z2257,Z2257⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4862 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1533 93),Z6100,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6863,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,Z7754,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,Z7830,(R u65 Z28 65)⟩,⟨(R u84 Z923 84),(R (R Z4903 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z6168,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u104 Z2472 104),Z6907,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z244,Z3620,Z244,Z244⟩,⟨Z1120,(R (R Z5255 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u104 Z1861 104),Z6396,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2681,Z7217,Z2681,Z2681⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨(R u29 Z1255 29),Z5623,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6636,Z2165,Z2165⟩,⟨(R u104 Z2872 104),Z7397,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z585,(R (R Z4804 u8 8) u72 72),Z585,Z585⟩,⟨(R u84 Z1444 84),Z5980,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2293 u124 124),Z6768,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7647,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z972 84),(R (R Z4999 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1647,Z6214,Z1647,Z1647⟩,⟨(R u49 Z2524 49),Z6994,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3679,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1145,Z5422,Z1145,Z1145⟩,⟨(R Z1947 u40 40),Z6444,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2769,Z7252,Z2769,Z2769⟩⟩,⟨⟨Z516,(R (R Z4733 u8 8) u72 72),Z516,Z516⟩,⟨Z1330,(R (R Z5705 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2187,Z6670,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z7517,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4824 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),Z6020,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7685,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1027 84),(R (R Z5070 u60 60) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1754,Z6256,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1187,Z5476,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6486,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2787,Z7292,Z2787,Z2787⟩⟩,⟨⟨Z548,(R (R Z4751 u8 8) u72 72),Z548,Z548⟩,⟨Z1369,Z5775,Z1369,Z1369⟩,⟨(R Z2239 u99 99),Z6708,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2990,Z7571,Z2990,Z2990⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4847 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),Z6062,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6829,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,Z7722,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3572,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1820 35),Z6356,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2614 113),Z7154,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,Z3821,Z466,Z466⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5529 u60 60) u124 124),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2110 109),Z6544,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z7352,Z2840,Z2840⟩⟩,⟨⟨Z569,(R (R Z4772 u8 8) u72 72),Z569,Z569⟩,⟨Z1407,(R (R Z5866 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2266 u60 60),Z6745,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3038,Z7613,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4872 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1552,Z6114,Z1552,Z1552⟩,⟨(R u45 Z2398 45),Z6867,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3306,Z7760,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3353,Z7844,(R u1 Z37 1)⟩,⟨Z927,Z4931,Z927,Z927⟩,⟨(R u93 Z1595 93),Z6180,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6952,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3639,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1127,Z5281,Z1127,Z1127⟩,⟨(R Z1868 u99 99),Z6408,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2714 113),Z7231,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,⟨(R u93 Z1292 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,Z6645,Z2174,Z2174⟩,⟨Z2877,Z7500,Z2877,Z2877⟩⟩,⟨⟨Z599,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z599,Z599⟩,⟨Z1451,Z5988,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z6774,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3179,Z7651,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u81 81),Z5012,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1655 u80 80),Z6222,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z7016,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3718,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1154,Z5436,Z1154,Z1154⟩,⟨(R u104 Z1953 104),Z6454,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2775,Z7272,Z2775,Z2775⟩⟩,⟨⟨Z525,(R (R Z4738 u8 8) u72 72),Z525,Z525⟩,⟨Z1347,(R (R Z5722 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u35 Z2198 35),Z6678,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u113 Z2939 113),Z7526,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4829 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),Z6028,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6811,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,Z7691,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1031 84),Z5098,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1760 u97 97),Z6272,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2577 49),Z7112,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R (R Z5491 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6496,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2819 103),Z7331,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,(R (R Z4757 u8 8) u72 72),Z556,Z556⟩,⟨Z1386,(R (R Z5786 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2243,Z6719,Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z7577,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4852 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),Z6080,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6838,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3279,Z7731,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3582,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1082 93),Z5208,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1827 35),Z6364,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2649 u60 60),Z7166,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z476,Z3827,Z476,Z476⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5569 u60 60) u124 124),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),Z6552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,Z7360,Z2845,Z2845⟩⟩,⟨⟨Z573,(R (R Z4777 u8 8) u72 72),Z573,Z573⟩,⟨Z1412,Z5907,Z1412,Z1412⟩,⟨Z2270,Z6750,Z2270,Z2270⟩,⟨Z3044,Z7621,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4885 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z6124,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6873,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3313 u124 124),Z7764,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7819,(R u1 Z12 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z6146,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6878,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z194,Z3594,Z194,Z194⟩,⟨Z1107,Z5218,Z1107,Z1107⟩,⟨Z1838,Z6381,Z1838,Z1838⟩,⟨(R (R Z2654 u20 20) u60 60),Z7182,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z485,Z3848,Z485,Z485⟩,⟨Z1236,Z5592,Z1236,Z1236⟩,⟨Z2151,Z6562,Z2151,Z2151⟩,⟨Z2855,Z7386,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4782 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1425,Z5962,Z1425,Z1425⟩,⟨Z2279,Z6758,Z2279,Z2279⟩,⟨(R Z3049 u124 124),Z7633,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7852,(R u1 Z42 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4963 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u16 Z1625 16),Z6192,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2508 113),Z6971,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3647,Z282,Z282⟩,⟨Z1135,Z5301,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z6426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z7238,Z2749,Z2749⟩⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,⟨Z1309,Z5668,Z1309,Z1309⟩,⟨Z2179,Z6656,Z2179,Z2179⟩,⟨Z2884,Z7507,Z2884,Z2884⟩⟩,⟨⟨Z607,(R (R Z4815 u8 8) u72 72),Z607,Z607⟩,⟨(R u29 Z1473 29),Z6006,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6794,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,Z7671,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1020 84),(R (R Z5039 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,Z6240,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z7027,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3729,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1167,Z5448,Z1167,Z1167⟩,⟨(R u104 Z1963 104),Z6472,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2780,Z7277,Z2780,Z2780⟩⟩,⟨⟨Z541,(R (R Z4744 u8 8) u72 72),Z541,Z541⟩,⟨Z1355,(R (R Z5747 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2219,Z6684,Z2219,Z2219⟩,⟨Z2965,Z7548,Z2965,Z2965⟩⟩,⟨⟨Z671,(R (R Z4836 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6822,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,Z7712,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3545,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1036 84),(R (R Z5124 u60 60) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u35 Z1774 35),Z6286,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7130,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,(R (R Z5506 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6516,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2828,Z7341,Z2828,Z2828⟩⟩,⟨⟨Z562,(R (R Z4764 u8 8) u72 72),Z562,Z562⟩,⟨Z1396,(R (R Z5811 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2251,Z6732,Z2251,Z2251⟩,⟨Z2999,Z7591,Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4858 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),Z6092,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6845,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3293,Z7751,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z7824,(R u65 Z21 65)⟩,⟨(R u84 Z920 84),(R (R Z4900 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),Z6156,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u40 40),Z6882,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨Z1858,Z6388,Z1858,Z1858⟩,⟨(R u84 Z2670 84),Z7203,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z491,Z3857,Z491,Z491⟩,⟨(R u84 Z1245 84),(R (R Z5614 u60 60) u124 124),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,⟨Z2868,Z7393,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4801 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5974,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2289 u124 124),Z6763,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7642,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),Z4991,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1641,Z6208,Z1641,Z1641⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6982,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z292,Z3674,Z292,Z292⟩,⟨Z1142,(R (R Z5311 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨Z2762,Z7247,Z2762,Z2762⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨Z2184,Z6664,Z2184,Z2184⟩,⟨Z2893,Z7511,Z2893,Z2893⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4820 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),Z6014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z7680,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1024 84),(R (R Z5051 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1736 u33 33),Z6248,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2554 113),Z7058,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1179,Z5464,Z1179,Z1179⟩,⟨Z1975,Z6480,Z1975,Z1975⟩,⟨Z2784,Z7282,Z2784,Z2784⟩⟩,⟨⟨Z545,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z545,Z545⟩,⟨Z1359,(R (R Z5751 u60 60) u124 124),Z1359,Z1359⟩,⟨(R Z2236 u99 99),Z6696,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2978,Z7563,Z2978,Z2978⟩⟩,⟨⟨Z715,(R (R Z4842 u8 8) u72 72),Z715,Z715⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6826,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3266,Z7717,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3564,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),Z5161,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6350,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2603 113),Z7135,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1205,Z5521,Z1205,Z1205⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6530,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u103 Z2832 103),Z7347,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4769 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1403,(R (R Z5850 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2260,Z6741,Z2260,Z2260⟩,⟨Z3019,Z7595,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),Z6102,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6864,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3300,Z7757,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3339,Z7831,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z924 84),Z4906,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1592 93),Z6170,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u104 Z2475 104),Z6910,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1122,(R (R Z5265 u60 60) u124 124),Z1122,Z1122⟩,⟨(R u104 Z1862 104),Z6400,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2682 49),Z7220,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z3873,Z498,Z498⟩,⟨(R u93 Z1281 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6638,Z2166,Z2166⟩,⟨(R u104 Z2874 104),Z7489,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z593,(R (R Z4806 u8 8) u72 72),Z593,Z593⟩,⟨Z1445,Z5982,Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z6769,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7648,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,Z5005,Z979,Z979⟩,⟨Z1650,Z6216,Z1650,Z1650⟩,⟨(R u49 Z2525 49),Z6995,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1146,Z5427,Z1146,Z1146⟩,⟨(R Z1948 u40 40),Z6448,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2771,Z7253,Z2771,Z2771⟩⟩,⟨⟨Z518,(R (R Z4734 u8 8) u72 72),Z518,Z518⟩,⟨Z1333,(R (R Z5706 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2188,Z6672,Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z7521,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4825 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1488 93),Z6022,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6805,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7686,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3503,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1028 84),Z5088,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,Z6266,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7106,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3762,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1190,(R (R Z5478 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6488,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2796,Z7308,Z2796,Z2796⟩⟩,⟨⟨Z550,(R (R Z4753 u8 8) u72 72),Z550,Z550⟩,⟨Z1370,(R (R Z5776 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2240 u99 99),Z6710,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2991,Z7572,Z2991,Z2991⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4848 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z6074,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6832,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3273,Z7725,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3574,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1821 35),Z6358,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2616 113),Z7156,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R Z1223 u20 20),Z5532,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2115 109),Z6546,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z7355,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4773 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1408,(R (R Z5869 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2267 u60 60),Z6746,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3041,Z7614,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),Z6118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6868,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3310,Z7761,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3355,Z7845,(R u1 Z38 1)⟩,⟨(R Z934 u81 81),(R (R Z4934 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1604,Z6182,Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z6954,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3641,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1131,(R (R Z5282 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z7232,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z3877,Z502,Z502⟩,⟨(R u93 Z1293 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z6647,Z2175,Z2175⟩,⟨(R u104 Z2878 104),Z7501,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z600,(R (R Z4811 u8 8) u72 72),Z600,Z600⟩,⟨(R u84 Z1453 84),Z5990,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2306 45),Z6775,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3180,Z7667,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),Z5014,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1656 u80 80),Z6224,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1155,Z5437,Z1155,Z1155⟩,⟨(R u104 Z1954 104),Z6456,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2776,Z7273,Z2776,Z2776⟩⟩,⟨⟨Z531,(R (R Z4739 u8 8) u72 72),Z531,Z531⟩,⟨Z1348,Z5732,Z1348,Z1348⟩,⟨(R u35 Z2203 35),Z6680,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2942,Z7529,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4831 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z6030,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6813,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,Z7692,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1032 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1761 u97 97),Z6274,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7117,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z429,Z3774,Z429,Z429⟩,⟨Z1195,(R (R Z5496 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6508,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2820,Z7332,Z2820,Z2820⟩⟩,⟨⟨Z557,(R (R Z4758 u8 8) u72 72),Z557,Z557⟩,⟨Z1389,(R (R Z5787 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2244,Z6720,Z2244,Z2244⟩,⟨(R Z2995 u124 124),Z7581,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z750,(R (R Z4854 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1510 29),Z6082,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6841,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3280,Z7732,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z182,Z3585,Z182,Z182⟩,⟨(R u93 Z1088 93),Z5209,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u35 Z1828 35),Z6374,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7172,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,⟨(R u84 Z1228 84),(R (R Z5581 u60 60) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2128 109),Z6554,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z7361,Z2847,Z2847⟩⟩,⟨⟨Z574,(R (R Z4778 u8 8) u72 72),Z574,Z574⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨Z2272,Z6751,Z2272,Z2272⟩,⟨Z3045,Z7625,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z6128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6874,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3315 u124 124),Z7765,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35802 ok35802)
