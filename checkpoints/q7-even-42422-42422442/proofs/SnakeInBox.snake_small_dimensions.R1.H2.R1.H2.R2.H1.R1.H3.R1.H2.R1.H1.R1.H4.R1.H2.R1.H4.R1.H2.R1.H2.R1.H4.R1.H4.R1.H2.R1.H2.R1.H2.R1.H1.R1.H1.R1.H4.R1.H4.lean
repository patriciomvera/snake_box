import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s28720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 7822194189957278826520) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 100067638165556) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 129754720993336) (lf 942147) (lf 942147))) (node (node (lf 4899282953) (lf 3473761) (lf 4899282953) (lf 4899282953)) (node (lf 1044928033423917192) (lf 7084333436405832597532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 131955623329876) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960348811304) (lf 1153040260453302352) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161207443) (lf 819741998096760862) (lf 14161207443) (lf 14161207443)) (node (lf 7583834153) (lf 100066161770526) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726248130400632852) (lf 16509788278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1974385)) (node (node (lf 48929945346069) (lf 963875879145439267) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 7084360466799689891884) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 78074720927756) (lf 119311441666201) (lf 119311441666201)) (lf 17181802684))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 9371954894725486215220) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 140750776959046) (lf 1597603) (lf 1597603))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 3020201997) (lf 9371765730346996776988) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235)) (node (node (lf 117110136283283) (lf 11274838056) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 9371954882630858309662) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 1044926383417786406) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753663541484)) (node (node (lf 119307280507017) (lf 1080980471888609364) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 9371810775139363586092) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 91268994875406) (lf 1827027) (lf 1827027)) (lf 70927023743041))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 117657945423896) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 9371954895824997842998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 7305793448880598712356) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 8855401011470265925660) (lf 7449468971) (lf 7449468971)) (node (lf 1605772) (lf 10403037198) (lf 1605772) (lf 1605772)) (lf 16175177957)) (node (node (lf 7822230220957885309060) (lf 1144021519279570988) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 98967321215016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 140747891277904) (lf 135804250415303) (lf 135804250415303)) (lf 134706483601589)) (node (node (lf 1269899) (lf 16107724912) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 127553281785876) (lf 17114603743) (lf 17114603743)) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 3825541129) (lf 86871887822876) (lf 3825541129) (lf 3825541129)) (node (lf 15503794375) (lf 123158187999296) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 972885277557784644) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739465) (lf 1144021517937393688) (lf 1006739465) (lf 1006739465)) (node (lf 8781505959233624260750) (lf 7084324430306089467934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 12349038648) (lf 1728595) (lf 1728595)) (lf 16175194347)) (node (node (lf 100615985488019) (lf 878307492533633076) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 116559507521576) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 8560027915313891016712) (lf 53332287348821) (lf 53332287348821)) (lf 140204310323383)) (node (node (lf 105014031999119) (lf 8855139800492854706200) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 8855337970971087274030) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695248) (lf 127554355527716) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3211543)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 9371720692151699734552) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 8855301945472603127860) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 140749837434936) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400875) (lf 8264925057125391384604) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 131955757547606) (lf 57729796874309) (lf 57729796874309)) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 747687708499165220) (lf 119311307530437) (lf 119311307530437)) (lf 8657969263)) (node (node (lf 31337759285257) (lf 1080969471201927232) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 9371756731943835041836) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622395033) (lf 91268860657676) (lf 123709622395033) (lf 123709622395033)) (lf 115457138711704186634747998))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 7896071238244798824472) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 7822284278442500816950) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 16509747280) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 8855301932278463594524) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 85221278613512) (lf 128107668906181) (lf 128107668906181)) (lf 1941613)) (node (node (lf 99516071190661) (lf 864785697394393132) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 6420241649148895789096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 107762542051396) (lf 48934106488855) (lf 48934106488855)) (lf 16443662515)) (node (node (lf 119309428007061) (lf 1080981571400237142) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495894168) (lf 8855392013067104190508) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321749) (lf 118756785979406) (lf 6510321749) (lf 6510321749)) (lf 17249067233))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 3825541159) (lf 131951596797976) (lf 3825541159) (lf 3825541159)) (node (lf 15369576645) (lf 7822320312737077985344) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 878288798956634136) (lf 2080497675) (lf 2080497675)) (node (lf 61026049777679) (lf 131951865233436) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 891797947900542990) (lf 14966907023) (lf 14966907023)) (lf 16175177901)) (node (node (lf 47832447000599) (lf 900815593925050414) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 81372987424776) (lf 118211661586583) (lf 118211661586583)) (lf 1103514964915290292)) (node (node (lf 10478164998020038606868) (lf 17046683715) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 7084369475098456277038) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9445705824631253565460) (lf 14967038111) (lf 14967038111)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 8264898035527627112476) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 7896161336625625464904) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 8707836088069808390212) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940873) (lf 819740898585133084) (lf 5435940873) (lf 5435940873)) (node (lf 4362461225) (lf 94568603549726) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 13288128539) (lf 14295916691) (lf 14295916691)) (lf 132507192058031)) (node (node (lf 118208171532423) (lf 13087703092) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 8855446054063609479208) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 7305793433487435923464) (lf 53332287348761) (lf 53332287348761)) (lf 1144050111280365750)) (node (node (lf 999903581552459918) (lf 8855148807692109463576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548469) (lf 116559910174766) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 101166210285606) (lf 140752589668568) (lf 140752589668568)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 7895990173451506008088) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8855337974269622157364) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 7379508363183486566428) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640)) (node (node (lf 46731190509573) (lf 1080950779504255006) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 7896161313535881281566) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 972867689868099620) (lf 134704470319253) (lf 134704470319253)) (lf 7584194641)) (node (node (lf 10330573011789929414664) (lf 1144019866924638272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 8855256905078282829868) (lf 106115288719541) (lf 106115288719541)) (node (lf 977398781112287384) (lf 9395896332) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304358953199))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 9371810764144247308312) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 9371810780636921724982) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 130856380121176) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946263563) (lf 3342711) (lf 1946263563) (lf 1946263563)) (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 1107970729612066824) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1639370194860933164)) (node (node (lf 117108525670533) (lf 954857684640227372) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 8264916056523206393896) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1044942876092203076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1108019665060905138)) (node (node (lf 972878684850667668) (lf 1080987066810892384) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007677) (lf 8855401020266358947884) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (lf 141304358772929))) (node (node (node (lf 1006706695) (lf 3260747) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 6346391615862070296604) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369543813) (lf 7896161332227578953792) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 7969876246530466807864) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 819744752580083736) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 6420223629252828135454) (lf 105015105872015) (lf 105015105872015)) (node (lf 14899789966) (lf 10403086356) (lf 14899789966) (lf 14899789966)) (lf 1941677)) (node (node (lf 100615582834835) (lf 1080959579020197934) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 8855301938875533361192) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 101164197019656) (lf 135804116066455) (lf 135804116066455)) (lf 69826975031351)) (node (node (lf 86321998758028) (lf 6420169582758764707864) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575925) (lf 100067235512366) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 118757322850326) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 6715389547731715719196) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1153030364848586822) (lf 16577781927) (lf 16577781927))) (node (node (lf 663565) (lf 1008892084880957468) (lf 663565) (lf 663565)) (node (lf 925743) (lf 8855220868584682405918) (lf 925743) (lf 925743)) (node (lf 8929188018558074372242) (lf 14496235547) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114718443)) (node (node (lf 7895918115861830975622) (lf 864791188510081078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 139649252048936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 891787498379329544) (lf 48933972287513) (lf 48933972287513)) (lf 1040507)) (node (node (lf 352291) (lf 7895963151853741735960) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 130853024677926) (lf 843877) (lf 843877)) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 7379508360984463310872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 13288210502) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 698136016694919176) (lf 57730333745161) (lf 57730333745161)) (lf 1080992018976014504)) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 8855401012569777553438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1153011674963247140) (lf 134704470204565) (lf 134704470204565)) (lf 141303419363565)) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 7896071249239915102252) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 135249326424076) (lf 761939) (lf 761939)) (lf 1153061708313116862))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 8265096191712208519192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 9371900852629469298742) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 135255500439656) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3416479) (lf 10537246859) (lf 10537246859)) (node (lf 1062952877763674252) (lf 8265096193911231774748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 738675560435449868) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1941739)) (node (node (lf 7822122132367603810436) (lf 11544059948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 8264925063722461151272) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1044943975603830854) (lf 119311441748167) (lf 119311441748167)) (lf 13724904574675183108148)) (node (node (lf 253979) (lf 1144037461594194016) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 123156845821996) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 101165002326036) (lf 6376054815) (lf 6376054815)) (lf 141303419248833))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 7046766629) (lf 7822131141761518780444) (lf 7046766629) (lf 7046766629)) (node (lf 12027664485213765386246) (lf 8265105220901695832128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 8560262128882793775160) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 10939990040) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260774) (lf 92369580261406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 85222218137622) (lf 62128917192777) (lf 62128917192777)) (lf 69826438324271)) (node (node (lf 118208171548823) (lf 13087653934) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 8265042157312772997160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 118756383326216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310421719)) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 8855301942174068244526) (lf 4094074909) (lf 4094074909)) (node (lf 70925010280529) (lf 91270471270436) (lf 70925010280529) (lf 70925010280529)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 8855211860285916020764) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8855401042256591503444) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1044953867785797712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 1144000075715338268) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 8264952079822667284510) (lf 532525) (lf 532525)) (node (lf 64327403610133) (lf 15838961772) (lf 64327403610133) (lf 64327403610133)) (lf 140203773452463)) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 7895990184446622285868) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 1044909887320621064) (lf 119311441764553) (lf 119311441764553)) (lf 17248919741)) (node (node (lf 1400995) (lf 6420241640352802766872) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 139649654702126) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 108863999754296) (lf 876647) (lf 876647)) (lf 3408159))))) (node (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 8264916047727113371672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 130854232637496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 7379481341585722294300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 9372026969911710318676) (lf 48933166964745) (lf 48933166964745)) (lf 13282160193960214593576)) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 925737) (lf 9371765731446508404766) (lf 925737) (lf 925737)) (node (lf 102762974708232082422267924) (lf 17180917787) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129856946281)) (node (node (lf 31337759301641) (lf 963875879145463872) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 8264952087519248678956) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622493385) (lf 81373255860236) (lf 123709622493385) (lf 123709622493385)) (lf 16376496316))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 131953475846196) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 14496235600) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 7315234853) (lf 7822284264148849655836) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906183) (lf 747682759421771784) (lf 128107668906183) (lf 128107668906183)) (lf 15906726059)) (node (node (lf 86321931657349) (lf 13087604776) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 131951999451166) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070629994644) (lf 1071947981182058534) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 7986913395)) (node (node (lf 119309428007063) (lf 14227767363) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288604825) (lf 7896107278036934131756) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 101164599672846) (lf 1826971) (lf 1826971)) (lf 70927023611969))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 9371909843336049639448) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 131953610063926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 7969876235535350530084) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611119757) (lf 3473791) (lf 11611119757) (lf 11611119757)) (node (lf 3154436111) (lf 117658213859356) (lf 3154436111) (lf 3154436111)) (node (lf 1933452) (lf 738675560569667598) (lf 1933452) (lf 1933452)) (lf 132507057823917)) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7379517376979811090472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1044953871208480856) (lf 119311441649815) (lf 119311441649815)) (lf 16443547861)) (node (node (lf 1286173) (lf 1144046255204073539) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 134150351650836) (lf 15101321375) (lf 15101321375)) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 7046897705) (lf 7084306414808068325404) (lf 7046897705) (lf 7046897705)) (node (lf 13490512007) (lf 9371954901322555981888) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1044942872669454404) (lf 16577798375) (lf 16577798375))) (node (node (lf 122893) (lf 711654507528044572) (lf 122893) (lf 122893)) (node (lf 3154485289) (lf 7379472335485979164702) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 13153894427) (lf 5839167571) (lf 5839167571)) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 1080962874132160564) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 9371900844932887904296) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 7231952413996934955016) (lf 48934106603593) (lf 48934106603593)) (lf 140204310192311)) (node (node (lf 855771350710796430) (lf 85772107743256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581245) (lf 109962840309806) (lf 1581245) (lf 1581245)) (node (lf 12987084341976450662480) (lf 134151425392676) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 7084333434206809341976) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 108864805060676) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154485291) (lf 8855220867485170778140) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9372026971011221946454) (lf 44535120437257) (lf 44535120437257)) (lf 132506789388457)) (node (node (lf 46731190542357) (lf 1008895937332641822) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771155) (lf 828752501791981604) (lf 134704738771155) (lf 134704738771155)) (lf 7584211025)) (node (node (lf 48929945329673) (lf 12886237248) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953443865) (lf 7084369473998944649260) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905638600) (lf 101164465455116) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 115457138711704186634616894))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 8265006119719660945432) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 7896071254737473241142) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 17180917840) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 105563585773596) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 972862740790706184) (lf 119310502109321) (lf 119310502109321)) (lf 1639371844329750628)) (node (node (lf 117108257235077) (lf 864785690951942188) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 7084324435803647606824) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 972885277557686299) (lf 65426915254295) (lf 65426915254295)) (lf 16577880275)) (node (node (lf 119309428007049) (lf 14362001475) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845361676440) (lf 116559775957036) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321693) (lf 127552879132686) (lf 6510321693) (lf 6510321693)) (lf 17249067201))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 9372026936926361485336) (lf 2751782921) (lf 2751782921)) (node (lf 13490495621) (lf 8855337980866691924032) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 7969876236634862157862) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497671) (lf 774708756306296856) (lf 2080497671) (lf 2080497671)) (node (lf 96218744414351) (lf 9372026939125384740892) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 85221681266702) (lf 16040648847) (lf 16040648847)) (lf 1941733)) (node (node (lf 47832447049751) (lf 963865988708352046) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 7822284270745919422504) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 6789077433839769534472) (lf 135804116164759) (lf 135804116164759)) (lf 2023543)) (node (node (lf 10478164998020038606860) (lf 17047249022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 7379517380278345973806) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 101165136543766) (lf 2089183) (lf 2089183)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 3277145) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 8855193845887406506012) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 8855392028460266979400) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 8781623064364780814404) (lf 16040911047) (lf 16040911047))) (node (node (lf 663567) (lf 864780749122306076) (lf 663567) (lf 663567)) (node (lf 385065) (lf 9371720695450234617886) (lf 385065) (lf 385065)) (node (lf 16309215443) (lf 13288824902) (lf 16309215443) (lf 16309215443)) (lf 17114734831)) (node (node (lf 118209782210711) (lf 1144013269854871604) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 123156577386536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 882780299124572168) (lf 48934106505241) (lf 48934106505241)) (lf 1144050111280234678)) (node (node (lf 8191210140077751713934) (lf 86871619387416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 9371900848231422787630) (lf 12684992669) (lf 12684992669)) (node (lf 15101313240) (lf 11140726822) (lf 15101313240) (lf 15101313240)) (lf 3522841)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 8855220865286147522584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 109963242962996) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 134153572876356) (lf 1892547) (lf 1892547))) (node (node (lf 756688309476966532) (lf 3195245) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772000427) (lf 8264952078723155656732) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 139654083887216) (lf 57730333810761) (lf 57730333810761)) (lf 1080992019110461608)) (node (node (lf 46732801187861) (lf 1080971123556745246) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 8855392005370522796062) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1044925283906158628) (lf 134704738771141) (lf 134704738771141)) (lf 7584161873)) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974313) (lf 100067101294636) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 118756651761676) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153061708850118878))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 134154915053656) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 3449251) (lf 3020136461) (lf 3020136461)) (node (lf 846771849111306380) (lf 109961632350236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 1153006725885853704) (lf 972888033719779464) (lf 972888033719779464)) (lf 1639371844329701420)) (node (node (lf 117110136348821) (lf 1080958476085461027) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 8855211866882985787432) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1153029265337311300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2007157)) (node (node (lf 972878684850667656) (lf 1080987068958376032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 117659287601196) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 140747018862606) (lf 8523620447) (lf 8523620447)) (lf 17248952545))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 8560172056890246201400) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 864780748853870616) (lf 10671480971) (lf 10671480971)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 15973531790) (lf 85222083919892) (lf 15973531790) (lf 15973531790)) (lf 1957999)) (node (node (lf 118207768879251) (lf 11677319203) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258007) (lf 105564391079976) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 107761266884616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13798732086116386390102)) (node (node (lf 103364630364308) (lf 6641530511643681980440) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800657) (lf 135249997512726) (lf 53332555800657) (lf 53332555800657)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 7084324429206577840156) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 131954818023496) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8560262136579375169606) (lf 15503777959) (lf 15503777959))) (node (node (lf 663561) (lf 10940022812) (lf 663561) (lf 663561)) (node (lf 4362444841) (lf 95668115193886) (lf 4362444841) (lf 4362444841)) (node (lf 1744981) (lf 14496784472) (lf 1744981) (lf 1744981)) (lf 140203773485231)) (node (node (lf 7896026205551489900690) (lf 1008906378532118582) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 7969885227341442498568) (lf 53332287234073) (lf 53332287234073)) (lf 1007731)) (node (node (lf 417827) (lf 8264898033328603856920) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 8855446057362144362542) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 134151559610406) (lf 876645) (lf 876645)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8855401024664405458996) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 118760544075846) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652502150) (lf 3260783) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 7822239228152575868956) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 698140414741495816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1925227)) (node (node (lf 117108257235091) (lf 1144001175226966046) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 882796796832153638) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141303419363561)) (node (node (lf 101715094462613) (lf 1144024264971190339) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107875993) (lf 8265006130714777223212) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 140746884644876) (lf 1007709) (lf 1007709)) (lf 1148553160883421374))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 8855392002071987912728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 135255768875116) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 8855392004271011168284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486246156182241290) (lf 747682759690207244) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 15906726061)) (node (node (lf 7822230220957885309074) (lf 11543273516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 8855220874082240544808) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 118757658394704) (lf 119311441748119) (lf 119311441748119)) (lf 1675403389523623988)) (node (node (lf 1286299) (lf 1144037459110920259) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 9371954890327439704108) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 107762072190996) (lf 8523603999) (lf 8523603999)) (lf 1157564758318907584))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 7895918118056491204636) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 8855401031261475225664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 891820483728162884) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 10201096216) (lf 11745222791) (lf 11745222791)) (node (lf 1071952929991475342) (lf 9371702681051725103134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 11007123492) (lf 6510223433) (lf 6510223433)) (lf 69826438291503)) (node (node (lf 100615582834823) (lf 1144009973803499566) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 8855337967672552390696) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 127552476479496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310421687)) (node (node (lf 10551960965571011592206) (lf 7822122132363240767512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095537232) (lf 101166076067876) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178773))) (node (node (node (lf 4899020807) (lf 3375457) (lf 4899020807) (lf 4899020807)) (node (lf 128105521160329) (lf 94568469331996) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 117661971955796) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040680) (lf 1062968266563715152) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 12013707411) (lf 12013707411)) (node (lf 7583834157) (lf 98966650126366) (lf 7583834157) (lf 7583834157)) (node (lf 64327135043605) (lf 15973179502) (lf 64327135043605) (lf 64327135043605)) (lf 16040911023)) (node (node (lf 1253401) (lf 1144014369366499382) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 8855220876281263800364) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764505) (lf 8560262102494514708488) (lf 119311441764505) (lf 119311441764505)) (lf 17181868268)) (node (node (lf 1466531) (lf 6641602569237720039448) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 12348686392) (lf 942183) (lf 942183)) (lf 3440927))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 8855211858086892765208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7822284277342989189172) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 134152767569976) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 7822203199355556839452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404873)) (node (node (lf 1220629) (lf 900809546275553310) (lf 1220629) (lf 1220629)) (node (lf 925761) (lf 7822284265248361283614) (lf 925761) (lf 925761)) (node (lf 102762974726246480931749908) (lf 17181139072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7584211053)) (node (node (lf 48929945346057) (lf 1008911876090257472) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542185) (lf 8855247897879028072492) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622493337) (lf 7231790286609372577804) (lf 123709622493337) (lf 123709622493337)) (lf 2089087))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 9371765728147973521432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 9372026952319524274228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 15570108496) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 7315234829) (lf 7896071240443822080028) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125705) (lf 828747552714588168) (lf 119310502125705) (lf 119310502125705)) (lf 16040943787)) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 9372026940224896368670) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 101165472284728) (lf 1761367) (lf 1761367)) (lf 16577896691)) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 109962706092076) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 108861181181966) (lf 1728667) (lf 1728667)) (lf 70926084087873))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 8855446045267516456984) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 9372026953419035902006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 7969885242734605287460) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 9371909845535072895004) (lf 7449468967) (lf 7449468967)) (node (lf 15839297676) (lf 747682759824424974) (lf 15839297676) (lf 15839297676)) (lf 1974509)) (node (node (lf 30238650343447) (lf 864786796906020910) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 7896026211044618059816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 76974940848136) (lf 135804250415255) (lf 135804250415255)) (lf 16443547829)) (node (node (lf 10478020865789331144716) (lf 1144046259834699888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 135249863294996) (lf 1827031) (lf 1827031)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 7046766601) (lf 7379454319987958022172) (lf 7046766601) (lf 7046766601)) (node (lf 127008023060679) (lf 131954281152576) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1153029265336959044) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940877) (lf 774708756574732316) (lf 5435940877) (lf 5435940877)) (node (lf 4362461229) (lf 7895981169550786134046) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 13154607172) (lf 14430150867) (lf 14430150867)) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 8855401018067335692328) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 7305739390291907379208) (lf 48934106603545) (lf 48934106603545)) (lf 135805189939383)) (node (node (lf 999886538786652302) (lf 9371648634557661675544) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 7896161322331974303790) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976316444752) (lf 135250937036836) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 7379481339386699038744) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 13153992772) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 95667980976156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 139652339056726) (lf 57730333745221) (lf 57730333745221)) (lf 128108474212521)) (node (node (lf 46732801155093) (lf 1008893184392585246) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 9371810767442782191646) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (lf 62129722695761)) (node (node (lf 48932092846101) (lf 12885450816) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511025036863824265240) (lf 7822239236948668891180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8265118743802991411352) (lf 107761535320076) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 115457138711704186097745982))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 8855301930079440338968) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 8265006136212335362102) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 127557845188696) (lf 7852630117) (lf 7852630117))) (node (node (lf 765696608578928779) (lf 3252619) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 103915460010125) (lf 9371810766343270563868) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 1044920334828765192) (lf 128106595131529) (lf 128106595131529)) (lf 13429734148749317144620)) (node (node (lf 117110136316053) (lf 878307491996762156) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 7822194198753371848744) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 972885282054144068) (lf 65426781003799) (lf 65426781003799)) (lf 16577880243)) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 9371900847131911159852) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701)) (lf 141304358904033))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 139648178307096) (lf 7046766631) (lf 7046766631)) (node (lf 15369674949) (lf 109964048269376) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 972868784883367974) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 810737553325326360) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845455) (lf 1044920335231418382) (lf 16040845455) (lf 16040845455)) (lf 15906676909)) (node (node (lf 84023517546404981246148614) (lf 1008901984982138926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 7896071247040891846696) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 90169080578056) (lf 135804653068487) (lf 135804653068487)) (lf 69826975260759)) (node (node (lf 85837127663780156267462668) (lf 6198808653873847435288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 855787295240175770) (lf 7822239238048180518958) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826975) (lf 108861718052886) (lf 1826975) (lf 1826975)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 3342681) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 92369446043676) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 116561655005256) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 9445705851019532632132) (lf 16040911015) (lf 16040911015))) (node (node (lf 106505) (lf 864776894858919964) (lf 106505) (lf 106505)) (node (lf 532527) (lf 7084333437505344225310) (lf 532527) (lf 532527)) (node (lf 14430134419) (lf 13288562758) (lf 14430134419) (lf 14430134419)) (lf 140203907735727)) (node (node (lf 118209782145159) (lf 864791188308672547) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 9371954888128416448552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7969876220142187741192) (lf 53332287332425) (lf 53332287332425)) (lf 1112522164304265398)) (node (node (lf 303139) (lf 9371657641756916432920) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 8855401021365870575662) (lf 1548461) (lf 1548461)) (node (lf 17181712606) (lf 118758396592166) (lf 17181712606) (lf 17181712606)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 95667712540696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 8265096207105371308084) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 135253084520516) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3244397) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 1269883) (lf 48933703852041) (lf 48933703852041)) (lf 1049465172316979368)) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 1071946881670430756) (lf 119311307415701) (lf 119311307415701)) (lf 111225898279995991999184976)) (node (node (lf 10330573028832560988168) (lf 13423108168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 9371765739143089799212) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627771322520) (lf 127552744914956) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1153061708850118846))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 8855337958876459368472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 8855392018564662329398) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 135254426697816) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 9371846795140289593372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 698136016963354636) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175177963)) (node (node (lf 117110136283269) (lf 1080958479508570156) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 94569274638376) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 108862053679174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1675403390463279156)) (node (node (lf 972878684850651272) (lf 15033172035) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007679) (lf 9371909854331165917228) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 82473304375316) (lf 6510338079) (lf 6510338079)) (lf 17248952513))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 3825541157) (lf 7084261378811794538524) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 8560181064089500958776) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222795) (lf 878307490654584856) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 7822176178857304195102) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973728398) (lf 10403102742) (lf 15973728398) (lf 15973728398)) (lf 69826572574827)) (node (node (lf 87421443301511) (lf 11678277678) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 9371810772940340330536) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 108860778528776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13798700558169410289718)) (node (node (lf 103364630364300) (lf 6715317487938654404632) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 70925010313305) (lf 7231952421693516349462) (lf 70925010313305) (lf 70925010313305)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3490139) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 7822194192156302082076) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 9372026963314640552008) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 8707836089169320017990) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 368681) (lf 7084360459103108497438) (lf 368681) (lf 368681)) (node (lf 64327403610181) (lf 14496522328) (lf 64327403610181) (lf 64327403610181)) (lf 16040943791)) (node (node (lf 7896026202252887867526) (lf 12215148598) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7084333445201925619756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 8560181037701221892104) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17248985325)) (node (node (lf 1351843) (lf 8855193843688383250456) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 135251071254566) (lf 942181) (lf 942181)) (lf 3522845)))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 8657575993) (lf 9371909858729212428340) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 127556637229126) (lf 1990851) (lf 1990851))) (node (node (lf 900812294652502148) (lf 3285391) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3020251173) (lf 7896026204447548293148) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125765) (lf 10402988040) (lf 119310502125765) (lf 119310502125765)) (lf 7449976939)) (node (node (lf 99516339626131) (lf 774711505823563816) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 9371909846634584522782) (lf 31339638579221) (lf 31339638579221)) (node (lf 972894631594852500) (lf 891803996086911014) (lf 972894631594852500) (lf 972894631594852500)) (lf 141303419347177)) (node (node (lf 119307280507029) (lf 963886874261880899) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703145) (lf 8855301941074556616748) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 81373390077966) (lf 761883) (lf 761883)) (lf 2105473))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 116558433779736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910847266882) (lf 9371909859828724056118) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241477) (lf 135255903092846) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 116558702215196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906414733) (lf 85221547048972) (lf 15906414733) (lf 15906414733)) (lf 15906726061)) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 8264952085320225423400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 130852286480464) (lf 122610110881991) (lf 122610110881991)) (lf 16443662549)) (node (node (lf 1302683) (lf 16107462768) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 9932767252) (lf 15101321431) (lf 15101321431)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 8264852999531353325596) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 7969885260326791331908) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745353871) (lf 13087473688) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664260750) (lf 6420241643651337650206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965257) (lf 11141341222) (lf 7583965257) (lf 7583965257)) (lf 13503521126143666995246)) (node (node (lf 118207768879239) (lf 819754099167117364) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 109962437656616) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 135249057988616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805995245751)) (node (node (lf 10551960982613777399830) (lf 7895909108658213191704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 11006509092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277077))) (node (node (node (lf 2751668233) (lf 3408225) (lf 2751668233) (lf 2751668233)) (node (lf 828755251310133384) (lf 9371720694350722990108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 9371909876321398472788) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 1071975465952673872) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 783715955963707422) (lf 14161191059) (lf 14161191059)) (node (lf 925741) (lf 9371756724247253647390) (lf 925741) (lf 925741)) (node (lf 102762974726248130400632900) (lf 16375832692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114718383)) (node (node (lf 13745439023113) (lf 900825483422752832) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 95669054717996) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509769) (lf 8707836055084459556872) (lf 123709622509769) (lf 123709622509769)) (lf 140753864851644)) (node (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 7379517383576880857140) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 118759604551736) (lf 843843) (lf 843843)) (lf 3490079))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 94568200896536) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 135252279214136) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279962452104) (lf 7895990175650529263644) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852101) (lf 123159664394326) (lf 48933703852101) (lf 48933703852101)) (lf 132506789404841)) (node (node (lf 29139004465171) (lf 963859941058854942) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 17180917883) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7584211049)) (node (node (lf 48932092846103) (lf 1080969474624847936) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311307448473) (lf 90169349013516) (lf 119311307448473) (lf 119311307448473)) (lf 70927023792239))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 7822284261949826400280) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 139650057355316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 15972810832) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3228021) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 882790748243132424) (lf 128106595147913) (lf 128106595147913)) (lf 130857723322538)) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (lf 16443662547)) (node (node (lf 119307280490633) (lf 1144030862041055299) (lf 119307280490633) (lf 119307280490633)) (node (lf 833265998702641304) (lf 7896161321232462676012) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14899888282) (lf 9530114062) (lf 14899888282) (lf 14899888282)) (lf 17249067249))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295834821) (lf 139650191573046) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 8560262117887677497380) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 123155772080156) (lf 7449468943) (lf 7449468943)) (node (lf 16040845511) (lf 882790748645785614) (lf 16040845511) (lf 16040845511)) (lf 16175177901)) (node (node (lf 47830836387863) (lf 864786790463569966) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 8264961092519480180776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 78074452492296) (lf 135804116164807) (lf 135804116164807)) (lf 16443416757)) (node (node (lf 10478164980977407000588) (lf 17046986878) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 98967723868206) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 140747421515796) (lf 17114587351) (lf 17114587351)) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 7822176177757792567324) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 139650862661696) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 8560262135479863541828) (lf 15638257831) (lf 15638257831))) (node (node (lf 122889) (lf 810733699330375708) (lf 122889) (lf 122889)) (node (lf 385069) (lf 8264916051025648255006) (lf 385069) (lf 385069)) (node (lf 16309199059) (lf 13154345028) (lf 16309199059) (lf 16309199059)) (lf 16175194343)) (node (node (lf 100615985488007) (lf 12080144436) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 117659019165736) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 8560117987306438590472) (lf 53332287348809) (lf 53332287348809)) (lf 1144050111280365782)) (node (node (lf 999903581552459926) (lf 7084261376612771282968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 8855392014166615818286) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 140748495257636) (lf 141302345490649) (lf 141302345490649)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 7822203197156533583896) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 118760409858116) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111941) (lf 3260777) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745468587) (lf 9371729701549977747484) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 131956428636256) (lf 48933166948361) (lf 48933166948361)) (lf 132506789159081)) (node (node (lf 29139004465157) (lf 1080953531370700830) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (lf 7584194665)) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511056563710483300376) (lf 8264961094718503436332) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1008925627905638552) (lf 108861046964236) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 115457101795695841518534718))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 129756868477016) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 7822320292945868685340) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 1071941932593037320) (lf 128107668906121) (lf 128107668906121)) (lf 1639371844329750572)) (node (node (lf 99516339626117) (lf 900814488306475052) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 7895981175048344272936) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 972885279906660420) (lf 65426780905495) (lf 65426780905495)) (lf 16309182643)) (node (node (lf 972861642219094152) (lf 1144031966183538774) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 8265105209906579554348) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 134149948997646) (lf 1826911) (lf 1826911)) (lf 141304358904001))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 6198817663272125448220) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295801989) (lf 9371846814931498893376) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 7305793459875714990136) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 878300893584719896) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 6346436652957855711262) (lf 131403384971407) (lf 131403384971407)) (node (lf 15973728454) (lf 1071941932995690510) (lf 15973728454) (lf 15973728454)) (lf 15906676909)) (node (node (lf 87421443301523) (lf 1008913530592428078) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 8265006128515753967656) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068439) (lf 91268592222216) (lf 135804653068439) (lf 135804653068439)) (lf 69826975162455)) (node (node (lf 103914386137229) (lf 6346382606463792283672) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 10066984982) (lf 17114587295) (lf 17114587295)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 6420241642551826022428) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 972886377069412422) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435924489) (lf 954870333855924252) (lf 5435924489) (lf 5435924489)) (node (lf 7583834159) (lf 7895990176750040891422) (lf 7583834159) (lf 7583834159)) (node (lf 16309182611) (lf 1269840) (lf 16309182611) (lf 16309182611)) (lf 16175194287)) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 131952670539816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 8560172030501967134728) (lf 53332287332377) (lf 53332287332377)) (lf 1144050110474928310)) (node (node (lf 319523) (lf 6715371531134182948888) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 117659421818926) (lf 1548445) (lf 1548445)) (node (lf 17181712600) (lf 127554489745446) (lf 17181712600) (lf 17181712600)) (lf 3391773)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7084360455804573614104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 8855392017465150701620) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 140750642741316) (lf 1990891) (lf 1990891))) (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15772016811) (lf 9371756723147742019612) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110232232)) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 9371900839435329765406) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 1107975678689460260) (lf 134704738771093) (lf 134704738771093)) (lf 132507192107241)) (node (node (lf 10330573028832560971784) (lf 13422362691) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 7822284272944942678060) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 134149814779916) (lf 778333) (lf 778333)) (lf 1153061708849987774))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 109961363914776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 140751984918616) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3219847) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 7896161312436369653788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 10403020812) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057873069)) (node (node (lf 6641530511650192507012) (lf 11543085091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 7084333443002902364200) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 972886381565771846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1675403390463148084)) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 8855446056262632734764) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (lf 17248821441))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 2751766537) (lf 7379409283991684235292) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504451858498) (lf 9371900858127027437632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 972878680488017976) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 1080971123154092056) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780147877691534) (lf 8264898036627138740254) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783495310) (lf 738675561106538518) (lf 130856783495310) (lf 130856783495310)) (lf 69826572574767)) (node (node (lf 100615985504407) (lf 11677491246) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 7896107275837910876200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 9127460872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 113039213249465437307715638)) (node (node (lf 846763051944411276) (lf 7084252369413516525592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 70925010313297) (lf 9445705825730765193238) (lf 70925010313297) (lf 70925010313297)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3539291) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 7895981168451274506268) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9445705852119044259910) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422740499) (lf 13087506460) (lf 3422740499) (lf 3422740499)) (node (lf 7583670313) (lf 7379508364282998194206) (lf 7583670313) (lf 7583670313)) (node (lf 48933972254741) (lf 15570526312) (lf 48933972254741) (lf 48933972254741)) (lf 17114718439)) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 7822203208151649861676) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 972852292208951304) (lf 123709622509781) (lf 123709622509781)) (lf 17248985277)) (node (node (lf 1368227) (lf 92369177608216) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 131953073193006) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 140748629475366) (lf 827459) (lf 827459)) (lf 3359007)))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 7896026202248525037592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11806492703664705601592) (lf 123157382692916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 135253218738246) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 100066027552796) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 9127813128) (lf 128106595147973) (lf 128106595147973)) (lf 7449960523)) (node (node (lf 117108525670547) (lf 11275624488) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 123155906297886) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 91269867634726) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 132507124990184)) (node (node (lf 101715094462601) (lf 1080980466318344259) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 105564659515436) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 90169483231246) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023743073))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8855401009271242670104) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 123157516910646) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241445) (lf 135256305746036) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 1933508) (lf 1044920335097200652) (lf 1933508) (lf 1933508)) (lf 16175177957)) (node (node (lf 7822230220957683957892) (lf 1144008874291871788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 8855247895680004816936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 135250333057104) (lf 122610110881943) (lf 122610110881943)) (lf 16443662517)) (node (node (lf 1269907) (lf 16107044931) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9372026947921477763116) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 118757188632596) (lf 1843423) (lf 1843423)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 8855148809891132719132) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052551) (lf 9371909865326282195008) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 9445624786226239815748) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 1143997876692082712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 6641602572536254922782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096337) (lf 12349300792) (lf 7584096337) (lf 7584096337)) (lf 140203907735787)) (node (node (lf 118209782161559) (lf 864790095440904244) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 8855392010868080934952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 140746616209416) (lf 1777753) (lf 1777753)) (lf 140204310323415)) (node (node (lf 10551960982613777399822) (lf 8264843990133075312664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 7822320302841473335342) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695256) (lf 118758262374436) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162391))) (node (node (node (lf 4899151881) (lf 3440993) (lf 4899151881) (lf 4899151881)) (node (lf 1044936279962468516) (lf 6715398554930970476572) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 123159530176596) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 1108004263508508752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 810737553727979550) (lf 12013723795) (lf 12013723795)) (node (lf 532521) (lf 8264961087021922041886) (lf 532521) (lf 532521)) (node (lf 102762089264516544363790356) (lf 16510050422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372026984762366017710)) (node (node (lf 31337759301653) (lf 954868679756505152) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 9371729710346070769708) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509721) (lf 8781623031379431981064) (lf 123709622509721) (lf 123709622509721)) (lf 17181868220)) (node (node (lf 29140078370853) (lf 7084324427007554584600) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 8264961099116549947444) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 127555697705016) (lf 876611) (lf 876611)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p28720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ea3e2c7c510813ff6332849f0cbb18f434a434f8cba0d3a7fdc36104753fe6217802f08853fce21b8ff29fef1fbc3fc4f71852e0f3241fcf71107d3fce0258ff29feb07bc32f82229e3b199c78e4ff38952114a7f8c7d91fdf20c44258f868cb710c432d852708b93fb620c85cf1e553fae28a81389fd33b8c4234f659eca204a7f3c517066e04f27f2c6690f223e4c29fc6170dfd14ee29f853b0b4d3f8e33f8fe19eb2222a7efc2c504413f76217863309ea110a7b2c8311096116a2adc43909423d922acc5590b42156a7edc4e50aad3f6639286470c453f5e2ca845f0b1d3f5632385131ecd3a9e21b8ea69fa73ec402b88911fa3020c3ebc8790fad3f3e0d0806701310dce337806b08dd0dc61b883c106e53f3631d86949e8707b47a145438a8611ba7e5c00d001205ba7e4c00902e13f1e0f7824f04423dec04147e3913a1f8a1a3c27b095e026a1a1c34707760d0a7e2c1b90ee216cc202878b1d2e07727e1c5c508be154a2dec5bd0bd53b8603b8ee09f8305642e485569f7f16fc2f64ee78b961bac3c94177882e3b9a0b9c177002a05ca7decfbd1f7e378412d8dfe9f7f097c1338dda9f7b356c6a8825d1a993eee0fa804504253ee650e838b181536d66da8dbf1bfa05fc6e84db59f7236e40c38db49f7306340c08dca9f6f03e409b4fb58b0617aa755c01b01723aaa7d9c7b30bd93ec6328867e9f5f192c10d4fad8a1e169a7d5c0a7018907a61df83b90b8607a27d4c0d300493e9e207836a9f4b03e40b84fa38c0a181c37f47bf8ca6018c33f87bf11153e8607c813c9f3f04cc1a04f9d814e037a3b7c5c50b4d1dae3b586110edd3ae60de8eb90b4d3e6e08f8e869f33102477741e78b9a079a7cbc3571f2b2304411c8b310453e4e33487910ed13ba620a8ee883ab06ec0ea4f918b8617aa7c7c4e70e61229645b88a49f1b07e41488024869f0d3c1114f8b8812108a3dfc7bf108a116a7c4c0170c453e1e32f845b8862116a7c2c43100c611727c1c807115322744544f81861a0f327bfc04b02713df60fb866d0c453dee75287d29ef316fc2684f7784de19b403482389eeb019479f4f738a123d9a401c8031ee322dc3ea4f6f8cfa08847b6cea511153dae14782d690b722cc42d4f698dfa037c2684f67886e12ac7b2c04108a53d8e311872b0b4d3d8625486909ebf19843494f5d90fa177a7adc3d5083d110621784409b0b00c401c8d8488af10c422b4f59916a21127abcf571bde09046f04f5784b209346ec420383da080a7aac06701293d4e0328f5180d613427a7c4df0e293d3633086909e9707dc3368623003208ea7a4c42f0c5212242204f478b7e17aa7a2c7270b4d3d0e18f862b006a08127a0c629091a19fa412c1ef00be0d34110838d871a203445a88249e7f0a3c05580de9e7b3cf407880e31b4d3cf66c080eb1b213cee3a3877e9e7303e409c4f378b9e10643cc4ea988223aa279ac44709813cce2e387630f2d3cc60dc83fd028a0772797c7430e7a188a796c883110a20da795c1bd03cd3ca620687989e4f14d4792c7cb0ff510b62e586f10f320f0c35341418efe1e0439286410c4504ee09d800d028110ae0fa803f0c920cd413a8218813b10b41dc842a81370274004809a9e4717843c68f21917621ea3f4c8b30fd13c7e20b879a9e3b07dc1af827104753c6e31582029e33104c3ca4f178a2e163a78ac54108dd3c4e28685a69e2302ac16580de9e1f0c541e64f0d861a0db2785c04b02793c2645a888a904f22744134f07886e07d402680249e0b13942d348ab9e0a19fa3e2c7c51155333e66785a69e0b3c044464f0390f22102780c8b71005202e024833b02791f263e4880a815b0704056486b913a21aa779c20900491f463ff85e10fa2221a3fbcef30fed3bfe36982dc9dfb21ec2f04efb8ce208ea11ec1f704793be607f816e9def03e40b74ef581ba0b72779c8bd10f53bc6098811f004904ae08d812b00493bbe14782dc9ddb132c70c4eeb87463b32774c5cd037a03740f44ee78b961bf43cc4ee583ee19cc11e4edf87c610a2456c1bb1dbd1f7644e87dc912b22b444a4ee3916e20fa770c6730475217e45e885e90cb1fbc43e4863910a21923e5c7cb10c53b560dd8ed49dbf0f840ea4edd908221e44044edb87be3b0276cc81f11661fc276bc83f116e223276ac3ef03a93b4e14782d89da3198c3484ecf851e1b3c10582b48d3318143b446978d2e181434c48a1826a113c29147cd8f9a2282766c3df08453b2e1d184229d930e7c7494ec786ea0b861e382e09d8b02fc0ea4ec383f207ec1e64ec1851e0ae275fc3ed0da21e0a75ec8350fdf22e43f74ebb840e0f941594eb98202079a40ec8351172207275bc43b0b4d3ad6060820f05753ace1958eae9d630c34757c28f07ca0f32756c3e7024a3a1a755c1d503a20f9c09e4ea9837a055c0f34ea78c8e114a752c8b5101920e63e888389d470e6c042815b03653a8607c80249d3f06f40f44e9d89ca147a74dc8331d3322f43fb4e97918a1ff644287fc917722f445d4e95873a3a4e1ee84229d230f9415a4e8f917622f44194e8d8376030c745c3eb03a91f3e3e787f29d13185c30383ef1d0e074c3c181250e91074e0dd812703a53a1e0dd81d29d0b06dc2d583d5039117960dc85b507ee07722f1c0910369165e2f285970bc53a0e35383cb0b4d) (ReplayFast.packedGroup 6 0x1176294847b08b940fe330903ea12718dc1018edd08854246333863f211f210411c821905a6085a846c3df08460f0c15c508b8c96085a844d0250a5221a2843c067033e024a7a1c03f042522ae7a1862b115542162e284d4a10701ac25380968fbb1f744035081808212b404b4b4586ee0dc41a68b44a0ff0f9c743507d807218ac83dc67d111a3b8c22048458072110c10284f310893f1e3298fc6a0f317443dd50778cbe018c16288b2a0eb1b2438f507385aa19b411e48af85aa22ba7e9cfd320994096030902493e3098c4f850718732108a830c2ab0d464182837c407084941b62ef882f10f941ae1318680a0d30c3419e5067862a3e3a832c2970c45418e16e83c7052a009408185a109a93b5e76b86809fd3168c26843679fd20d9a830c0a90531417e2058428a0bb29242b48c88a0b7198431c87170d2510fe4238ee3006e10fa82cc2d30751415e3f78e84a0ab189c33c50538c4a1c3433c4fc79e361c4c7e350519116413e7ac8f769fc7194422d86291fc504860908102a09b00cc7a4504b8c66110a824c2c30441411e3318694a08b0f8474350438822078a7f7c34d1fdd41063778696a07f1c6c34846838d06367a81ac273204301a404b501f8cc6404a341c0eb1bb91a0634185f10d01404628c8ea6a01331bc0a58c329feb01ac4424d0f9a1e169a763c40f1d8d3f9e1e383749fb317340f24fd39dae39127e3cf6d1c893d862df85929e37016c161865304413916314867c9c8719ac2374e418b7e135221fc4f7087d22e602e88b8916722cc7bb48bd8b42134245ccf770cbe0b0c45948b78f72027245ac5c31d3d22ce4258813044122be33682389147228c72284731c85228e243847b1c8122762e684191d3d2226339846e910b1994237488383024022080ceb7020121b60c0886c90f301547e34877890a3f4a406c653101921d6334903490e706a47f3487189024082152c705054921be21b8fd89077018c80841ed83da3c6a222c63d1ec107260db81c883bf06e40ef420183da0802102c1ed0409072e0db81ca839b06dc0e641c5836e07120e3c1b7038d10f6217843c887f10bc21f4225885e11120eec1b903b9076e0dc81da83df07bc112445d88621172110c1ef0441087e0f7821e8f1f1dc43c7478b8ee21e2a3c4c7710f111e363b8878c8fff20ec3ff47f590761fd23f5c83b0fd5213e442884e9063221444147c790621f1a3ecc8310fb1206643c88188f8721e43e1484990f221223f2c8790fc92136451884c903f22cc40f482f917220ba40ac8b91029214645e885090ab2274457482b916e20aa185c8b706151f0645b87c08f7b22d43de46039112180a2cfc8770b3d214e439859e90a321bc2cf484f90ea167a417c8710b3d12ee42a84ba905b214425d482b909e12ea40cc85309750ede41783b6902f20b41db481590560eda185c81906150a3640b828c8f83205414640078f82001a3dec7bd000d1f0e3e180068f8f1f1c003436780ba0d9a2dec5770b790d1e0d583469f5f018c7fa437388720dca7c3c1f51f5d3dde0318f869b0b00d46c24f4384ba3d0a766c4091d993c460378f109d1706ec7454103837e040a14cc1f9053108e60fb823883a306ec0e841d78376075a10dc1f5043508660fa8218842b07d410a421783ea085a11ac1f7046911be21c846e863307ec18c44f1887613c2109c1f5042507960de81e483d706f40f541e3837a078a1b4c07306d13dbe2e5901e8aa319bc2a84f1d80e63c72799c4131e653b9603b8ee49df70f1c1e1836c857b053c01242238ca607bc77d8222856f0adc1de82bc9e131bbc38f4eb1826e006c062480d849a3dba3f9c651101a3c247d842d3881e3ac2166c7f3076e2214417423b84de01a40fb8f770cda0b34169823a908b0c6c09e48139062204a406c1ef08622034422822308ba0d242928174847708ec81ec35b079940b6334902c9edf07bc16287071edd22c67b6867c8fcf22c43f34efb9eda19fa1b4c1f706d23bea1b0c5c50aad08de0fb83610ce208da81dc5cd099d3fee0fb8ffaa07313f481bc87d10b322e442c502588624092080cf450b4e040427850358a7e1d9a221c42f088540ce313867ea06307bc111502f87d20f32816c7910ecd40ae328845aa05300ac0c58082a04f035401250258a5211727efc1ef1fbd408e314864f0e0e19f2810c6271f613fee3388ffaa03f1bf478f501b834a406a78ac54d1e29150e03a8542899313242d34551887201d42a8846e9e4716cc79150058ada28f2449c8b711250a96152862f2009227e32f806303de0b1444f501d834e406e01e8098913f1a7411086dd102620c444f4ff38c7a3fca80cc7ad202f17042f64ff38a2a3fca414c8bd10520eda2f4c5bf0bd140560618138a0271c943b3445988621162808c34d1fe9403e01e809490d3211445a88690ae93fbe0318fef1fe93b860fb8ee0a01b066404c4fef9fde204a436c0f509ee05342ba87e7106221b2229c43708a5402e33186929ecb197c0318f648cbb199c13984ad0cb9402601b84f701ea110c0a6883d0fbf22d43ef500786a21d527f8cff101050d3e0f7834ea00b1a7435650038e5a1da2800c72d0799079e0f38f9c8a87199421c84a30a853ffe309861500493c562a385a68caf10e433184a31e290d9e32b845a86c70d8c1b383cc916320c4458484183ee)) (q (ReplayFast.packedGroup 6 0x349c69884811a5934e66a18d38a41b182c30680249a8711d46a151f19dba110284fd0d50c56427a8f0c47d0912349a65cd1e1197207dc8f851df807e477a905c71d0d2532ee66d825519bd32e61e583c5038206f465d8cb905b2037a65cccbb1972482a67dccdd058a33ea905c4cb19d532ee67780f1197547c62608cbf837e070421b8041004932ee67780eb196932e68f88cef23c2130c07884550b4632ec65c84c1241632fc2568f4d099d482e120847d21c74144871520983ea00fc012520787960f140e081bd01be132c16c5205874209f27a6c6390e2e3d32901c23f0b46480682d84cea3ff09c482d51fda3fa34b42458d3aa3fb123c24a8d28a08f411c2ab51fb878a0f2432b854306dd196e27b865aa3f3339423c8ceaa317168c26b4d0b84ae09846854ccf8092462a653cca70922333a653cca90912329a8f0d1e1193947de2bd846ea3eb0b5468451f386be0a1a8f8c1bf03823c1c26051ef8b46133a86ac25921a947b63508f7ca3d7083c15951e9849e063c0414fff837e07047ff51e78b46198433284cea3cb18e438b86908e071c0c33d51e3912e3c0c22051e181e603b465e4d238b6a468a11cc6670471333e24b8d28998b331416382c31a4533162d185a5198a0b1466751df837e070410b81f50c1600928eec3f7083d476e8ed824104ae328a8edcd090496328279dc14703b521a61f48f3a8cb7149c434865aa3b3089c1cd8284a3af190c320851aa3ab07e40fb82d6a3a716ac88451d19daa010c8b9416982c605a401251cf8d8a473622384bea39716cc3b881b70b5620ba8e4c5590aba13942ca518b8676462a8e3c29505b9471621b84bea3871afc35a8622a3831cfc3a28622a37f10442e4816b1e5546f630886050e9146ee2d5919883cb17240ac81e4a37317240ac8f2aa36f10440b381e2a36b1b1426251b3a34e12fa8d8c3ef0d8a1e0c78984bea35f16ac8cc88650bbd46b62d5919910ca17828d5c7f70b2d46a634284650961469e323901108a6469605f81d6a347077c8d0c7f70bbd467e45d8e99080a45940ef86d3018e135a8cec5c509ad466e27285c508be15e47e185551f8b1d2c0a18fc4a3330f6c05981caa32f16cc2da8b0ca32b102c20c87baa327089c16d5191a19a13428c7c3ef0efd463627185650a01462e324821aa3130e6c116827c85bf171423584d685b70b7c1e182daa30f1b1425f5185844e0dc28c1cf4509e145de3d686ed22ed459e3b19166a303049c28e517f844e45f677d82d8a2f71e747df517982ba06ca8bbc4170f3145d62e087a90bd945ce1f78e86a2e313b4081516f88123b2a8b6c3e30f0145ae1ee839f084d45a636b9164a2cf057c1b75165880a16ec3c65163881a1eac21351618c8a085a8afc4091d9114fe308853ea2bb08a411883a6a2b703f48acc72b09e13bde1af80731ded405e3db8fbe8f631ec480b4eff818e3bfa8abc5cb1e5145561f08426a2a71ed404e5151842a453e32486450f0545361f78780a2970fbc0e95149820a13fa8a3c46d09a545163d98fbea28708c47d351418eb61d8435bc6c30d6e188a89fc3f90f1541c6203907090c7218c29a513d872e108a894c3ed225144ee36b878ca2730c341a051378da2130a89ac64308a544ce116836a9f2b3e543c54e8b9d163a1c02180b7022e0092898c06f05b944be45d878ca25b1bbc16c512b89d2040a42ec7f510b944a63d99112a24f191410c5125874602140d95123840e44843ba82b4a243081c19f511f87be440288ec4e50aa9446e2bf8f46a23304b41a0511780de009288ac085050d444e3638780a223170c754510f880a1e2c74b81dea21b3d143a4510b8ea23222884c1090391441e272851aa20b04cc7435103909e2312880c4090851142e28585a6a1ff1d443c541cd8226073287ec3a30139218e43188c4a1f7192410a50f9880e0e4474950f78092084a87ac1430e960dba879c22705ad43c631f8214a1df101c1cc8426a16718dc85950ed83323e927eec2551fb943ae31f90e9807e085a873cff5094e057c04c4ff5894e3fd27eec039218e3b747ee4ea180da3a82872c65f044140be3a4830d205d41ce0379072a1c7194c31587130cf943862e08796a09713ec82548af80de22ba33fc6530cfd425e015848f212d437e0228216a19f192c86750cb8092432a422c637108943762e48e9e8e531ca418c50db8c96013484750d98092192419d8218a1af218429850d58c5642ca869c6a50531434630b86070e91433e0268452a19b14f429c85a68fbb1f74102426d809a09b2808c04b2021424631a90b284db09b48484fdf8cb23f7a865c2770c7e0cce1998218a18f0c8486350c98c761a42863c6350409431631b8440a1870c341b747dd8fba0452860c0f91e5542fe31e84a90d2942f633290bb89461a52198c67304710ab619882aca17301a404c50b78e2611f433e50b583423d52859c0310542080a858c037063e08127e7c4af007e09e47e7503180be0d3481850af90b6214a856c649043142ae3028216a1530f9476050a78c7e129c852c6650d293a760968e9ca147054c08150a180ce067c04c504984f200fc03490909edb18fc10b4f41849a41247b68f40a13f3c04446867ca13b13943b7509b807218dc84b831f2133210c3e48204a12f13dc2215095a09e2002849c259091a424a156c2ad0425) (ReplayFast.packedGroup 6 0x11c44218cb9018a32ac25e829b0fbe07dc012843909461f4a3efccad038206ec4218cb9018a0a6c67c84bd195617c4238865b037a1f7c7ce9207057e2d8c11b8bca8fbf210c65c8cad19f232ac2f88471097a07040dd80c50536196c3e9c7df046e1f4a421c5f108e232b467c806b00d2019469c8cab097a22cc34145f19a7232b42f88cf9195612f44218fff00d601a40328683116634b4330918a916707040dd80c50536196c11b8ca6908733e465684bd195617c44218f53012e025445984392412481c13f819f19ee33746608cd519e63394329805f1e8122ce67c81c10376031414d8cab0be2196c6968ca51a2634c411bc637046d210e6568cf9038206ec06286cf195d1f2631b8039116517c667c884308721f24656806b094a48249068fff197232d42f886911963025404b81ab04fd32be2f886909087014464e884319f232b47f48cb9097a32bc65c865b19f232ac6524cafa3c234d423b8d289087210c67b44a38b46128c2674cad801200ec65c4cab8376070415880c4994f349c68d88b9198d32960dd81c1018a0a6c2d185a5037a329431482371a1e377432890b711161f4c7ce904f23ea133a652c5a3037a349c6948d0d0ca21c4c315867d11161f7c8278f9d1a360b542674bcb9a4e0f2468d4b638b4616946878d090793018c1e44237807208da459d04b06464262421c051108612bc64e484399f23d348f747df9a5203ac66347d39bba03ac66147c980a2327232bc0390c6e080a2f8c1bb03821b2406244a3838206f416a806f01bd01460288d3919f206ec0e086d1018909c600c8f88846f110476e820280f72ff40c48fd11011014603d91ef00a209c4333807b19f2168c11b82d509a109c613880f31a3d09c602a807b19f2014432d827123de198411b82bf079203cc69a43c98cbe22ca138c0091972011c8fc407b801232e4023805119f20f2c1e2866500f6087413886570a86128c8f282d9079233bc2458ce487930f241e2821d06ea33ec67f8cd506aa2f2a138c6650086011c3e4827101e6334a138c04723fa0154013865b04e21f543e98ee31d4a3f7c22080450cb633e42f886370442345415f823684e340a40798d3a846f003c0088639077e1a8438b8623194a1bfa03dccdd00f6014433280091972011402180470cb633e42d183c50b4a1f7c28e80f31a52334c69d884309ee09c48ff82371a421e6469e8d3f1a821e1c5b14bfd8c6e42c2421cd2919a63774692909b1a751f7e0048639077e0f2432b85430946329c19e91fb01e6334c6ee8d3f19b2349418f835117f901ee02880091972011402180471086122c67c86390cb6347c669807b00fe122c23888850a4a47f46ee86570a8618dc69f8cd901ea329c69290b106a220043ef814c994f09c485e4843801232e402387c981e634a2028c07919f234e402884bd194e33da0f6c1f5008a0092028ccf71a7233e40798051005e32aa028c0f300a232b469c805101e607b421c87c92412011c69447c980a203cc0f68843037e07046578f071bba34f468f862b0f9132be90380e7198d210e03888428f93015440641ed81e6014469c8cad0cb633e40f687c9111932b6265884381ce332a3e4cee30f9107b68118d3c80a334e467c91ef00a200bc25e8ce480a3196c67c81bb0382014407980c50f920a6c158884303da37723e4cca11955014667c800900a23b8c65080f3195501460288847205633aa028c1c1037a015c02a80511a3a332416a80de83db1f240f64cab897a34a2652cca519360502652c5a3078a0f242d287310eea1e5a650c6290881326e35087910e321bfa32dccf9047e196c8238ca110da32e46a1806f1935328613282571a25326e823865b04ca039c666465ba3ce196c11f886d197200247b686390d921a4a436c04510d9196e31c865b047e168c1e291db0cce335c6508255194a3c746908cb320b632bc11b8799193642f42674c9b9962326c2d185a50aae32b46554cd78cb6476c11f82571a16199c6908d191e3a335c31c85a3078a169482d82371a2a1e6468b91ef217a155c6568d109a4318e4905423787960f1411b91311ff532b629587871919328e6908ca31959411e32d8c9c9a43411c69082451a25411e129825f1a11328e6518247194132ee0cc809290db191415882168cb721b466e80690cb608fc65c91df197521b632d824919bd196e11f85a30b4a48440bd81a50356067c90a904703ee3fec65f855723e221b44448d2d19aa33ac6798cd119ca33fc030865a90db07dc65f819f035606940df81c108e202347ff8025108210e41a48cd519d633440308ce519e614a443651f18356168c0cf85a51ff6155c7fa9200a08f48440cf81ab047e168c2d2920323e218e425390471fe9480e90191f0a42b08fc032806900d647c42d19214a3bf0ac48ef5215a0b6135a908d211008200ec26052138eea0d12906c1bf03824832908cf5324213fa60328fe8a42308fc0494f538b463d4a907c83f20511f7631a83230fb948260df81c103ee01dc0124cbd837607040628047097d32d60df81c1241132a62dd81de99333a6c20f433180ee0cc264bcc99192e03840728ca8992f325c0748cbc9933326465a80ef199547c667b824d19b9350e12582651a4134e665c8cb701c603b46608065193934de01c863723e242ca696cd2d1a7211dc2468d369a5b))) (q (q (ReplayFast.packedGroup 6 0x3a7a0f3c1bd03ce078a93dc03b012549e67d481e2a4ef198c3cd4f3f9e7e3e7415c527388be49ca93ac03b012949ce2e284cea4e301f41c18d50a4df019404b926d8016037a935c3551bd1486e2dc84051a1a052c90d52698802496a933d26704b6093c6ec52679a9e090c6a6524da49a09441278d5aa49b37bc1338d4e841f0f94033820f012528862e68f2b249a3a7a107c20f1441499601d82b28f1f1d2c3c752639e220f3274bc28f05ae3b4c06386d31d2e32a2930c79d084d497e16e82d70cda49760348840a4b71b5c8b38e979d2e4592899c16722653f1e2db86349deb0a3c77a46c38d863f1a77ac4151de90d5e0a28356a4b3050c795457198e215c463f52458b763cc2510c03d067927ce4f9838b07022d1a4f9ca2106fe27ca911c7630f354456523838b16d5253e4a791fe9deb1bbc77a50c58e961e2a4a7c2ff129e0e845b5494f929e1b44862494f87d2329436382ed07d23afc91082071956493c15a833d248a030405d81f9052604644a791c1004a1a1c88a46b39f523a7a357c6d3244517ce35985f30d5d495e3dd8e08a47b1eec91e47a18f42323a655c6c7195548969128c7ea4ab1e7465252538b8a2222928c74b0da61e3a927c207056d49360a78fa8a28f1bec0129027228d492e14b86a6a4931bc4353524788be12ca922c28f24870fa489152419d6e470291fceb70281151e2e586fd0a8d0836106833ca1ff1d1c87f523d87ca329291dc3e5051e1b1c91cc2b5066a1e0a91bc74b1dcd48d6209920d8dd64832919c7a702ed48c62e584d4a45f1e74916c3e9245148ae37585cb0f320ee4914c6c50f01489e3a38782a44b16b40e55223818e1352910c2ff16d54266032806d035d068e0d18f2a918f4264463521f88be134a90ec78b24373a5c0ee50f58f1643d40ee52198b9a1bbc06e84d4a3d307ec8f452178dda3cda77fd1651dfe32a2777c6fd1ddd459e2dd9166857b055415e521580ca025a908c0c303ad44ae0a7912a9f5303647d4520d8b961e62905c3071051482620081dea04f036c81340d7837e0c3c75740d181ae0342903c12f2349422e06684012115480e2b28c7ea403047409780248a8f151c26751ff85f22ee28fec15703d542c634790b09f3f0f9c7cf51fb82d23caa8fcc2ed060a2fca80ac043202947d61e383bd07964192068c0d1004947c67958eb902e91cc61888730a3df0cfc1a089b38092085a4d8c9b11366188a777c41701ba3bba8f4c30f0049479e4368344a16f1d8485b51e5823a00928f0c2ff05f22cc2395c2d923620b722a3cf1f0b4e19bc39585470ed932f665e84c2a0cb3b0c83283cca3bf0fdc1f98afea3b701147d5518b87ea462a7fdc06f1ff546c60378840a2831bac2e5841322821e6a8c5c3f3179d462620b8eeea3030c441e65167819a077a8b1c6090c0a1db289dc3cd1d860a4c31150f387ca43ca898c07d148d448664c8f30a22f0bfc1768b38846b01a411a510f8f3a05da759c28f07ca014475982b2a21302ac14c5105860a0be45db50ff888e161c29150f3856a0cac1e650c587ca0bb418290c517e6081c7c450ed815e130a875c5cf08321e6a872c13303ad436e37c8622a18b0bfc1828b68a16f1d6c31150b1844e024414250999072107a849c5872301422e2dc81dea0970fac06182b8a08f1bcc3534fff88220f327f4c2930d4d3f8e1f391049fa7052c2dc81dc9fa31b8437386229f8f0f941088f89851e0ad2371c6e30dd2188a791c7711e45346668b8d188be309ac2f84f878376169a7a9c1bb23613d3602a91e89e8300e48494f3b8ca242da793c4891fa53c6e2448fc69e0f11dc7f14eab80163aaa31ac4032275081631a82049def104c8b34ef1810a4622762c5b91e753a2e2dd910e9a870f648844d4187ca448222ec06108b90c2e0f9830a851b07c414647c183e21f02415c433105512ee21984ba903310cc40c482d886620b23c5c5bb0f1534361ff8d0c9a7f00e48624c9b8cd2326a69ec06321c934ee1f191629a7300dc8254d3583363bda698c06721d90ab602282ac9a5b093478d4d2983763b12693c3e103a507ae2e681ea916719144594845865e2112692c43924113486026908a9a3f09e4875488980ee222268ec04d1f0d346e0dd83ef0f061b2c35c85a709d6188a68cc5cf1e6e32cc75486690ed934562028e991176345268bc40b237134562dd878b03ba1d2c0a185569a273a1c0ea80a71de11e2e202878a9a230fa409687470681343e1138fa69a1b16dc87f4d0b8b5a4662684c5bb1d3222ec0ee83510f1507ae20a80dd03d533ee337854708dd33e63d185b30bbd33961f58e8a99bb21ec2ef4cd98b6216ac2ef4cd79e4e0772669c3e703a533362dc814703b9332e2b48596999316d43b8879f0bc23c8c43d86d31d323e6406381de998f1ed476f4cc38bbe3306790878a996b103c8794cb38b9e10643cb4caf82ae10441b54cad8dd63cda655c3c70776081c15a4ca785b20b74053911696c72d8c26a4ca58da21e025e5c6c909852d8e7ce8071099d22ce02282b1043522c632091ec908b03ec39442af8c8a0abc10b48439dc63c0442247df9fea171431e8f050ab51f4e03380f9033205d22f8c0690ce2436a251c14702922c020f6c1bf038207b2102c32304090886458822084470d34111405180a23274656865b19f206fc0dd81c10be2) (ReplayFast.packedGroup 6 0x32922cdc3d9036e206c41088290f9e166c6a1432582120f640db92db064a166c40b52db87b2042496d8d42a653172c31190b70dee1e6a993c0c105651cbe39784ed06314c961f686d125ae3afa984cc61261230fa95fc405257d4c8e18a836c9d2f089c2078e96a643089c2078ed2a55b0fe49565109a21230fa18bc31707993bfe74c88bb1dfd4c7e3698788a63b0df4192531b8d8e1ed48b6513d880e44f298cc2ed17e949561f69254a62f117c25b531587da329255cc10d15714c4e1c390591a854c460fa81f704fd4c3e0de85cd0b4e3adc75f86d109d2143426280c10176058493c4ecb88163b2a986c1491f2d4c2e362877aa6130de460f53078ec63dba982c6c525cd4c0e0a1874b0da63b1a980c40922793b6676c81c4a447104c91152ff880e0e5c21252fd8d8a48fa97dc7a719594be61dc8e9ea5473b0c9514817903e205a97bc2271d8d45f620285bb0812089c1cb92f722fa1ff43ce88c5084a0eec1de836d24a20b628bec40f044e0e5c97b87fd118a1e2c8b2874b0da645f297bc397080a16ec65481dd018e050c979d2f319694bd616c839b25e70f1c6874eb180863ac2978c3131a1d02ae16780aa9f2f0ffc3a88f971a191f1e083810f0f8d4bbe14e83b6a5db08c416b52eb8c7e0862974ce99117643d41e38efea5cf1bbc39052e587b216b408981c8a5c70fcc20f4eff880a3bfa970c03d026d3f4e1fe8fd2a5bf0a2415c52dd8fde072296dc7f1103e0c9296cc00d002a024a96bc2b9056a42b602290aca5ab0114021833ca42f1e9c90b52d3987e3244884c751190d1cee1f49220841f1cec1078b69a3fe318239dd1091d26083c39d839d16d13a4e2048cc68e77442439bc4091d2517d639d85f50e6d436e37990daa5a3019425a52cf801204e28f7c3e923de1e0a966c4e70b4d4b2e00f801101894b262dd840503b9489e1f49226a58f031c9474d09880a3422654c40519514b16954803f06794b0e03f8d588ae315c452352c19f963d5295fc41f1d36491295ec6ef09a94aee2e780dd0dfa135295cc295017202b295bc6d3018e0b6a307c6170c1e1db295ac57909ca4ace223851ca5630bd45a752af8ce21db2956c8c70f194aae0fc81f705b1450e118914300da0b6a5dbd027176d4aa619e9287042d4a9e37a86fb0c45471e2728579088e146a0b3c8bb02ce0d4e369916482cf1dc41fe81b91d3222ec6548353018e20a414482dc82c3059c0b08024976f0b6c8e3823100490d4e1ff85bb0f160d4c0ee4b69976e2cc417e8b68976f0bd41818bb6a54b356c6a782471a99434e36284c2815702ac8694eaf83763abc8a652a38f023abe35c8eaea40f0f9c90352a18fde466294fc4bd0a41083627685a6825f0f9c097820c8d67173475b86b29f3f1d1c7cf529d8ff61fa40c95299a37e163a8f2cfe307ce06ec7568d291d56479483f52958b6e1d44686856509c605244315289818e1b4c84250f58b76101474c88bb21e94a1e19e864906814a16208836c9e9713543708f4aa26710448994fff861a3ffa93fc193020a45ca93bc5b90aca4a1a8f7c33f0c8a47ba938cbf505da0b9c5cd524f8d8a1e0a926c06d02dd1ebe20687aea47f130c25f9225808e3eaa655ccab18c148863d39228a3d73e740048faaa3170cc42694ea98b9a3aa2884d10905ce2fd2891c6710ed144261078bb8a02b44241e64f4b89aa1b9c31191c30c8e12fa3d7c7af241939269268e491aa1083e746820e99571e84648494f8b9e3ada344c66124ed083e75f86d107ca083c1038f891e961a241c9918b06ee32943ce8747249e02bc56383d5083e20d43f792248d130f9410782071f12253c34491f91e951a263a2873f0e8e081c1f28cab249e0cf415a80c1202a07e41498023002a470434486871efa41d282ccebd083d335e27189f38b72335a1c1c6f1252908462d689f2841f0e0c4a7820f0422448c354805120b1448e1c1828f2472083a88fd173066e1e0a7ecc1551fb144562d683d513e7042c0e4420f84220e0c107894f223e27cc1698cdf193a098488a8b4e93e70e0c107894f223e084489189f3226335440798dfaa2472d3c51592711859447e14791eb222f019403482d69e970844630420f87060f0420a840f129e48841088b4f145630b41078b08929f08444a78c609d67056c8a1438384220e0a196c3c7065a0ad2757ccb31e6e173c334923e8707445c5a782eb17ad08461f28211073a0e0c211468984fe09f4344809487070e741f283c10786448c04e421196d64a241c18409051e48e435d86cd0d52447c3da83910cb63abc195831104223d7c7a58f5684234a241c18409051e48e4354865b1d66447c3da8391073e0b647cc821100de49ec8989284a4730f9491c438396d64a641c1432b87ca0cac93f5299a532331a94dc10b23194a6694483e508423292944cecd2511084614786670e560f947af905b04220ad2213c40b084d4a5e2e587990f2e1bc485b52958dee470290ec74b028648725f9c7b524510e0e175830317e5083e03e81450706372c1078d50a52702dc0564e4984ca092c72452919f523f62947c46109a54a363648720a5171adc3538622a5132dac1758bf4a50f138c66b52859ab63abc12c832b1a9947ae1f2927b23d54a0e37e8f6f0ce21caa74bc4051d2d47ae8f58092a5030c341b5527f85520f3293ecf2b00da)) (q (ReplayFast.packedGroup 6 0x41c29e5c5670b2d3d8e2e781bd085a3cdc65986cb0d721bdc7b153c9837a42725f9c3e317e51e5620b8794a78f07fc6ee53c58d0e1c7a9e1d1651e42165a9e0c6f70b96133a9dfc6b90d4d4ef636587430f053cce3d58f32a7770f640e453b98806330a87fc12d21fd1e863d187a0a1630e6c8584f1b849a3c6a755c1bb1d554bc61cd92f0a76f0f84213512b823644aa823c297208d081601a8204a3a70f648e9524b8dea492a8eac3cb00a21aa41df82b8a0c7475483147f380c61fca664c4051991329e9558ca6a32317148c8519f8b76467a5a2c1431689220e2178882a7470f549d14317837e0c5a5bfc5b316fe177a9dacd6d091235ea9d9ca070ad22eca9d8c16f23914ebe1ed81caa75b1fbc9d44adb8b6616d456d53a1897e10dc9d053a3a0b2072a540c11915014e662d985b50b622c729b4c0cd26d14dfe1fb8ccc9f4b01cc7d24f5b87ee3d6a904c0cd241107860f08d46a6eb17142aa528b8b42135a920c0130012031272ac5b50fda1fbc74c887d03be03ac2f04d65949a15cc63b4d47a732351c0798da69ac7358c23b8d649ca7394c23c8e54a47f188c149928aa3071814237513b87d21e0a897d37f1189330666085e096ff44bc43d471985ce2e82266c2ed05f22dfa138ccef01e6327209cc0fd0271078689d81e10e320f9488f84cd0dc21b9c37791830e8a1cfc92081bd04e1460e1f2924ea23f07d49ba41e1a2761c64913911f2276133437086e709961bbc38d871903c24d6c995923f07d23e1c8c193a309d64eb20f0c3e9015613347ff9073050a392491f83e91f0e45cc8e89333087603f40f0891f25214eb625a84370892188a88fd13b0e320fa488f92fca27744ec9d5913b1fc64bf2872c3e721c9048627481209f1f0c447c74fff837a3ffa9d5c6c7244d4e9e9008e86a2774e9c1f2913b0d8e493c25f84c30e8a011c22953a987aa072a9bac1f905692b3e9ba82ff159d4e9e89d93a2a1471aa40284a8189da428a537ca8114e60bb45374a8185f20b9c54053a387d24bf492786c523654e7e31e845286b30ffc1ac4f958ea231721accf9506b14e761ea83d314f54e3e9c78a270ad231429c7c56f0ac228a2931d1af174146c644986aaa27744ec347939ca27746c49cf86c70e3e0f9436387830e7e1d14342832d097e0f9421b84cf0b4644ec1e182b503ea4a2a196c3e5065946c69d191b11f56434a8d8d39f0ba246c425b8ead24e6163a8d8d3a3273e11c42e8871d0d0a3db475684cf24e617342c7938524c643e48d8938ea4c741fc1f381bb0f064e3c1978b2905a2498a9d2cc8d0ac232129d1d39f2746112c25a53a3a73e1c7434293a524964e8a9d2d03b27294e8e007801127430fa48e08782998716cc661539fa73a1c747fe84bea73b1b1438f51e987ce47a41a0833f03ea48028c1c1bb1f0e460c3c1539183ea4e429cdc2f905da2492090c30f024143a632290e8a1470c3c851539981ce03ac6ab4f8f8e823e3a9cbc2f916694e56005800901bd20fe41f8f4ca2770f9489d53938fde072a9c8c1f704f94e3e7188ded1bbe386c1209076a6df2c2c9b78ad88eb7104c3ad9322a71b1fdc0ee51a18b6a46840ee538ba16e1e6a9c4cb8b235e2a629c3c9f70ae62d729c2d3651482158451e4d91a70a36440768d56a70b03c40798d44a7070f1c1de8344a6cf4d9c62e5381823204a48134c6d8ade15cc636537d82b216042aa528180da01bc9404acf85f22b3a594cb2926f937c616382c31be14dfe41885e0a6fb4df417582e716554df65ba82f5166d48164f5856f16292f2658d856116292bb6103920495a70ff45e44ad195a60bb417f8ad095a72bb41758ad295bb0be41768adca6f716d41fb93798bc24dde3fb81dea6eb2b4c17a8ae0a6e7093469e537198aa15b4626536f86fe2c029b6ca2f0ade31529b5cc9903bd4da62008d22a6cf158462a51a38b6a0fdc8d153658ad215bc63d4b2985f20bb417f8b288a6316c429853638ad23172951c419254510b62e5842d0ef61e0479783b90dee1e62590c3f907ee2c829b0cf2f0efd4d7e1f190eea6771ccc99d535986124d0a0adc15b04620dc21adc3cd06b60b5a1abc3fd06ad01ee017807a9e233c441b148038106200c1014271a65609c4311526d80ca49b404a524da6b64932757c41903760fbc75740bd817a048c0eb4eaf9d863aba1b2c36526b14d7601f8092a6b7006c00a80de9ec73adc7b1427184e2007c06f52a3837a4a8a9acc0ff26af1cb418c535581b60b6a0e6c3d903992d3e0ff8b4e839b16b40e6534982464d22978c15125e149662e692589f2f052c7cb51fb8b9247ea908c3eb24214d4e1c28c60a6a3100c92d8b1ea69f01cc77c51678806459a55cc10915714d362e48fdaa5d3103c974534b87a20c9a68ac5c51a294d2605f81d0a68f0f441e98b829fb305ac0f548239f523f64012466f8cde3d8a1abc7fb10460d5a9a2c3a322a54d0e14583d710294d06364904a86af0c241be8356a67f4c5499ecc8f05fa2ee299dc105064d4ce61be8326a66f45cc8e8813ca66b0fbc82f5303818e4c0a90ec40f044e10142dd8d0f243a0db2999c5cd03763b0c6948eb90d654c9e1049326a6630fb41e6532f8c8e1d2296fc0af25bd4cb6105827ea657007400b80dea5b7104c2e593290de21e6a652c6bb0d9a42da410cd5101de37ea40bc3df0f56) (ReplayFast.packedGroup 6 0x8c00886b299931e7c9f549c58a5226dc4e28e4d138223dc48c84df0b563adc4e591c5199210147328958a787101c9e153ed8b6618d29f5c4031cc93b4e2048ed2a7d30f7c8b753e5818e12cc21c84d288eb26dc23a937d0ade272c48c8999233626929e9c4b3087240ea4e2ce4d09661b1c4e24eb789663ada794c7ab1e5108461ed8210a7870e4486153938b8a1572965c40519994a86950887ca38b27043cf89ca9e9f10e421b868f012212d2726ce4d12793ade3d591569c9b0bf45f989c09b9f0f8483849c58f6a1c824d7c5af099d10962048424854b18bc15249a991ba15bc4d249a192f2272c3a889ac93271e742f648c3a07a230a484c3991d9923ee1cf809c91af39348e948c3931e1e8c4e54427873e109a11bc2a3046d12ce40a8f69096518668c7851722e512ce4e084b30a5316fc75b91c48967184c30c86ff0a5212cc2af86d3136e272c26f879f25964f0c38a82fd11f51e263cf87888f9b4e4c43e4789880a2dfa0f7c1ef1095182e21c84370c151c5621b80c3098114a621c85cd01ba1342259cf47136e18643098f690dfe4b2c259879d07de4f944e29101132512ce3698f690c32184c37f92cb03e63ba47a389b7087210dc25984b1097e19d43548e7b22e616bc2e28d310e2a14a43c491650e96244c484852709be388a294cf47136e10e44e289af09be386471185291b9d1c5646187cd11ae1c547a789c491af3d3c4894715918a1ff421b843b080a1c544d48ccd11ae424c9e985a913411c5646287fd1952230c3e680eb0e294b2e21b92cb27cf1b4425f52cb886e4b2c26053e58f3e27029e9cf2327a62dfa9f1c3e108453da621b85cb097e3ade8518eb68c17182c2594693931e1e944e0460b8c26182c21c8437096202443494e9ba6fe3a6c8ee48ef8b3227ca00fc5ab0b5223ba00cc5cb0872006400f8f69099d4f86399877ca7b33cb420f52358f4e48d24a7c1bd129d1fde3fb85dca07b10e42e5903ca6fb23742b489aca2270fbc914477d87da1b1c3be4e5387da444a6b3d2e510ba14026b1cd631ca6359a933c6c71f1143763da8868a0df0e448374e6187ba39827f7c4192371393e1f483409ac7358c24284911c9d3dae21b843b0e8e1482790c4791ab53af63dd933e9cff17249be4e7d886e10ec28e4e7b83763ada734cebd0391398618683910681395e1868391080e0daa726c8650b2d392e2018b7e9c6738cc6fe83211bbd37760a1874b0ab135a693393d8914710348b5489f8b6639da44bcf210bb5205621b91868caf09e410c41f383e6266223ac9b70ae6237220ec40b21b90d3e2048f6a844318c411041f383e60d3c21c8475090e38621a7c439086e07cc706847b1c1507ce0f98439086e377411f93e31cc209cc13d8e57069e392c6b48815112e107432b48158e02398438d871d1fde227c7344657931e37740f9843727c6398413d809c869f10dc9f18e6108e2184c305869127c611cc1a786c51cf50d3e9f181f31bba10dc730827308e63934031827b1cae09e4451823f08e2184c30e865710023a947ef8faf069e39f41a48e7f102a1bac3b44e579ca211cc72b46578546195a6b4d3e11ad238b29f0d3e3086e4f82312c64f0c494f8e21c8e1a9bbb10e470d84710c26182c34a93e2914710e421b88a31bb94f8e21b8e60a7c311dc7074e61a7c2398423b8e78a7c311f42398e669fdf39f42398e6a9cdf22a439a49938f4a264a0f9c1f31cdd146e21b843b0a35264e3cf89929cdf10e421b8e6f1ada35cc2398d769cdf10e421b8e6f08fe122c72e4e6f887210dc73084791cdd396e7f78e069ae316fc2d34d6988e22056309860b0d2107ce0f98439086e20546b4847b1ad5205624384751ae107ce2478e5a83e307c40f98814a7bf1fc442d84fea7bb0f7421453db87f2107a9e9d3d309be26a29e9c56109be268281ec6eb099d396e21c8437092a120c72d42578c62095a1aec35d2079406e034901aa233014c88c538b8c5619f288cc02d0306096c04150ad8e8e4462709d0ad15b137366d48da70bb236ca293c5271b9a14ac70f45278a52149c6e944f989f236ec27a8dc289f313e427b8e12840718c410150ad8cee2c8a829c3e3084540ae31582591e75080e1518255040532ee0d58098902718b4771888d20a51c0e0338cba80bb0174815445b911a222c7718f5908b506260c3908880af015c015818901050cce024833283df204c0f7466f887219ba312c6250e0540361728c648c5b18b427a843c9d030f8c9e942218546080a02dc05b049a0b0c1104e778f4644fa738c62908ee3ec26ecc6610cda0a0222dc4730c5e116c00084408443194c1104253a54a097c1298dd89cdb1e8c67c8f2d25c5399636b8f229007103c9c542578546095c4014e5f866a42b239cc067007a40322fdc5fb0e710e361c68fae912f225c7388e5f090e39da44bc8971cda11cc740489788aa11ec7324225844a225a8f1c06501293e1632f8f84854b00cc8f182a49ccb399423a8e70a7b3376c6f482451aa144be897913ea7af16d43cf85e11e421e2a522ca3b148a15b451a42259e060892967c3ff198316cc6604f83802a4b3a4fac9f516b53b7676e822493eb01fc4fa45f59f0617d28fdc40b23f54f560a283fd23414f4e3db877ea7a3350c7fb8ccca61b0c2498653cf87c61edc2145119861a0e5488c53cd87be)))) (q (q (q (ReplayFast.packedGroup 6 0x232c08488e4923b47ec492891ca3f70bd448f512d837644b28fac0cd12a944b620383e11d8524960fb81f905fe0bac1818929124a24d4204912ca3db02bc76a88f3016624e2353c6b50f020ef43534f19931e3c623c9c75f0f251e6e376879a9d3b1d1c74e4959844e3c323e6c3ad0f990b5e16e895905ad47a61fe9376a3cb188c1a58661096147562e2845f09a1471620593ce993332640ee504b8da2412a8e1c3a30849470614b93bea36b159c8d2c4db0b2d46260a385692341004620a8010a28f02546a851418dfa3e6274ac4091d29436e2b485de8f2f3a843cb50b78b9a3a7c93e8968a12f16c474d506589da058c2ab50638ebe1d6431150578ad2336281ec5b5241114369de81bd0b9a169c27384d509a240f41a5850d0f0504c61f78131234940f626a84d1069612fa81bcf35088e169c27384e90c4600944d0846116c6134433092d0a04f102c9994fdf8f4618d242dd18d10b633327b5c7a31ed53f4622f93749f9340dc2804e698dfa4622732c3d51cd2399245ace990bc91e4e2e387928023170c45a80111e553ea61fb8f8da53a07727bec5c10f2e3a843cc4f6b87f2330a6b3c5ad0226359a7b4c14724ed216e42d87fa9ec71bdc37886229e9f023404380249e97092c7ef4f2f8ca218a423b86789de7029c02180109d73170c1f78e8703aa474445a8f2b014e0042750c6690f021a840a048cf82fa233a1a5c6a10cd6188a185ce291b6203a46ae40f781ee0d2c18587e102993a6e2d485de8897112c05f84c09cfb16d49c685dc8023004475048038022200a73dc0111ec539b600891fa9cab00449d34e4d802247a26eec011247d353e00893809a3700449b04d1380224802216c011085932960088ca482c300440b048238022208a15ec011057933960089328994f004496d4c5980224a425dbc011176d2d0600892a69457004486d438380220e0a510c0111e95272e00891e4938300447e849b7802249e24d7c011144126b600892969353004481349a580223ea24d0c011228d034600880d0933300448324993802247d24c7c011216d25e6008914092d3004468949618022329a4acc01123d922c600888b0929f004467246b780221ada4a0c0111a351b8e00886e282d300440b4412b802204aa49ec011238524b600891c092470044831491980223e3247bc0111ef923860088f2e828300440a046238022188a012c0110049237603584a108de42742ad45fb8c4e17ec8194657807e195a46ad20f212d233e01680530105232607c8199007a210a44bc37925c520561c092be8d2701a4139901c8c4309bc65d461d8cc61d9a309c0fd1d720ee4743460b87ee0f542d58e55039516be1c38e9a838f042c0e3452980220ae415a80a71de5146e1478cb5081e0f34687805100da1aa4259c1ed056911d6008840f051e0c3416980d70382475496a802525024bb221dc9f708732d041c38b52886f12f4997878280474e3c01141ed802207b465c425b801a3f220f9c0110eb6436a011cc5318b21594515401f803e356c1258dee803f09941268d4e80233da401180110abe07ca008c01f086e10ec7568010803f11d428d825b207a272c29489b70f4612cc21c801f2346031c8ce447584b6008c23a8010886f146c81e89cb0a5226dc3d184368877096c0118011087611d62bd81f288771d2c21d89cb0a5226dc81e8979134a25a42d483d106f239b221dc25b002210e421d815f2725096e9e98919207a272c29489b70f46096c21bd3e51d15096e4d689a10c2618743b380230a5226dc4cc85670046266481e89cb0a5226dc3d184b309b6165c43d8e990bca32a48b38143018e256497b825a804740f400880231e9e096e17f89228047008c29489b70b52004430585871349008e81e89cb0a5226dc3d193d30022182c2af93e52346246200cc859229245ca008c6210022006412d89b6803316fc4c98011802214a44db4011802223dc00c855f004626a40998e7c804700642e8937d0d2639ec2d785c90b8e11d481e80190abe10e447088cf11920f448ee889710650066310898f004600442e888f71396393400c4023802223dc1f7802307a20f4c4b484371279146e9e98918886f0c1417682ff13822564491820724cd008e46e8023134a16a467c88871072004447b81bb07f2107c17682f90d260e044ac893d05a625e2011c01111ee0fe46ee869312d20f4420f88371062165c26f88151381004631081c320ae00444d7887d086e1fbc4c78f2d1d0a1a4c0828f6a8023157c01180111cfa146c3a38136886f415c31085ab10fa1fbc8cc8437125a23548e9896112271b4491344378b5621f43f79199110e20e482b85d107aa07240e58105086e25044a789131ed61a4a489d1dd060a244a4a0c621128246ae3dd9314886f02bc21b91b4935f16ac2598439135d3cb62d58cf91e5a399282bc8dd20ae042c4d25057a07a26a42d584b308723a143f7887d135f26bc2ef503d8c42263a73bd05710f937760998f6a8c6b0f4431a48979d3222ec2f28ddd1ced18d61c3841e858f468c1638b7e89b316cc26c88970c6939961ea93da9c9b12cc81e8e4d1e6d230e0f087ba8d27188446e898f070e25a212dc8c30d2501ee12d807a9c9b18843dd85cf1cf527162e78f288e2b1e7c73246218c42393438a89c49d6f101466685692355188620581bd0c42) (ReplayFast.packedGroup 6 0x42747a98a6509b633ba3cbc7ab0f2e3ca23e7cebf0da2030c90890d9056d1bfe5f98b4b05f23a34596461f8b8a4af2306c5a916c227dc3068bf30c3617a49cb8b528c3716ac536460d8b5618346938a6c8c1b16ac2218a6d0bd3049c908444388862d4417c8b328a373dbc37e91c1131d110e5a982fb16690e36147934086db4f642ef436b8f523df219fc3ed0a350b8e20b83cc85931f3c8ee41fb86123e5a00ece4309a1005e00b801d1315074e1bc83092695007600e81d31d1a0cfa0e9c2f9003a0fbc49c86c7223d007600b801d03a500861f69266803b0074869401797e6005c17184090719005e1b580210c361854306861f002e2534485933f136210043ce87ab0591005e1b580210c3618540fd840d0dfe005c1b581fb07e210341b6861b0c2a1bfc99581f7019a36841628dac86db256c4a8879f06d907ee1b5932b07c6186c30a81f71d863b7c3d586ff198a2552010c02107de23f40fd436d937a24544e3925b12a90aee2be8f4683f707ec18289bc83f7262c01083ef11fe186c30a836b0812103447e892483f321cc2f441d386da110a0e7c40f06e9008647989051f7e1edc00e81f903ea07ec01083ed05750086010800f026e073c1d281d31b1636e405988ca83f70fa4007802103f607d42618f4709821dd47f58344920b00747a3860d001e16142c4845309810dae0de836a803b003c00e836d018923f63d992288e2b137c38a42c9a4b626e200bc017003a037c0fb88fd121e242c26f8da71bd60b2471348eb833e06ac2ab42bb8da20aea472c56719b123662718d6691a70e4c4ac48d18f5a32b2466c5c122ed1f3e4198e9911761f3a150c2a11e8120fe2da8f308f9f32a495b91648bc716cc3c64551816607122a7c56f1d35144e3e792ee88870cfc4c382fd1251074e0e9895d12de0e1c46842e38886153c2048513073a0b8a289c4430812144c171c2e312a9144e9c8854f0a26110c204840d0816186c30a860d002e00748a986ff0d22129c06f84d28a9f110c2a7840b1229153e2218409081a153c49f82e712b5153e221854f081225522a7c5510886101c4ba844307e225940dc854e8aa307dc22185bb117e0fc43fc81df0aa21e742038975248a236487e82e392720b8c48f455187e21e343698df08a9f1dc418493431271152e28485a68a270e74988444383f207ec1f18443079912c60628d908887003c00b801d0376031465c438d83f207ec1ef911f21460f321b6c6d107da447a1b5c40b07c63b0a0b8c1f7002e00840fd8171250a05d2129c253254a37bc1228de0867f0be41828934867316e40a38fa8863f38d42978dd085870f6498941d383a60df41bc88d283a723341c0895e839f07ec0fa84b103a61ccc0e783e9067d073e4b2831f03a61ccc258891d23da003c01081f5003a0c6c19c8091071a03140e7844306d60ee4161813d088e441a1b5c1f703f60db41b5854b0a9e3e1a221c1f7001e00840fd8579027a0b0c1dc836d0a8a0daa0e7c1f523da12c40e9838d063e007400780c522e6007400780c50376073c2218d3108223b0a221c61503ee187c0fd836b06e2104c3b3438d9b0e0c846c54339802e12c40fb81fb063e003c04a8caf03a60e3485a815f0672103c1b686150c3e1d9c0fb840f03f21bf416c433983ea1ccc719932b0672110c0668905120e159c7a3890a888725244a585671e8e25321c6c4b103ee07ec18f800f002e025465781d303ea3e9c995833923ea245219ccda30642367a18fc91d09624e420e9c4b1123a47b44758339080e104c208840f03a50b0e007801d1d0e03120e9d32b07720c7c0e99391262211c411f861b0c2a07dc1c641d3a72207dc0078017003a02540e982c2863f4cac1dc831f0c1a07dc00780170c3e00743a484432722025409282c3818a36241618d80888707dc0fa827d08e24cac11f861b0c2a07dc988838d8d1e129c37f838d058636b483b8da4871b36840758dea863f4cac00781fb03ea007419e9173018a361c6c58d811b060c7c472433991d612c448e823f23da18340fb800f03f2187c0fd81f5003a0d241b6836b11fe03146c38d89196e362c81784f30672145c2898d831b1a361431b8bfd100220247528f031f5e110c6c784710aa10ce68f6800f003a23ac47f80c5196e07e430f860d0692247425881fb03ee0db41b583cd205e362c6c481f51b0e08fc6c983391b060c7c0c688d902be178c0da8373071a363a19cc4f3067214647db8d8d033200e431b8d45091e20fc7fc48ff837607e40fd83ef079923ae25891ed001e07e400b81fb03ea00746cb8cfd1c0a378c062912d1c9a23fc1e681cf1b860c7c475892691ff07dc6f98411081e4cac1618dae91cb23fc066894285874e6c1618944896347ec007801d23da24741c983970736239406281bb002e00841f793371d86104c208840f265612c404a8d4689634cac007801d018a12c490044c78f761e02258c00f003a03148b98511004221cc99581bb1e8e12c413d8d468963111c0fb84b1097e169c3628775098e255475e8df11b9948061f7861b0c2a07dc9278daf0dfe37c44aa51fb801e00748f6891d07260e5c1cd88e5018a06ec30d86150e660fbc8c7924f1d86104c208840f0f76249699586ff1c81239676a800f004204dc6c188cb11d6239417c88d291d70be44af48e582120be447548cb924e)) (q (ReplayFast.packedGroup 6 0x38a2015c02b1c72120c6f2826d033e387c32882170a4a0e3c71a84811c521c4c22b88491122415471f842b20d6381a1c7c2170a4a067c70f88b91b6209b403284831bca192c026802b1c7212ac7ea8f670af6117471f80990c4e09ac7148df508fa3cec7f08f84842f067c70f802b1c7238a4389847d005638e42418de5009a09b445c8db100ca085c255845d1faa38fc313819f1c3e19441c7867c88bb08fc1318658871f120c6f2826d042e12ac45c8db100ca0134445809704da120c6f2819f1012387a10bc19f1c3e09b42418de50c96013445c8db1005638e471a84811c521c4c10b823f0d02202444542179c721c4c70f8e35090219446e282171ba6149c22e81811092224482a8e3f0856381c0d889f0842f086418d82171c721c4c71a848100ca024c843817b1c0e098c340888b111e3a94413838f16de41d417688af26e637d2467cf771be92026135904f1be9067e13684831bca192c02681f5117236c40158e3919fe132c250855b11ba38f43398df5058a38a40cf8e350926132427489a917c5067e3258cff033d120e45c8db1005638e46e280350906202471d88cf111a3c0486a84bd1b31233e71c88cf1c3e40ac71448cf9aba38e412c883d0996264a404cd5d00be37d471c8259006a07f4387822110123c043eb888d107a4e2c467864f1ba638f445791f320e520f624b8e28890738e412c883d1e0222344d08e3b0e1e120c4ad8e1e890738ec71c84cb0905268602f8df504b218ac67f86431c523cec70f867311b920f612c883c932738f432787072715256e31586510cf5203e3898e288907189471e421da13a2222015ce29101e00ac032826c805708746f2802b04f209b64008d5c805708746f2804d005638d425490cf0a1233fc13684831c3e4bac4c98e291bea256c71e8cff1ae226824adc2490496256a4d0d07709b6083a4c9c661217d256e6ae86599976381a015ccff043a3794241802b1c3d120e24f8885213a433a015c21d1bca19646ae8cff04da37d41258dc5031600ac02a84831fe119660268279095a485210ece2900be37d432e895a840b010404b419f9ee6132202fc19f1c2a20046ae82051c3e22e46d884cb1c7a38a467f87df1c720104250806b03fa0874658805f092638d2120c2a31c75067e71488b91b62081470f8945100235741028e1f0482196438589931a6e366401d907d1c72129c0cf4993917236c41028e1f1002357467f8489090e38e471a8ff50a7213224a2c4cb1c7922e60758e28907b435411087bf9b3212f471d45f581ce36c21a3c48b1c5108161a382051aba11fc7144205868e081423dce15064711cc7144205868e11c43df8241008218f422984f31c5211ec71a8fd51fe638fc6e28205064617d21a3c8011aba0d1c714480181e638a23dfce390f7e38e423e8e288f7f18ac12087be868f09041a390e31c711c5e8288f3a868f090445c8db100ca0d1c6cc904f100220f469f8e15095a12f48408e3b04f618c411082a31c0e00d41008dc50642404471f4347848241dc71e8d371c2a12b484a80310cc208848488e3b1c7e1c5c864427f8e2625120cfc24104fe0d1c03390b5012e025471a827b0332067c70343479c3e09044c9827b068e38d42ac852716ad264e6e982411cb509fe13f898b9c7a132c714880f81d636c213fce29048241dc70f80f31aba01ac385865901e2366401d805f1c2a41f471c84a72106025413d8e0704fe374c818880f130f3b8c69f427f8a86066471a819fa136371202fc06b03fa087467f87df094238e404b80950c56203413f819f00be374a4bacf7b1251116e22d8f2e92df3714464888c92cb03bc03d8d991de637124afc18b030a37147798dd292bb12bc4adc0f31ab925662d681130a0125562e38f0492a30fbc3c1494d87321daa4a5c0f506a205fc0a64949807e42e24a2c259213d21968e9886520ad250e1ea8833106a3a643f785e503020722111c05f0445242e207890a927f15ec74e45af87a216ba0e3c5ad038d18b6243862c92730df498649358f3e4fb2494c0551e951a9e3d386a68e0700f438149278b92419247fc8ff1d711e6e20b879a8d2712bc349492587d242b248fc26f2035017623e805c923b0f0c4c946578c7e195a35ec6bd1fd1245693e91f086b7103c1ad46b3837a1aca487c411261d088e128822292174aac5db4907882e4a0a479c21d168921ce1f38e548f9f27046ee46ff8826339230ac6151341186e20989ac8c1b171c78f91c120c5175e2038cc68bab2dbc3cf8b70887310e42ea85d70f3e005c5b885cb0f2d175e21c85d517e62dba2eac5d50bae1e742d585a90c1a29b41f7922916be1864711460d8b561f3a21cc5ab11e61f3c37f860d11e616a430d8b611d1a3f8c21c8b5116ca2ccc59f83d30b5d10e67f1917307de05ec92783ab0872145c6fe856916cd1bfe2d585a9120e1bfc533887314d51bfe0dd909d0dfe2d7a483c5ab0b52137c48381bb213a2d82483ca6719de42723e7c30505fa298c3e78b2a920b171c3cb48f397e616a44798b5f0b56299c74682fd16591e5e1f1840d0f2d23ce2d58a6d026206ec1f193bd17e6183400b81d9213a23cc22384c1097e02e435c90370b962dbc26f8b671d6e2dc2479c8f30c1923f626d84df16b523ce0bd93870ba2164c04d92c316b9232e27285791fa121ce8e785ab0b8a) (ReplayFast.packedGroup 6 0x37d40078d5d00a6429c70f865f1a3e195c1f2802d0052385486c8e3f09ea06246e987d31a623bec7ff402d80a600a470a802d1c6a121c7144053801e357401880531be900b6238802d1bca18fc02a90a51c3d0156014847a805b015470384710052385401680291c2a00e40188df50486003c6ae806b0cca150c80e8fcd1ba6371471f817f01ea13ec3ee4055806237d40c2800f1aba09ec0148e150c7e42f4016c3231c3d003e0148e15068e00c46fa824b001e381c0148e15006237d4016807b1b8a020c6f2827700ae015446a862f00f1020e02a8637048a235203dc00f1c0e00c46fa90cb030901e682d8e3a80af00c46fa824b1c7a00b40078e07006237d402a80791bca432c6e28975205100b60188df5030a015c6e9800f1c0e00c46fa80550052385401790cb04ee37140be824b01061f547718d391c7e397c0164057801e381c71a80311bea015c03c8de50c7e09dc4948e3d0cc21a544ae8e2880f300c412e40579c6a150c70f80311eca37d2007c0311bea01540148e15005e093c08d800f10221f5c4248f4d010638d40c18dd30a8601ea007c5f5001e387c0188df5099624a471e400f801e37940fa80311bea093c02a80291c2a00bc41d8d3d1f5e374c15f834900f2212c3ec8057010637140bd804901f217d44d2924c80f300c4467400f8236003c3ea8ee300f101ee7bb8e1e80f300a469f8e14801f00c46fa80550052385408d807b1b8a093c1bb802f00f23d3488c80831c6a374c0bd80f90a86387c714830b12ca003c0b888430a4a211c7c2411b80520d1c70a405d9a6e3662018c03104e609b202bc47900ad00c613680311b3203c471440318052385467f90491bca18dc03482390cce497420783490062371401d805d115e0b2c4b09083206a024c70f8471095e054471a8dd300c205d202ecdb1007601a411c866724ba103c0188e290236017470f84a72082248a02ecdd300b200a470a8cff2092379431b866724ba0d2403480311b8a115423981751c6a12bc310805d013105d6293888280bb33fc8248de5006237143338e07036201742578fcd1c7d046e01d80291c2a33fc8248de50cce497403480311b8a3c7470390e71c3e11cc0ba81a1023505d601d80291c2a0264257811b9c6a095484d405d8052385423982550f9100c60188525100235743498ff51c6a1c0c293403184da1c0c67f90491bca374c0188471094e387c03080291c2a11644c38846806300f481a4029900235740148e39006219746fa4031806200ac0148e391fe638d44008d5d095a017439c85270ab2374c02f8de52196381c12488f280bb00a471c88011aba014e13c8184805300c470f8e2900a637940148849112240aa014c05d1002357401484ab1c6a11c40188e1f0ca200ac81287031ba501760298de5100235740148e29095638d423880311c3e1944015811b11163d64812805d1ba636c402f8df503ee3bcc13f8d98823708fc0298de50c5600a423880311f62387a029c0291002357401580531c7e1464667833b21b23a34048813a80a700a423880311c3e19444008d5d095638d40298dd3204a21244488e290e264152029c8011aba00ac02580670332014c6fa826b0125014e4008d5d005200ac07c819900a638fc313806708e200c470f87f3047e09441338e0680a7146440540319002357467f87df094200a471c402d81da3662014c02b0096404471f824700a600c46ae80291bca00b48638f01111a046c89a8e3b107a1a043868e28823700a46f280530056404471f82470062357401690c71e02223440388a9064213cc28a85fb093238d2014c0311aba05d40fb802b202238fc02982470c4e012c67f90cf09e6145410e8e351c3e12640c78651211221dc51b8dd30052046c09680731b32009405d8d1c806305d4015804b00d200c46f2864b219e09ac10c812d013100c61118e3500a6091c01590111c7e189c190825709e600c44038f01115222340cf85fa806300ac8088e3f0642431c10080311b3212f412042578056404471f80530642091c313804b226a38ec12b82a30401095e015804b226a38ec1118e35202238fc1238f01111a21c4312898b1c3d088e01590111c7e014c12386270096145486791351bca38ec38782a3064208044028f01112a223435685f90cf505d66fa802b02ea1454867818580be37920bace35033e014c33a802b202237d43298e3f048e189c0258cff2066088c4ca888b1ba63a9407c81751aba019c0cc80250fe60e3c70f850f1a5a13246d8417586ee2d7403c828480a7091c01590111c7e189c70380531bca07d4867826709e6145413a82691c6a35746fa849900aa19fc406888b111e38f4752886b1a5a03b46d88d9909963bcc4af85270ae9014e70382470056404471f86270096097c199805f1bea09bc6ae802d00a6145489a8e3b04421c3c15188051e02225444686ad0bf219f2029c25f04de35740168333005633fc71a81751ba6014c0c280ed04ae1efa0bac1f7009603e469a819b00e60d7c0ba80250b923eb41c7c04b1d563ce2199c25f04ba09bc1c7425f84be357441e824716b9097e015891f04bb017c6fa4247805608fc12e8e0704ce379412f82471aba247c6fa42678c960cca12ec23f0056012c133825d04a235746f28df51292192c867812d04310e3e41e8d5c842f01746d8419f8926))) (q (q (ReplayFast.packedGroup 6 0x26ac2dc848310ce1ffc9bf84b909ce27243d884f511da16b408584fe89eb16e424188670ffe0fbc13b83f11999139e2dc848310ce1ffc96544b98b06268a257c57d095e16e44d544af90c2157c4d58483886a10c40a38532832f01f41c4819688f70f747c0412f8a06166428340a9a1ca0c341f38393025e3ffc054847b02c20482240d2270e8e479a23dc30d072604bc899802488eb0c3489c83450726437a236c40f044e0b6416483c706ee487222ec3ef277a04c40dd85a7259a08dc8e084e900b6063c95c84d708da009222dc30d1c9d115e36387a7229910fe2198435105d10f622a8f78885b103c8bf442b87a2042482c81c4878b111c2c39093239a130427484e7010602e4156868509710e3e35c805a87070e0c1be838118150e0e50e8379145d0dae637856d18f50d9e038888486bf101c6879185044e0f1c3a5931f05b10d762f085b30b6a2c9a1a6c5cd031206ec30985a686970f84813434791763a643779219161e32a4964878b018e050c3a592bd09a642149298ec720110cce9d6887c85c30f0417041ef8b7e133a031c06303de3dda195c4df23590c8e191832b13b2044c519432b821204345574323952228640858c0e802f005c85b4321802e1e5a185c01712090b4600b860c8597005c28d42bd802e3bca158c0170a190abe00b8f18855b005c7a742a9802e0d2a152c0171ec50a8e00b90628543005c8f2427f802e3a82008c017002109de00b836a84e7005c23a426f802e14a20f9c01703e509b600b880284d3005c73d4267802e39b2131c01710e5097e00b87ce84bb005c9d04259802e353a12bc0171a35094600b8d12849f005c216424d802e19ba125c0171949058600b8160848f005c4114245802e0af2121c0170dfd090600b8ca68477005c62c4239802e243a11bc017168108d600b8a2a8447005c1c1421d802e288210cc0171395085e00b89c08407005c4db41f7802e26ba0fac0170d65067e00b861a831f005c4d44189802e2692068c01701a1061600b898e8307005c4bc4175802e25a20b8c0170d6d05a600b894082a3005c3714141802e32fa095c01702d1046e00b812a8107005c49e407b802e24b203cc017129d01a600b886e80bf005c470405d802e050202dc0170c45009600b802480ab114c25f4053878a168c3cc403788061c52018c6eb246100be1058f88805b34840248522805308a49aa400f8ee21dcc3ab4001801e38e40148e1500021224714400184da38a40008e3b005a37d402f8de5007e07d40078e390ca600bc0148e150e263c9c0298f1b1b32387c6d880a711660ac403588731f5500060078e39005a37d4329802f00523854314870f0cfa016c446888b1b623b8c8278e1f1c523d24000880d128900b6017802d001e38e40148e1519fe01a4018864d0ca2387c2528e291c6a1c4c03c80371c7608dc6f2826b211e192471f8ed70c5900de0078e391c521c4c01780291c2a1a044468ee3209a366401b8d3f1bc900de135886c8063003c71c880f006200bc0148e15001e38e431480331b3200e46f2826b10da38ec387867d11163d644468ee3006e371486c8e3f005a10f427a91b11c6a1a742528e3d1c3e38a44578216806300bc0148e15001e38e4314907a805f00bc6ae800f1c72020c0188e3b00aa37d411f800f1c7233fc4368645007e43a46cc8219055e0aa41318e0706560d74071823505a236c202ac00f049a38e2018c23f001e38e40148e1504ca093412c82630e1e35746fa8de51c0e00c46cc80e3054a36c44578e3c806310ac71f802d001e38e40148e1519fe0ab411d8e3d0c9e00c470f84a500aa38a2018ce29001e38e4327802908b63852016c0311aba00b4017c00f04ca38e2016c00f1c72046c0148e1500623574017800f1c7200b44464031806201ec5ae403180f6003c71c805d1c3e19440188df500523854135826f1bca381c0a88e71115625ba0a8cdd300c2003c71c80291e0e385203dc00f1c7201ec041c2591bc901ee11f805d006237d4034800f1c7200a401f826308ba381c71a842b2142247c293852309f21564634405d80ba00c46fa888919fe433202ec0311bea00a470a807b047e09ac6f2805d1c6a00a470a807b047e00c46fa826b1bca09bc703909b1b8a003c71c92531112020c464888d0237203c34040838052385471a826b1bca09bc7038fdd1c7e08fc01c807900d207dc2ab84ed09d600940538083111a3c041018e3b11624212041c00f1c7200a470a90230d0238f438788b11c7501ee71a8079006240846fa4079801e38e40148e15007600f401f8d991b8a379427b82a080af0c4c8b84031801e38e4126803080ab204c71a40318062387c7148053801e38e40148e150c521c5a018c053006236c2029c0291c2a003c71c8f1b1c5100c60078e390ca600a470a8629099638f44068707000241ea016cee31941003e0188df5030a00b4029800f1aba00a470a863f007e429c70f80551c6a12bc02b8dc500f206ac21580990d2a38fc03286611a7236c41b38e3c80f3003c6ae80551c6a3f3c6e984af005a00c46fa8e0706e20d346194057801e357402a8e351f9e374c257802d00a600c46fa90cb1c0e0dc41a68249168501560078d5d00a6429c2af80571b8a432c02a87030ab1015e0078d5d00a6429c70f802d006237d40148e15087e3dda02ace070062) (ReplayFast.packedGroup 6 0x26ac2b4851a8c47452c0dd88db0ad227244aa89aa89cf139c46d460d800a000c21a843303720fdc42884f7106605341a8841e8bff26ac2b089a28beb10d421981b9220610142fa45f7930615844bf4575814e06bc84c803b004912e621a8433037220bc25c44e78ade268a255c78d0da649ca0bac5c909ca3e1a00bc0171356139c30d88f50956140c48b81bb213a2fcc0ba85438f3e26fa0bac77102ea120a255c4e70c3616cc47a8575020a26343d184ab0376427474685428b1b012c808913512a115d68b988f48a870be449844ab885e10d425541938a2e064a298c4e50e8e489c099929f21c9149e25e895089cf23d427389c90616263418289bf0f4e453435a86bf0a85146e8a588da8a2b1b4476045038b9210742058ed522e613f615e8f2a89cf005c4d54483886a10cc0dc85b520d907de4ce830b12fd005e00b88f483c7102c0fb4019882a03440f14017802e12bc00c879d22264cfc3ce91130b62120c253c98d0f4a26fa241c79d229a10bc69391731daa041425e8ce319ce139a00cc017085e10d400c841b1a4e45cc082861b0b62129c3b884fd134616a427f885910fa176c054848289fb45cc08281b909cf268c2178435086616a429344a79a4e45cc082861b0b6210bc21a84a7095716a427f88591eb9129e5f9899f134e137c1d7c7ab1c5500662578019136902a68b98ed523a202a200cc019131905f62e5845c80330c140be85b1085e10d41d7899f0b52177c00c887c875f0fbc2178435249e1ccc4d185a92072177a0bed14b002d05d62d489a2815302e4123401791b6005c0a380a911c60524474841124b104be21a84330bbe05f443d83b1075e2142054c017028e04bc4d189170292050c4bb904307de45cc0ba807101510fc61f885a6893f272491089be87671ccc75f417d886a10cc1b683b3076a41b2054c42f0862382c28a8e1a802f186c2d8812f086a10c429988670fd605f447a80170f3a02a448b93b706ee49fa054c017025e186c47a879d085e45cc054918f12fe18640c9c5191c1d02a621884350b6214cc43387eb22e604140c9879d0f4a0e1c88984e6802f04bc30d88f502fa02a421884350b6214cc3e5887f0b2e120c00b834b12fd005e4c683ef002d120e4818bf309be24421f8c4e9031102a609789a30c3616c421884350a661f2c43f8597025e05f443387eb015203cc0ca41db8b9e0c820bec431086a16c429987cb10fe219c3f587ff0a363f4c964817d11f2075c476417da59205f44bf89a703af172c190417d83ba10041f892c903b627240be8971128e0fbc9de82ca82fb41141f081050322064c074837724c2165a00bc40b002d04be257848303ae05f4478890d093e12bc21783ef1d0e3b5408284bd0f021e0c3ce8733025e215c45d8d0d12e61044999449f89e61494257842f0b1e383a0bec1d70a6216a42db877109e61494300842f086a17f42fb85ff086210cc30685750a06215c27f84fd021a05f4836879f0f0e1cd445388a5112a223435584a70b1a11c433c84ab093a128424f8d7a895712ac6b984a91ae912ae25584ad1ce5163625784310b1a188c73a8d73008244d2311c6211afe35f472180092269188603591830ab5129e257842f0862129c2c68e6b1cba35b40358e42894f10bc2fe85f7086211c433c86211cba35b42538e668c4312bc2c7453189e61494257842f086233c4674862119c513e63d1841e83af120c25784350862075c47888f911c616c4298879d09f114c625788f10b52120c471842f086a10c4659874b0a62218442c84ff021a239c1f492a28c4312742c6461b895e26d2309c41f131913e674d887b10be14cc0a18fec83af10bc21a83ef0c2616c42d481d7123613e442c887d0bbe1e7488989c30f4a0d2c4c841d78b5216c4292842f086a10c40eb918f229a3abc399864109fa215c42f85330292067c48041d78b520fbc27984af085e10d4219879d1d36163c43d887d10b213fc27e81050e66075c4a884bd1a5e34ac4284613895e26ec48684f59fda3b548b982bd1139120e2578435086606e428d85b9028e120c43387cb0ffe13d40ee83b510a616a44dd88f1130a0f843d59221267d183621a84330ee216dc42845fb8f5205da2bac435086215d2257d017095e2632281c4350862140a2fcd09d09ca07040df85f902ba11ac88e45f982360094227851c895f12bc2e18fb30af912be2be8f47095e17ec2bb85f88bf73d1c2af857d095e26ac48b851b11b616142fcc6c50f66434c25f877b008e3a9a2fac4f70b4714ac3c5401d803a39022bec305137d15d621f90d68a870a8c77345078f0a0d2428345298ed60002293d0af09fd146e2dc84831e4a4dfa123c117048d14363b88435086616dc8818d0c89f7105c13b44f9a2923a1a257c4fb1f2213e42af85830b1212bc4d188db085e10d42d6810b27be4452257c4af0a1a245c4e488f5083223fa286c57d095e1e1448b89ab11ea23fc20889770a0f1dac3a8800087170c341ca8ef681530e2c1c083871242245c47a8967015225da281c43f10c214ca27dc4af122d13e680b898c89eb16ec2028ccd0aca13d227bc1b9086a10cc2cf87ff03b90d4e06381df0ffa23141a9927289eb1fec3e5848289cf267c099896289730fdc30085fd117e1fe441a878b03ba401c8ee44af9e8e162446d857d0abe10bc21a84af10b2)) (q (ReplayFast.packedGroup 6 0x1400183d5049d001607b83f7049d000e07b824f0c3616d412b80170b56000c2f287f91d321fbc43d81cb01e21782001c0f701c2093c2af81830c3616d400b85ab036e10d421884330286000c002837703ee06c408281c90fda214464a8f1519d9001630d85b504ae005c2d581b7086a10c4219841f10663a6442881df19da031c2a6833d0f221352001c0f701c2093c0c185250c3616d412b80170b5606dc21a84330002000c20f8833106a21443f780e50391000e0c08601000a000c2fe818706a213f43a940e5800203dc12781830a4a186c2da8257002e16ac007841f106620dc74c88310bc2077c07293a2849f26343d5833c81c3060c30d85b504ae005c2d584af085e10c424185df1a46468443e87ef0396072467a8ce719da14f42a0849d0a7216542928d01001e338447580e1193d003e00185fd06a2252c3f3800e81ef186c12b80170b5603dc683848281ef095c2188e210306117c07b41f789ce186a07bc0170c3616ac2da8433086a06dc127859f0fea20e43ff884f0306149412b860100064c541d683db039207dc9d783f7083e17940c6829f076e0c7407b41f78a4a060430d849f0ada07dc4d3449f8302266c185897c875b186c498856d125d0cf60c089c88307186c19e81830bfd093e12b8d0683070cf430d85b50302095c00b85ab036e10d421989ab139215a446d8505093e041409681c912ce1fb43f78e9910a220d47e983b512ee07740ef83ad0286031c286898d083e0e1449092f312ae0bbc17289bf1276060c3d3824e8a1b095c21787ab0c9e146469945058302272400b83d507b226344b384b98e8e193a24fc61b067a26ac2b488db0abe16d400b85ab036e10d421984b9015e072c3f687ef1d32214441a8fd3076a127c4bb44b98c360cf44d585671e6a265a24fc1dd028606c41d6c25706ee0e64309433d802e186c2d5825709060ec42da85df10fa1fbc0e583b501c6348a0c0c257002e186c2d581b7086a10cc3b885b320da06042fa89ab086a10cc30d8017239622fc12b818103171fe42c641818302127c0c58d17122d062e0c58181093e005c30d85ab086a10cc12b8771036e16cc836855f0cba1fd448b89ab0a1a25dc1cc8157124a06c432c89668317060424f861b0b66095c00b85ab086a10cc8e58771036e41b43fc88bf0bfe345c2c689168303236c30d85b304ae005c2d584350866472c43e8771036e41b445f90570ae6139c4d589970956127c30d80170b5610d421982570ee206dc2d9906d0cba1fd46a1896707ba472c43e90571356157c21783ad080a0ffc0e4891712ee04140c58181031a06f40b58391061a395c9a68d4b1baa17c419e449f893e263430d85b304ae005c2d584350866472c3b881b720da19743fa883507aa0fe420f8e85031a236a24fc17b093e141448b861b086a10cc00b91cb117e227c2d582570ee206dc2d9906d07aa17d430687e70971141630d85b304ae005c2d584350866472c3b881b720da1fe445f890322ca17d465486d31306129e0639084893f127c30d85b304ae005c2d584350866472c43e85e10ee206dc836865d0fea22fc25384df09b646ec4c4897d125647f43648947239a100c25585f6894f186c2d98257002e16ac21a8433239621f42f0865d0fea129a24fc61b0b66095c00b85ab086a10cc8e5887d0bc219743fa849f094f03c49d4449f8c3616cc12b80170b5610d421991cb10fa17840db88bf12e20ffc28684db130612ac4be425784ae127c5f9854284af127c33a84a70f3a0a94308861704ae268c282864e8cf30cd47484675893e1e7433a91570a8727242a1861a84af0f8c12b4505802e186c2d5873300f6259c282885d25c9129e24f879d07c6129a33acbf3093d129e3658780893f263424f861b094e1e743d1920d139119be02f877a893f186c2538701077226343d1849e8cbb005c30d85ab036e10d421987710b66167a32cc1052775195e2728d148ca302bc869464f87c61eac3bf464987aa052c2dc8c988c8b13ac398405380a6169a31dc6df0d4d18de35d8e828c5b15ec2fc46278ec61e6a2ecc44d089e174e15283f109a9141600b842f086a044c2824017895e005c4da44fd8fce053227bc5c9037647542d3844b09da0622233c40b0b9213f420e443f81164bc4042802482eb13948ea92b3057a3cd200bc8f5002e05d4273801702ea17fc00b8175087e174c27b843122e63b5408b862508ce386227bc42f0862149c8b98ed51c16045c2358624887f005c0ba862709ee149c217843122e63b548e88117087e0794053802500e2382a21fc5b30ee2245c0dc843f0bb222fc3fc879d0b1b45949448ca889ef005c0ba862707de157c21784311daa3ab422f858d0f3a13dc48b8e7f09d610dc70544f78b661dc40dc840509ee10fc0a188bf218a1562313c9c9002e05d431345d99daa453425e842f1c2e1764706458da29a10bc2188ed5097a382a293c3ef0b1a469c29381d08c5305743144087810e18a63128ed48c4f172c2af84e70bfe189c0dd85a709da0fbc76a862502ba156431184ce8c4f06ec2d384ed09d60fbc22f846908d605a48d3862503a2131409286410e91189605c80bf0049188e3c8827e8a3718ec31c895082eb005c28d86232296236c2b9899702ea245c8cd9173085e10c43ce879f231e45344df873d0a32020c2328e0a8a37) (q (ReplayFast.packedGroup 6 0x3802171c3a507060fb466f86b50d661adc7b782e326ae0d942768fd08d6f19f49b646b59d1a04ec2e883a5070616546fe8db918da401419142e3851e0b8a359c3a5070637f2356c5b526f11a9e2cb887b1d322bb456885b5207a077c1fb8ad28ceb0bb41828a12870719d41c18c2e8d272854340c56f17d119fe2da85e110f63a6481e8bda8cfb0c141768bf68ceb0e0c33a467b8b021a3c04893168ceb288c1c38c008cbb0de41b64375861a0dd2056c0ad004919661fc8fde8c9f13ac2ae464787020e1c601461d8ada165a056c9190159186e01e81d08c2f13ac7e1461387a2225a13fc15d04fd18463638ec08c1b29342b78c848c1717149ba8fc50aa518068c789510d8e1eea2bec3c324fa2462068c5c9082a3a7c795816301a108ee11d83c122e1156e235855882e30a3c2e384170dda1e6c91187590ebe1cac0b8802f04bd09fe0a9802484af160401282ad22f107de07f931483d716d43e8903c81ff0edc3db8c87016e1e741db87ab0f6a03fc5618bb304fe46b42d98c8c81ff0edc3db8c87076e07ac07f90f903970a3c7668397264903fe0f5828f076e3b3420487b50f561e7405b83e301fe1b4491c40ff851e072c0de80ff079907ae1db87b7016e321c3da87ab03ee4f340f541f78f6a1eac3ce81eb21f22b0c13f81f683d71dac56185ab0002156c5f784df199232320e5d399051e2b0c2d586d11d8202bc0e5827f0bc1072e2d5887b10fa1fbc58d81cb1dfe0f6460e40ff9d7e1ca407f81ea83ef16ac6468257147e332450840b7876e2fcc05b83b703ee463c8b6917307c643bc42288ad0376440483083cd081a15f205bc1f7076e373c05b4543862a187205bc0b7076e07dc3da83e30f5615f48b78542816f0edc0fb8dcf076e07dc8e89173022e22b405b80250f6a1eac2be8409051e445c0c78d468afb1dac2be800083ef0edc5f983b703ee463c746917303ae18047df933e8c0317442ff8f170c0238da0fbc1f71d1a150a0fbc3b70f563a340fb876b0002156c17e8bb28c0708ac140413d802a002409e4601a0ba0bf49d945ff99121e7c64645fda70a321a0fac5cd218207d22fbc7b32225167e113839b2645073e1868233039d15361d590f4876f0edc8a28c89060a317224fc41511fd0ede1db8c86879f1e7472943b7876e127c3ce9229077e0f3c1dc86c50ef6444c98a84c3241a12fc05780471f5614342e692e70b3e1e8c5628b1d17e216ac2a693a88b3f2a945838bd50b56072c2a6cff7207914367a2821c8a0b4e1407b449f98ba127c282433d8d8a254488983ef0376130c2e684bf1e8a3c4c3238217086e0cf481d449f876e3174746849f1d1a1b1426180e1015e0bb42a6860b15dd12be35e805a893f0fb43628ec1015e0384561860b16350ede64383b7093e167c62d879f18bd127e64483b709be17c21dbc3b70bee31721dbc4af093e0edc62d850d1dde0be45d843b7860a137c24f84af154a0edc5cc91ad0b6a4aec58343b7895e2a942d584df093e0edc77786fd1cd22c1c99080c70b6a30ac8f485e08bef1e9464444af9d1a12ba003c7e3000d17d61528b628ba7173c1f781bb02624ef496685d28be31eec715418187de06ec0c0450d958216ac286419580fa0e240ca45e58d9a1aec02d45d989ea3af22cfc7a50f46322a2c6c0c1226d139e7db8db8895f139c257457d97de0bc42adcc8b221630ea1dbc3b7169a0c0c62d454d954a0bb454345438a862cbc17e8b648a870c0c17a8bb08a732fbc1758b668a1b0c1456080e31631141617c8bb286c70d8c39692ae817b0a3c1f580bd09fa00640689293048913f608b8e8689cf0be417e8c5a895f2e641828bb0893f127c5ea830517d9127e17682f118b5091e1ec81ca80f30f7c7654013817a0fac03c8e870026091a241c68b087e476205ec3eb0179112629184358b9e4b342ec44338c4a22b2218cf6f0b9645642d343ad90320eb2217d1db1b210ede18282ff16c90ed622484be8007000c3e340078006001a1d8c0030f790eb6001860286af000c3e1433d8ab6078218ec0d125710a7e4568d291f3602e40b0801884ff137c6444277a70a163c71142578b66178443e87ef04ee332412b42779836474c5604257950e474c5e1424f87024482071c60b01c603c49bd40ab883206f41f189c50f5634640559001196507de203839727c506c61f6827683070d5c798418187e20ac2097c74707d222840c482b081ef163c71b40e58f4e3aba070c6c70b9a06f475f90d3097e3d143238f130182085c12f845308c240ea029c0c31e6900b610990fb005900ae18683932439005e147904a801f1d2c0a193c2800b1e9c7294003801e26fc001898d067a001495d82ef12ad003e00292fb0679000e001891703b60cf2002c9170007186c2da818104ae005c2d581830006001424185df076a0ec443d887d23423a643f781c9020a003c015857b11be350c798817f12d625ec09787471cc22642015c0170c3616ac12b800519ea120a007c0170c3616ac12b8005090633d40c18005002e186c2d5825709060c2c1d885b50bbe21f43f781c9020a0ed48d08525085e10c46738ced0a8200ac007812f131900160c1800309ca157c002833d0b8e03948eb80e10efe1cf4029827f0552154a070c5c701c103962e384e50f0203861df85a6800b06044e4824f0f4e15f2001c01701ee) (ReplayFast.packedGroup 6 0x9c4267423d855608f4267866d04e10256272841d0646025220ec041007a1472191c06700d644720b2c09500d60592155cee5055505962e284d3117a3f942ae405782ca015a11ec23d02e90aae0ba8665050905d6142817504f909c6142827d0c7e40fa0b1c32302c601a42bc84e5074617149e482ab24da09c42d342ab87463cf46a3803b1ea20252153c91904dd058e03487b5083a01a41d185d10646165421083df054e0224047827502c63e747ba82b2854f01a41d185d10646165422f85c5083a10841ce839707be36442f9924d1f3a49cc0378fe50aba16942a982ab054e12fc6ec8445050117ce6c884210afb03040b1441d80d20e8c2e8832323aa1652191c0690f6a0c8c272806908420e5c1d183df0afa1074370845f1f86134c7c986230a7d15f6191857d09ca01a41cb83a30b8a4f24926926d26ea36442658b628afb0c8c272806907463cf46a380c1012a019c035937482c71714795816303110c8e746806908420e741cb83a3064610742f9806907460e7474691d5064510761ef85c9083a3cac0b1857d04cf10746c880a704ce011c92346f78f5601a22f9d24d0dc2117c939855909d63e4a2bec08f04ea15f409580a705650c8e2f983228dc349347e845f398da17ca361c9e10ade2aea353c06f00ca0a1218bc31700b518de2d28552807f0a3c88b8097007e4992316c56f18d517ce2e8855b05e229122f2c5b50fee40f22adca0f0ada28322abcf9d00da156a26bc5c509ae0f322a9c72f0799135e39785530aae11ac77c44998d164cb2246c5811fa10e2e184810926710ab624c848d1ad501a692a806884831bdc3c940e398ce1e7c6324069a62a038c03482410d863afc39f862c848341e438780e3848201a49d58069048207840718a810d8e434c75f84bf018202ec1568ea681c7090403493ab0482038c034936d0dc218da120c069048224fc2e887bb04823fbc07180691d7e1d142f284d70e260e2a26bc5810be50e2e7f780e326e201a475f86d10716171c11186bd04ba11a426b84c3018e3e74032806f0d4d09062e887bb048201a2389c4df09b6312a37fc3e51d691bc6106818e8dc701949ae46e18d92078475f8fd5097d18b62e2862c8be73afc36885c704461af412e84690ab2135c0ae85f28c6f33cc75f87450e7e171407081e1042e1434939926c84833afc3a285e50e7e1b442e386e30446090435e927304ba11a48e4924d09ad17963c886e082e313942a980751fb5038e03480e32756038c03485d102e21d1c43492270f761aec36685c705463c7c322823482e3038c03485d102e21d1c43492270f761aec366893f054619142f285c709ca18dc15284690aba4934842461d860a0bb417f8b3a82e34f24071c06907ca18742d580e30de21bfc147871702e21b2485482b5015e081c91d82730e264dbc9d147178ba246ac37f870f8e1e01a2389c3f907e62c0a37fc61d0b56038c37882ed15e51bc6070870d0dc601a234ac6650ab1187674686f10c3a21ec03485c50e261b2437f828f0dde1b0c93984cf20ea4a3474884690d2a09e40f046ff90f63a6437f4715842e2d8a389c5d11d321bfc8d5870f8dfa0b443a28ebe8de303847468ee90de11c362e891aa8dff2a3481e8a608de30c141768a8a8c3b01a42e8861d1d7e4c5493987450e7e088c3dd86e704bd1876746861d0b522abc26d86df0b2d187674686df0b2e177c26d85b50c3a295a36fcab30ada2af230ec0691d1a187426f80e10dbd18762f085b30c3a1b8e75f82230e8a43ac370c6bd0545187655a861d157d1b7e5588abb0c3b136c30e46b7846a0b42161c3f30585189e2e386268d6b16ac07146af8b5616a455145f9984e17e4642464f8b6644ba0bac63f0d2104fe2bc84e502ea3f42034c069027e171436383ed0f061d0c39e862d84be05b610b8469099d01a609f85c50d9218b40b6845f24e6475437786e10dce0fb48698ebf097e3e7421b806900da193a0b6c13f0d9205b2316c0e1027d17e69728acc8aeb3a6445d8ca90d5e4592191c13b1b7e388c26d8322827f04fc2ba85488af715ec2e285f88aeb171431685d10f7615d431b83a50706337c84e463787da171491186f10dee017c3c190670bc915d61f684e50b8a1d643af87910bca18dc2ba46b38b8a06f42d3457580be1e0a2a4cd05213905b675f858d0d6904fe2c6816d027e160436886b51d7d1316262854908ee3c822a4ce1d09223552262ce0b1c2212146a9413f827e4c52228c189015904fe0b685c51d1a17442a487bb0da23afc8de90d1041a1acc2288559027e1d8c3ac8f9300d2135c2ba84c48d67117c35986b59d4e12fa106c1bf04191ace06084c50097010402581ae8a9305b42e286d10a92114413f80bb0985114675f90d1237a1b4406084c508a201a43a487270aa515262e285490b4e070413f80c10985116626f8b2285c727a42b78b1282db17448d585c505c64c1c8df876308b2117c1f691d50da23afc26185f3097e05b421b87270ab9116617187630ba2171491185950da211648e4855708d6132c27684bf0986011c05644598da246fc983816d08b217ce7ce84c288b305940b680ad01823cf2056c0ad01760092171c2e3074a0e0c35a845f1bf2337c23885c50a4a1acc6e5806108b2211c44992731d7e3d1414d86f71bf6179426f85f28d67337c29d45f38be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1a1abc40f06ad01261f7914f00910a4677882910f850b5e1e3831105ad15160d685450369017e31d87a70cde017c35f87bf0105155e3d382410aad1bce1f6828f1d82105c06b89610df21bcc12e47438f061d0c149c29324911f1e9a98b6a8f87046409480248f7f061483347bd8ea2288a29fc2f9140113c629f84f0883b172420e4385939a0e144e947b3918e44fa3d0c37913a90cb619692d6891f398c73c848f1af11e6e1f68ece8f33275c5138113142d1e5e17886758cea282a3c9c7a70c761474372c6050dc91d0e39e874304851b9637282ae829315a42d983ff0ea205242cc8cc28f1f05cc6da47578fd206520a4cd0d02921d5a381c70315991e1e0a384051cf91dee1c183a51b951dce377890a8d9b16c486d46bb860a310a282c2e514f5120617e8b9e82670c3409990e51f3e0e4c24044138ba21412117c30d08260e4c6a0807b0ec208bc786424b8d9a1dd412546478b1e3722125c6bb0496419c12143bd8c8e0ef497182f917291da614a84748ebf163c6e843bd87a60f445c44341878e0ef41a040f790d203da0fac41103e91d663a585a483eb47440fa91728eaf1d4443147538ea2330a39ccf95185d1cc68e88fa122e51c3e147870f04e51cbe20291888e5734345804187880246220bfc3d50b5616d41fb81870bbe0db40bf91a08e534a842cb43978f4a29221afc39706bd1c9e03d91ee8be317442f84425841a4cda1cec39d08491c665e087a3173d129e5e0879f17790a0e113828288eb103c7c043c387f22c9a1abc2271fce32d2128c1bb07de103c18683cd052a3dc4119823104ba01ec1ab82510d7e11d20c6c8bb22ca1b4c74c84a71951061e1ea818d078647743f681871169063674283d5078606348ee47178f3a05dc071c5d101c61e843d28c9288770ea49b78e0887130eac704843b07123ee2389cad903fe2ba2387c6c724711c0e3cf8ac88def2fdc3cf8bf88de31fbc2fc42cd836e0b348cc46e188061dc49ac46a78ab21fb230cc6191c6d1a86503856f17551a6622f865e8d1b2c3c2b989ea8ab7156c2b9856f17bd18b62e88a450ae618b2336ca4b0ade320a32fc5c5233d193e17382f1177d135e63684d682ff05fc73b46498f46193a27cc3f909f118fe1fe864888570e1c215448187d212021e1c5ab12850d6e1ad83c2874f0bb41d342a98a7e0aa21c5c3d9071510d60de84348b3f103c2cf46298ac2425a0a9c1530c51018e32f806288f7101c23d45078a4a141a310c7a31e5918461f6861083ef019c0fb461b89421882304c06524f517ce1478cb48b4b103c46942a18d420a822bec3f7193115e601a87dc84e70f94139455d87da1b1c3c14559917612aa2abc7a70c761472222c5ab07aa0db21c0c3810889062e45f818a8aa7101422f85c51d3222ec0ef81dd018e050c90f88bd0da61e3c2ae451d87d201ec3bf44d7a00a28da246c7a517ed11962b78abc888b0f54971442382163012210c0af038d10760958f2a87870e9c5ec82fd16e90e9e17882e717390d9638c8bdc86b70c1417682f916f50d5e12881d08093086c024804503a10d3e01d861a8647171484e910c85533e8c154426784ce007a18bc6d71c950c4e28d869085673c3c8c083a6854f29343cf8a4880cf019c98a427f96461e7c593427184e21562115c27f091902b606580c906ad01a61478ecf264e08ac18b818e80cf01a403382a7015a457c14783df264a4c9c114c5c50de102b61a7915f051e17142c69325041a08a405642a780d2019c204828f07be174437b8ecd1dd21b4476d80c106460f341538313031e0d6a153c4090da20a3c19190f307be0f34153855308be0aca191c6d11db603041ef828f056a492c20481bf03da25840c786fb069e09748ae42a7879a42748798595054d0ace2e2832301b63be42ae872d1f260acc76943238b8a3e641a786fb269e400c2ae42b39df2448c2ae42a78b8a135c2a9872d06ca1da4234855484cf4d747ab423d8ade30da036c4650cc61562033c0690f6a019c191806d00d208f4133806508be17141ef8d17011a16047ba8f9d1e7e133c159912719360e7c764855907821c0c3ba834084cf0c8c11e806500ce01a41ef927b01264d749ca803d056e0acc15383c7242508f60338323047a01a4036847108be0f0c00f826709524f9a133cd91248e099c2ab863d20150aae2c084b70556491a1e1c3c31c3237ac1e482f116dd08f62e2823c8787137c5b74323a3aa01b2155c63d012f3d7c939406d80d2019c3da806d09be136c47e82eb17c101b603380690f6a1a5c2e2809700da0aac11e801f1b22355c7128b5d1f3a12140388e18855701a4033809700da102c2be8d90854f102c68b91bf074e108a11ec331115e133a0b2c6090d31025e0338d470b8a3cf401d8f51012d058e2d58439149d01b69378d170135019e0b1806722a601a2033c06700d20f7c0b18423081610341e183c12486059403686d1211901b67ce806d0d4e1a3446592731d7e14fc3a44165a3aa019e034816300ce454c03483df0846102c203823d00ca1b4479f406780d2058c8a980670b8a01a41ef81630846101c1e18d47054e0594042820d01590a9e104926480cf01a41ef81630846102c033939526b601b436882a680cf01a40b183df0846101c2058d4700ce4b040458153015909c62758768847b1714155823d00de) (ReplayFast.packedGroup 6 0x177c8d191a110fa01643f78ead151a111474293a901ea252c088809f000d0a4e0338806842f16ac2d48a84826702845798bf717b6085c35a8a8d1d1a04ca111c06706b504ce17d8b7c81ef2f1c05080f717e604cc14986f682672fcc57985b5142a2fdc26f8133151a46b45be8067102e1b5a099ca1503ae2fe411181330a622f440a480b684472bcc50a81d717f210140dd8bf709be1a4c5f485a927aa1e1c8d08d2317a202dc0a18222852710343d593dc845f137c5f34223818e11ec9e18e570eba3c548ce8fa30d4a23da10bc48d17b503de0508223245e08bc75f873f0e8a17440fb846700ce03dc363825f03c212fc10b809b095a1c7a121c447238e46a43a08083097d08be1f4924f0e7e1d142e892210dce1b141178863061a2ca41c990d3042e12fc96a883d0e3d08be1f4924f0e8a1cfc86985c50e29088e1ad925504450806103823f0536244c368858f1c5e377c3188201100a2254358869b0d3a09741178e310cd605cc3c8831f1c35088e050835b122617440fb846700ce03dc3dd858f0cea3a343688e2f04461c445ec8af102fe2a2a111c597110e20e42e58cf31d1a1b4475f858d052638bc3a2873f0446169c1218e3102721c146df8a1317b20e0454544678ad22852050c4c70142119c5e38bdb10a6345c340cea910c5119e0508bc710c221ac0508a1503b61bdc23388710d023a3436bc1f710e21bdc36b887d10b22a342d58ebf12261ccc94d8be890e315a45f746818dee119c34086d710df21f43f7886790de2a3236bc59709be2a2c82b8bec8d031b5c4314467837a1a04033846710ce16cc5fc446787ba119c5464681a13a1a02437d1bb16f9218e4318bee90d72fcc43046d78dae0862433d1af16f9218e3b5800117f21d445e848618142131c5ed485d8ed6215e00083218ea230020f3d1ad027b137c61140a1814204f42e784c70642302a09ec0a1027a079c6138c23006e16ac54a4849984e1e7c61141e78142131c1a58c0a827b02842638bf3181504067d0813d03cd028608080a11092214e1cf8d3a9093131c424884f85e23192425c87d0c51212697d80a0908f1e9c43448459716084461445118a22169a080c0a103ae0402421c9e1235e2812080c0a102024bec1ad483d8d1e114a413c569145d208e7b68d688fe741cc38f46d998ba159c62640a18142131c41388230fe6319c2d586d8907716cc8d78b9e9047208c3f9c8270fe520be2c681e2905b158455e482788163b223f9cead1555028626380a10fe6209c5f982f11591209e1a587f3904e0bc43f98aa8904f0cf436dce8d06b51b6601b8c648daf102c1c89281236d140649a8ac888cf411423381d488431e741f493152452129a050c0a1025f1e74097879f07d24c5491483ad85ce2ef2097c79d07d24c54914864e8143208c1d680a10a0204bc0fb864e825f0eb40978cd910fa1fbc8dd83ad025e336443e87ef05e2292c6418bbf084244da280c3ad025e21a407f8cd910fa1fbc8dd87471d7e2f02097c12f270902862e685ab036e06f43b885b30806140436d93850b4e2dfc9dc85df09c21b6436b887d20da1fbc42c88270e9a3204524810b038e463427f80a10c6639bc416482783ee2ec236dc501080616ac3a38ebf27662dfc36b8bbc8a0316cc2809385235d14062d991af025f17340de85a709d2157c09743ad8b9a06f484e85a709c20eb4033864e875b019c2d581b70ee216cc2018827105e1a845bf93b90bbe41b436c86db0dae21f450289330fde216408581c70a0213fc05887230c660eb2413c5b3104e46ba417c0371751209e20185b30b5600dc8dd86a70c59208e0e187f29033136c8d648138ac23062407c0af1e6920263d18c268dcf0fa4404444d8dce4b3410b808308990e0608583811799203649a8c431a1a2b02405c50d249d131e17684c7178d20263a38869249e1eea263c2ed098e201a080c0670201201e17c8b7c900715845f447ff98460bec5c347f38b9a06f407087fe898f03842e885cd083606f43688ebf098e0a4c39f87450446016c875824d278104062e885cd037a1b4475f80e10fe6131c0808fec90032eac2b68ba48fff0fa491490d3249e078428687f780763eaa3fac5ab0b522af23f9c5cd07d206f43a38869244e42749de92cd249e1eec35c9195048624523f5ca7d1a1a29c224ac57323490d662dd814b0ea20d62249d20b21e90eee15687ea82070eec0814487801a00240bc42ad890e0ab42474487890e124c24a8d6e8fd74ed46bb456b8ad6321a2fec17b0bf9154e2dd85528fcf002409b45fda40617f23f1c79d27c11f7e39e855c84bf097c10b93c4831b0634419466f8f6a23ea334c7a70c7632cc79b86690cdd1b961f7922080bf1e9c31d86e500bd0d5e2028e99117632a496480c70286464c92883568fbb1e7488940ab815622723eccc910ed6442400047d787c641c23eac5a507261f240c2913a8fa7171410647d18b4e13ac11b46b7a27609743a286f904d915ae2b58c70898f0fa42634645872a0c340c2913b23de1f242d2418587d2105c3a2818485a30b4435c86cb0d6e0a8c39f864485a344ec823825d0e8a1be416847cf8e7a1ada0c2c73f030a08d478691c1046601ea226c44d097d188e20d87c6830b188c8e081848f8f1f1c60f47c98d721b2c0c2419f8efe1e04320819e8f7f1b2c12e46bf8092)) (q (ReplayFast.packedGroup 6 0x47042c7916319e6093426741858636061c03186fd0b96174413284cf0726118c037818484cb165404d86971c6235647168265059d0e4e7b786fd0b96075c8e083a90f921ada0c2c063044a0c6c0c385d10e6e0b440c2858f076e05cc2d88dd1159e052c0a3839313dd10ee11491d484ab1bf4939406f9d56098a031c5d100de1eec21d8e370b2a11c418d818704aa0d2420982bf09463f5c9398e2105aa018c6fb44a38ba21eec21d8e370946165221dd36d05f21a8212ac5d100de1eec18d8187057e38dc2ca847104aa08fc21d85310a4237da298c5d100de1eec209831b030e0b5493945219fae0f24710443b8ba214842ca42558ba201bc3dd82251c6e165421d83a91c1214c4063855504c209546af86e31bcd155621c8d23234610145aa45318ba2148603787bb09474754209406fa1f201bc9c285d10b1e38dc03780ff044a05cc9c285d10b1e0ace6e884a307e9099e4118e4880df1744290831b030e089439b90f91d2a099c16a8ffb1dc201bc2e29273041a4ec2133c31b030e3a5429082b304ce49cc26b42678ba249cc06d859501361a5c1338e2d1c623564167c70713e90ace18d8187059e3a5439b840907ba1bec37a825d0d521b2c02882b3046d148687c831b030e3a5429082db1dc24672290c31b030e0f7429087830d521b2c02885c50fa1148618d81870e8a1cfc11b4135826a148223dd2dd10f9119e2488e0e88cb27743108a2887eb14943b58001073b1ef4526439787d21b1492787450e7e05448e0871f0d0e09720e4c3db0b56072213bc5d104ed0616186818523dd0c461e38311046a0b621c9c30310850e4623289e284e309c42aa431f87ba0e72174c3e90d8a493c3a2873f02a2470416d871f0cce01ea112c31b1dd2061a100c62f0d3a089435541878402061c17481d717e60a9a174c20121f2028407b818705d227ac511921b14990ba607b8525072608020c3c1870f3a08041ee906f014203dc29281730402061c17481470f3a15a42e888690ebd0ba65f981d704fd061e07b8201014602840c342c78b96169a0c3c56907ba0b1c2008ccd030e1ff446282e9080e0e4423d91390e8e16a42d58bf303ae41142808abe85d30b1c292817317e60ba443487ab1fc6100466687fd118a061c2d58525101a2b32174c401199a1ff446281870b52051c2b485250ba2163c6eb87ab19023f1c64242c7a1f20b1c5808149164d0b1e25c8bf303ae15a458a85a904bf119c591420181ee028c050820104be0ba41fa82c70f3a1e8c29289eb149a1e4c4348a23270a0c7c51e42c785d2097c07b80a3014227ac1cb82c70ba21b9a163c525270a0fd451e8a4d0b520b1a1cbc0f70402211c29287a708250ba6517825f840203dc05180a1245e0fa492786c50e661d143a3873f072e3a3412f87f5030d097e12f82e8872f0fa49278747072e14c40c385a905ca2eaa298c3e9249e1d1c56e83979616061c177c5a918a908061008a49014608041778a2e86030e5c517420186b603dc29280a3014217442b48e8d12264c5475f923d04021e7439982e9030e16ac2d486af14ce0c0455d42e985261b3443e87ef10b214c41748a4f222a2b52298ca5525362c12108cae1160a084452a447b820a10042d88525030e051c2cc8f8d13e60ddc3a590c31f4a3c32097cb230f4a2c2a07bc47b0142028c07b812f163614c42ab879d114617fa2abcc890aae16ac1114557816e2b0a298c0f7025e14c40eb85fe87271eac1c9453181fe0e4e4348412825f03dc051812f072611ee5f980f6872703dc1c9847b01463ab4185893f0a6216ac2d48abf24d22aea298c06704462b242da92090ff21fbc8dd8bbc88f711ec1c9452b854e15bc306879f19010d4e2da860d06a6135a263c4010b6a077c69187fd0b5616a44628abf22d22aea23dc0f701462fcc23d44ad8106130a23dc47b025f0c2c097447b88f6123691390a3213911ee185848d08f616a49b4447b880211ea1a9c35323a9123603382e70d4111ee23d85b524123a6443d859709b6137c635447b8b6a475493980c70da6077c74c87fd10f623142cb916509be320a1c9c0f7014602841c942438abe4814121868c87272fcc1c94467862e2c9a1c9c2f1164503de07b83b68703136c2f240f781ee08762e283e9245a1b1486984bf249e078410680470e7e087403280a700490a4e2d585a914b1088e26f81ea826716ac2d48aba81ef088c1db40a3800e2f1a007c56d09b61772003c0f70142001c579800f0cde214c37b8bf71d5a2a345fc85ab0b6a137c9eb85e1235a21ec5be8e9903ee14ac964400f97e604cc0518ead10a62fbc5468bf9243616ac2028cc317a2003c8d040a3814604ce3ce88a30ded028e756893f042e16d41cf85df10f63a644298bf9080a330c964874b0286197c9e18ee517a23424935400781ee0284099800715e6028c149879d10d2200c5f7429397de15845f48847124a2fe490d8bd081470a4c5ed4007826602840038af301461e744348bdb17de2fa41fb87a317f21e4c5e8831f829648dc66b40a381ee17445ed8bef014616a439d86e717d1028e1fb85b503721c048d191a102962f443c9892517f22fa43b88cc316fe138c3a7906d01460a6e34f86dd10562262088c8470dcd027e91086e6800f04cc0508af30b6a149407b893f0aae254c5ed8be917f20fdc2d487a31986) (ReplayFast.packedGroup 6 0x6ac1e0830f0a46497c020818e811b00ac756802b07d204a40464125905a2b0a08cc11917650236015812502c605e45408073030a02349b84185805601cc092816302f22a0435a808d0dbd05e69b383b70d6a20b20b1cee915d20bd456c412580563ab4015915f02c616d4015807307d2035c0bc91af0fea2a7c5368aab07fa0dfc092417982c629ec35a8b9e82c700ac1f48ee902522b3a0aec59710fa1fbc8cc8a608267165c2ef84df0265035e186839501ad04a61cf8f8a823b1ebc64041198ac22eaa046c08d031e475206bc0d7258902b6056828c80e700ac039839f023a24fc094811926e2117c10e82aa823300ac039839f023a3ab409481190b6a0b44555883b24c504a60398377005604747568119025224fc35a86df0abe117c090821d24e63d7c25b41298b6a0fdc015893f060a049410e8132824b0db41e982ff166904660158073073e3ba408c411d805601cc1ca839f06ee3ba41db83e91d5a04742af8119024a04b49138747035e148c28f8d210c8613a41a281790782426416b41258ac220b49b3863f186d04760158ead073e0edc2d8839506ee0474092938907fa052c0e791a0824b16c41fb8445153e16c40a5939d0af904761cf8ace82332c2c088c2f915d103a60a5857c80e73ba4015811d036606d408c812901d20fa406b807302ba099c42086050cce26cc7de40e9805604740da8125036604447748187030a357c0b180e901de36cc15e8d9a830f457c01541858ba2230a0b1c163044a0d72088c11d1dd200ac0da83e903c2035e1868eb302221f0a039c17901ae01cc411411d9dd200ac2e8855f023a061475681ad0422061c8af87bb1abe0984704418795b6061c74d822590fa1fbc04f421180563ba40c281e0835b24fc09692270e8e06b41a1848722c1078620b83e90dfa3dbc0f0825905b60b7433883c7052e1c9a0f0c417035a15141b4848722c60c449544185823a00ac2e8840f061a3acc1f4892502221f0c22d873f035a057c2c584711d9206120c3ca67235e2cb20c2c30d00563acc08887c32552009c9439069081e0afc0bd85d103da11d44cc864d04663bec3b087bb1abe382443c8df6823b0784916409f813e2cd2088c1c10ed1035e7de8e4900e605e4420800d2155027e8dd8a6c805700ac033831b030e035c169802b0ba2027c489938519e5035e01585d10636061c03781f707ea105c06b8067013e244c9c28cf30861027e489858e80df00ac037831b030e01ee14786d10dfe1bca037c02b0636061c11285d100de019c14786c91d220f9492789130e1e0cd419d858f0f1d01be015831b030e1744147923d1d7e1b4433c873680c72dfc6618d2326064682015c063245e018c2e8806f00c60c6c0c39233046e018c91780630ba200ac037c3e917e6027a015c02b00c60c6c0c383e917e64884927922d02421cfc0a891c100f604741598a2f022241fc197833701fe01bc8a183f4822317442c7864d044a0c6c0c382bf022206141198ded07ee278c2d5844523420924412418582e61dac1fa8dd10002290c50f835108c9047610e8062822308944f5402b80c648bc11281851fc60444015856900c60c6c0c3811d270a1a842da83f707a6093c11e862706a50616088802b059e018c9ce85d1044a15bc2b4831b030e04742da817f07ee093c54f8ac3157a189c373411d84862c6a088c2cf005615bc03185d102223152015c211023a05fc031831b030e00ac0c28fe3046216a439d8c84830b1cec566402b823a084416780630636061c0c28fe304a216a45d583d3102a30dc01582f30871094618d818700c6084408e8231a346031c17441858ba2061408887f4830b05fc9ea8a9f005629b41798a7a823b0b3c031811d0e76319a08ec211059e018c0c28fe305de04720c2c2cf030a073e2d58aaa830b08449ea872f04220b3c031831b030e073c0dd83e71fc641fc08e85a918523144927812104a2103c186873f066e06144cc411da0fe04747f19207080a1e1418d81872342348c6618143018e1d2c95c8025046208741574231881e08c41ba41cf8f0a0b3c2e886e7042210142da82cf00c60c6c0c386af0d8a177c8d08b7f198621f40a186d30e961fbc8e08255039e0972108c21120fe04747f1920707ce018c18d8187249e048439f8151238201ec7558614842308441128b2700c60c6c919818684230b3c11285d10f0a1b9c2d982930bbe21f43f7821114c2445458a4301a13a02da167cbf300c50ace2d883b6855f174401182af185630a461885a90e5d0abe41f93d50ffa16a44628c511a1a315a132cabf24362a6a0e4ca9903922e2a12ac845153109361fa8a40830b1d94786406380c61e74112831b030e174412681850602038c09783e910d21e0409086b90a3a0b4437c858f1c620abc38481731ba2051c0a28c3a849b1e74434938505a214aa11bd385044a4814306840506a5048630286070f7d018e03183e9277a0c6c0c381210596018c91386a900a20c6c0c385470243018c0908868830b10249ee412180c604842e886e721f2123407f81358ad20fd2090c5d100c6489c35c86e707ba4ef43a382250636061c87c818501fe1dac0b98f8f02420acc02d8593088e08dc230928f099e063c2d08134830b1234031c31b030e018c0c2938504aa135a0c2c31b030e018c2e885cb0dfa3dbc0c282d10faa))) (q (q (ReplayFast.packedGroup 6 0x20e45748e990b6a0fdc0ef80c7207a22ec17c80b5037601641f78185101617141db8b8707a247741bb8e991fa62e4c5e092e916f9061602c85d1030a0edc5c38fd307a20bfc182835b16662efc1198b90824f049c0dd85cb259a0fbc0e8845d277a17d210ecbe3068e31ca108d09d076d035e1fc836c816b089410e80b501ae084411e8c6704631bac118423d818e1b142d58ca90ff22e7c3f790ed275d08de202840117b908ce8b286d308d908c636287a70e41035e05a8b9f014a02d41128031232e08742d58b0b233246bc8d687ed0fde136c74c88bb01ae0edc0aa8c66844b02d45cf821d016a08442da832b18c9084605a8210843b2aac05ac0b5014a0be435a8ae88207040c6444211814a2c2a0abce99117605562d192c8823701645c340e986f203a206cca5525ca2c12027c04f21e21312052c0a5037a42740de800b0b9e029496682c7086a016408d889d0b0e036410e90eb19f640ea08dcfed044a43ac13481bd058e13a495d84190b9e055c0aa84d50422034c3bb811b089108960de85cf259a10d410ec2a50d9612fa108c60f26ae40520a7c6c50cd1002e00580a5037a42741db80ff07c6417a005c00b22960292005c00b014a053c10884db0d8a47345d2421180162fcc10885ab0b621784443883910f622ec0a78059170e0f645e08d0d173e2e4c32482ed09f2055c3a582ff16fa0ddc8c28b34842329ec0a7c00b17e6053a0f0c52503bb033c294414f801602940a784db05f207268e78c4c829f16c48d682f9155504a6555800d835a2a7a005c0a9001616c4292800d0b563ba4754812910c600dc621400d80163aa453882fd1885002e1a480a5037a01642e68ee9259a0d6c20581e300160034227831907c60f3414c86a3097d047602c8a948207159c63940aba69202ac0a7831d048902ae20a80191e56045c27e85a10205029605481c903ba029468b8c54814b02940e481dd01562af45d585b1235e0cac08e93668393072468b81dd1dd22f6c1738b9e83bb029477482ed16fa0bf497d8bf6822b21f43f781148393029402c81c9015616c42b08629235e21f43f792e5170d02ae05583b6839302940558aab00b2106c1db85b10ac218a443e87ef016a4b94092d1af170d04561768866816b0be453d40a5814a02d40928d171dd204542d981c9172e2f4c8dd91ad08061fb426d88bb095631220e4c2f905da2dda08ac11518ad049605a80a5024a16cc0ee8ba7039246b20eecea903ba141c5c641dda3761fb445d8d0d186d049663e8bad0b624e948d74115975a0b945f540b5957a02962d48115014a04942d980b525ca1fb43f788bb10fa18a474d85e11dd2072468b81dd0956100c5ed41dd9a2e4dc20e4c3b701fe0f8c26f92291911049602c81250fde21f43148ee90392077468b836483bb0edc07f935e8393016409287ef10fa18a40e485a903ba345c63341dd87b22ed45f880ff187a0a2c683830907f60b320e4cc0d1a2e3072052c115036e16a420d83d51dd2028497281130fda1fc43f788bb103e20d443e86130c520edc0ac81c90ee216cc1fc8e65113e33e42f085e306ee1d2c32a855f0e163f0427088510d3e0774208836f060e20a405282c10dba226444d87c110aa0a743aa87230651077617c82ed16e507261768bf8824b4b946858b88822b3aa40e481151a2e2aaa08acee9014216a456685b3024a177c43d887d117604540ee80ff150e2a7468186e083bb343454f41c99dd2106c53741b5873646120d6cd0d1d1e184a0c3c0cf159906163dd877f0f0204b63208322822b1fac53b40cf8ea22a7a05acee9014101ce0df84e9058d0166015818519a602d42d58059063601cc0508a60816b06143a38059063600ac096807301ee028405a855f0ace148c2238b0e816b033c18d805900e6028400380b505ca2c2a067c31b00b2061a05ac31b00e6028402c8185000e437425c825e80b30c6c0398007030a03dc0da80b500b2033c172802b0a4a0452067c31b00e603dc05a80590ace00ac0c290ff174902d618d802b030a334c0da8073000e16ac2828aaa80b30c6c015818519a606d44928073000e100427980f70b6214940bd8d230bbe4684067887b10fa052c74c87ef035a0b9454c81c9275e02d402c41ad805606146698925035a29c20dac02b030a0e7c68883c120a504a60948b92830b0c6c03980a1036a06140158ead14c106d618d8073030a00ac75681b5000e07741728aaa83bb06140158ead14f5073e17686ae836b0c6c039800708020fa40c280f700563ab43378853035e44f43fa831b01ee001c20081af0a4a049426380c72342050c9e18e5710ea462a0d7c525024a1fd48d0814b153d06b618d807301ee001c20085ab2342052c5c94185863601cc07b85b10a4a02840d68185063601cc1738006830b0c6c03980070b56061407b41ad979246bc18d818780e6028457441858a4a04649b44115a1fe1b6202cc1df03ba016407a81150fb60ec44b6814b1301058e2f084df177904a6622832b154101ce0158ead1dd201cc574807314f61ad40398187173d01ce0398ee905f2061c585407382520e5c03941298252058c35a8129825200ac0bc915f18c905e62da832a82c70bec56441298056457c55540d78b8a062c268845f189d02360b38a9e80e700ac03983e901ae023409692270e8e43a41a19383068a) (ReplayFast.packedGroup 6 0x1e7498a82e7094d0a36146879d26090a361e78bf304d20a345fc87a317b50a363ce911304d22fcc38c828d0b5646643f68e99207a1e74914930b052e0efc3d18b0b0533173497e850c852f1e7491483bf26164bf428685cd164d0a3655587a315990a0e8cc92e5175909ce1fe814b11de39f2134c79d02ee1e7498a81d706b61e749154267988e1e7c62142618ac2236212fc307268509768e68c4c84b31e6412a8422826304c46334257805628742e8858f270a04ec51e81131b7d0956084810d154509465f480a309c62562125ca8f127229fa11ecaab159a0e1c06b42378b5e2c52115ca610b5e2aaa10ac02b1439084e2d985ab0479077e1ca8272833f13b4115418187da067c12583ed0e8505e63cf831682c70f1c19641558e021e5a098c5250e71043e2668364810f1734043402d8b9a00b2083d3650bf903de26b857081c7038c65540b187ee08da056c0a3178901be0bd806e814b0c6c07b40078636001a046c3c706c5021e0988180805b06f41f8400f816202342d58087014a003c0168bf307c64ef42bd81d7015a03fc5728bb117462ed43bf878109be111c2c384050e7a1ae415086ad258e016a056c02d010e003c04681d70b562fcc052857b2732058c43d88bb10fa016405887ef020e05e474c8bc102aa02b2083cadf15c6203c12340b18162021c016857b176502c6007802d02f2003c0eb808d11ca21f43f7887b0ace02940168ae9015b3a647e9808d0b5606dc007802d00b22e1c49b8bc11726422c1ec93bb048e041c3b884050f1232a41cc8407021e02c424986d5015905e65f98bbc811b00b400780871a4e29ea016c00f17e6021c0ef808d0b5600b42da800f03ae04fc79a80af275e1fb43f7887d0bbe0cac649815719110236046800f010e349c08ec2fd159100b6043802d03be16d4007832b235e2fcc081c57b020500b6046800f005a077c0438d2715920f8c08e81d7159904766939269151a470c8be8a9f243615ec07f402d801e021c6938ab3001e021c6938059005a047434b8ac902f229b208ec00f010e349c08e404f8abe0ab2016cfbb21ee347410982151e8600b402780090c0a47da0efc00f17e60294591800f03ae003c0438d27014a057659385b302370cac5304087810e2eac0078bf30233021c5de800f02320f840ef85a9010e088c5be916f06062cd208cc08703be046c12a825107b24b940ae87ed10021a6408c4255810e077c08d800f04a20f640ae811906162f02128c08714f5093e1ec815c83bf02945748087810e02365f9800e810f021c046818b89be3202046c18b011a003c02c8049010e0b9c1f08be922de4f1c5b0418b810e016460c408d801e2fcc00781d7014a021c58a85b5011a093c55d91bb235e062c0ef87ec849f16d41958abc83bf055c34c8c7883170cac8d684db18d5023655f832b1905021e0078bf3011a003c052805903160bf459181d722e6045c76a83e31926077c2af8561016e117c30584eb086e021c92341df8b520f8c9b48bf722de0bd45b7415382a606ca0c5c00f014a01640ef82fd16460f5c2d48ac9233205743f785611912062c0eb8c9284931eac21441df98462bec2da832b152906be05c8256811b02340078bf305fa31ca0bcc1ff0cee3782046c00f011a05e45f991731daa045c0eb84db0b5215b42da85db05ea21ec45d8e9907020f842e881af19524b248b280c702861b4c0ef862505be162c89241df85ea0bf45b741af97f245bc5b84179801e2fcc007808d22e60164024856d07c216a405281d715f6003c05281df22de1a5c7098ad90e26020472381a71ac1023600780a500b202342b68561161e304c124836a811b003c0468bf300b202942d4817907ae2acc394815d08b102360078bf3011905762d481130485023600784db075e16a426d8729001e029402c815d04a206bc12a8ac909b616a42da85db10f60f5c43e8881109a1fbc1c08729001e219c20484db0cbe1154127809f22fa02320d7c4db0b5216d42ed8881109a21f43f7887b11763a641c0872904aa4b24561878b080a136c0d7852f1592219c8be824f14d9095626d85a90e522b32128c4db0e522a520aec5a909b605720bcca91182205e457b424f810219dc24d424995664b943f7830b031631da122ca5b0ac22962121c5b508f6177a11eceff19b9077e5938b2315e613645874127964e1cac58d40d78b66035a05ac5611901003e0078b9f016a049c37281de824f049c0078b9e824f016405a800f03be06ec093823d213a08ca11ec3b70c5231541e28c4d0db24692093c12703be0294007919710f63a6445d9209047a32a48b280c70da6421445d91650da61e2c74c8ca9018e1b1439c8bdb09a6464c25f8ffd0e3d08f60078c6684670fbc92786c503760c8c1da91b283bf003c17e8c64830b0e6c1414127814a2c2c007c0b5001e06140528126830b029405a82f9001e061457483f70b6a0fbc9de8225078a493c39e811b07a20bb411988331d32077c0638b7d174a187c26d93cb076d08ce17682ff0236184c5e08b7d17262cd40a8846c844b0be4112400f85f202d400783ef24420892007c2f9030a029457483f70b6a02d40dd83ef044a003c4198e9903be031c40585c5076e18a45d5400f8b6a046c176861305fe2eac5be8b35172616a400790b1174908961828bbc830b0be4052887b110e)) (q (ReplayFast.packedGroup 6 0x16ac08c8a8713a2466c541886f092905fe032800303ee137c02985b50bc221f43f788670233040c00181d68207019400181f7001e02d402981030b52085c0658be4820701940fb800f09be101405185b50bc23c8c43e86d30fde040c09d811923a60cac4fc4119814617445438a8513a249cc2b7810d0b2a36fa081c06503ee003c05b80cb8fa64cda001c103016a137c0b88053142a137c03284050ee2028c2da81b9001e05fc3688a8d239a16ac5f185e119821ab4791856710f621f406580c90daa4684001852d09762142081c0b500a6040a001c7ef07b24eec0f880028207137c0b88103023216a4507417180ca3ada08cc40500ca462450a410380ca003c0818e8d042d040e032800f09be3a3403285b50bc221f442c887b02ae3afc3998251151902d603d8053a07a1ff44628053016a16ac081805300ca49a41d641039d1a140205ad03d0ffa2314032805322ca1b4c0668e8b0e9649a49b480b50206157c82e85c5213a42140b880df8382037a081c065001e1b448e68102816b01949b4903d0ffa23149348e9910f610042da80b50c5a04640f5854f095631e20f5c065095628fa08cc0650c5215a451d40b580ca003c05a81f680a740f474c887b000a01941788c25023216ac2d48acb190605fc525849518ea014c3274119a07a1fe43f7800500ca4da40f584db18ea046409f8f35191602bc2b48247149605fc5654119800a0194641866d023215840fb41d783760c020c0c00500ca27945628495027e2ad20bfc065030101ee5fc8005846205fc002806500f60162002c00518460c140eb42238376172c7b782c708ba456a101c39b01c5075e0eb8005181505fe0bf800505da028a0bfc0050142075c585817f0b56001405181d700ca088c632417f83ae2aac00281d71816053e0328e8d00b1044603285af04d902fe0328561049d01d62d480650c52138c2b08fc880e702fc1a6401380ca004c007402d80ca08d2002c02d03ae01cc03a8111040600140bf814f04b30be45de417f805a01cc03a81d70222001417c806514f605fc5744005840601cc032802d03ee00144328ac8840700b40eb807300ea0c140884177827e2aca088c065155621948e98c5d0fde21f424a813f189901d60eb85d1005a05ec039831b00ca04ec03a8387040605dc086856f1b8e09fc3d38111060a2b22101c07500e6080a03ac31b00e600b40bd813b03ae0194555825926da235c6e384df0f4e3192039c065005a075c0dd86e500ea01cc13382610ba62c8a133c30500e909862d7821080eb00b40eb8e8d173e01cc2e983ef00ca4ef40eb86e518ca137c58582e717b601d424a8597189a4d8c3e791c680eb075c43d8e99107e0b2c6174073863600b40bd83ef0376099c743402d80ca01cc03a814f005a003c50382fd149100b6039802d00eb075c032807503e6080c007825785f2281a101c1f71d7e0014399830519022b2405a88d883e701945178aab18aa003c97281f702fb1fbc425407589ea01ce032817d00e6080c0328005060a2b2435a8b2280e705f403981d700ca28bc5558b0b001e16ac2da81f7000a319426f80750bc105f6039806503e63a3400782ed02fa28520f9c1d700ca28bc0c0c5e9001d01d643d8e991fa60604617407383ae019403a807303e6019c101c00f13d61ad44f141f383ae01d40398065076e07cc4f18305001e001456441f380ca095c0078ebf0e66098435a8b1480e7019451781f300e501d618d86e500ea0194746800f04e501d637281d700ca2c2c62a826918ca137c2d480170cfd01ce0328aab161631549b3824e805b3afc39e83ed277a10642e781bd00e6169c2c6802d054a11441018075251509fe6dc8dbf25320e92139c30505f22812136c30514bd099e133933681c71e6c071426983760194007933722e6099e07e82c6846b3a3400741f380ce003a0c1c065001e27fc8d789d682ef0be45d5411180ca05fc088412f80ca2bcc35a8a8c82430cac50340e3a642089c0f94069851e0f7c20685cb22823dbc37e80db1da61af4034890704da3c4436784b2812715a41804065851a024c0c18065025e1c5c05040938306174404980e30126060c032879d0242137c38b80a3262a40345de41218126060c032879d262a04843d28bbd05ce1c5c05141218126060c032817707d21e743bf873f02424c54434802b04ce0b9c05182d10c8a08d41db93670f2a1d2c1398c2e84cf060c5cf417798461e9460540938f3a48b4049818300ca20246054093800a1e740bb873b00ca028c81e87f90fde024c8dd86e51529023604682e0830709a4133818307ba2fcc3ce827f084e00aa134c267030610845f98267030600ac756870300ca1e748dd87ed1d3240f4051831f05ea1752133c40d03061e748b5802a830701945f981d71091024e5c380658ba209a414680e3051a09a43ce829d0e060a841468269053a1c0c0dd83e30f3a0a5c3bf87810d960a9c18d85b500ca4bfc133818301261e7c191910a81270a34134879d262a129c17e8c9280cb09a4146879d052e4c5425385d503fe0a9c03e831b053a1c0c0248d4d069e024c0328682853b0a3413483e30f3a0a5c3bf8733054e474c14e87f10baa207c1c592ff04cd0a8699a827e852f0a5c3ce83e323860a3413485d5053b0a34134879d262a0bd42534297851a09a437b828d04d2) (ReplayFast.packedGroup 6 0x5c40dc4195803206542b78c81003215a40fb817b05fa1a820cac0031dd2065459181951d1a06e617e8ae8832b04b40648019032a02dc2d98019000601940dc887b0a9e12542cb84df18d6112c21d41b98b8a019432f846b041a10ca0cac00300ca24e439781712596051c2d484df0ff630d43f4917d032a2d7a0bfd2b52676471a096c17f00060064096838d0e0201bc1f786c5249e01249de873d02a2064c01cc03922e5064e2b981c88073145c27981931bbe38bc01c8e3082ff006409683ef249e05fc05b801900de08ca0bfc73300ea31520b3c06f02f6032a096c1bb025a0c040968005003215a403281618ba21eec30c412d8032058405b8005003201bc0dd85d10f76463c096914c82c305ec292800500ca17443dd841282ab1014001840f0b6601bc0bd80650b52153c031887b044e1532064c15517e603220aac00519260bf40018005002e2f02009c6ef002502861f0829e805b0be44fd40198006005c00c802d04ad006600c80a1023f3a4c00140a1805a28ba00cc019005a292200cc0a1003200b40028a2f0a060932050c019005a00ac50e84df02aa00b40dd811f016e427401689eb005a0284001801709be281c1eb84090b66019451e8a230b52059c77e411f800a0fd200cc019005a085200cc00309be00b40bf81b9208a140c45691d10172058400c811f04ed06e626f802d0056000c00b8049140e06e49e389f683730284016800322fa27aa0bfc4df02ab001403285f082033ba400140b18da23b6a050c02d016101ee2838b00806f001461340138b8a421406d817e80171b1c2ae828f26424b5a003c06503ee003a001c00b000e05f4001400b80060cf4003c003000e06f403280370b66002c009807b213a02840fb8bed150e0cac5bc40a180ca002c2b480070026000c05088651516137c2cb887d0fde001412580370b6601ec11c886680f7001c00180a1042e040443e87ef23a601ea080c00700ca153c11785e080f7001c546401380060d2c36d400b800e28540018007006e16cc009800b00ce0014340400b800a019400589f914260cac4e84013800e000c0098a130696000c0098154806f01ec003c1b917e6001c0bd8003037a00dc84e810105e24172080c065000e070424a8003037a00dc0dc834b0816040420185b30ee202842ef85970b3a16ac26f8ab107c6473479a85010da2418445f8a7904be0f3201bc003000e06e41a58101014207043fa80650b6604cc2b4854f092a05ec20180370d8631ac63c86a723a50706001800703720d2c08080a110f621f445d87ef126a474c56441b98006001c08080a1037a01940dc81c1213a0edc432856902fa01940e7859709be2aa404382e514f107060dc800302fa001c0dc81010b66000c0508065039e04cc2b481c0839f21ec43e888711761fbc41c893523a61964554417f899e083423485a70c4a13ac256400782fe2fcc0e78101000e16ac01b8a48800f001c4f181cf82fe019400780031a2e001c0808ea903c607dc00285070ed6000406785ab006e310c0608bca83030014283876b0002033c0118c3682ff0bb4003817f0202000c4eb85ab006e28b40bec5cd037a038497e92f91015043e032800f010f0014386402380ca05f2003c0030696000c08081bd000e02dc84e82ed0026289c19e85a9006e28b2003c003010e1494001810105da004c2e88023067a001a080c0030302043c080834b000a02840de909d191a00140328865159904060878bf30302043c00180a1063605ec08081cf03d721f400280650c1a165c26f8c92839f001418d86f08203102c1f088ad208a34a4080410f800a073c0fb810e839f06e40c0800301420014032886505da2ab20e0c1f7074d06e60dc833d000501d6086807483733a341d34181800a29340bf800300ca20bc007417f80ca003c00180050ba24c5407087ba82fb05f49724179800a3212097c0051599001e5168a270b5205e2001c00700062bca08ac06513ce219457a410380ca09143a98a528007001c0018bf305da2c2a066c6c9239902c60028a4c800f000c058800717e604bc5ed40078162001c0018103019a2fcc03284010b6a0edc8e78115207a1ff4462878d029f1b4c08cd2fd21090456032800f000a359481e93691d3216ac43d8180819b000c5f98003000e019436280cc8207001c001806503ee1b1c98d80cda07a3a6443d91b505da0972064c00518cd00e601c82008163000c00383ef22e60296362924f0a3212fa003c003014a0194081800f019200145f980b10b6a033410b92fd000e0edc2e291d50aea156c66e40cd80ca003c2da903d019a1ff41db88c5022a073c9b4411580ca12ac26b410397e607dc00380cd80ca40f474c887b0c52315435a8abc81932fcc064800500ca003c05f85b50c1a4da42ef811517b9032605f800500ca07dc03393a526d2001a05fc0050b5616a455f40a580061b1403281bb029e2544746800f266e1cc49ad80a50ba214949c2858f1b52374406681471429029605b80a38b8a1432003c0a3151a02fc5f440038006001c591405382ba2942003c00305e22bca001c0650006016400380a500a6244c032903d1d3221ec3148c8080a7000c17880068007014c0018bf6816b10143b885b5037201942d4856109c6330c6918b7f20da1d3c064829a8007019400181f7001e02d4029810302fe)))) (q (q (q (ReplayFast.packedGroup 6 0x43e90c822a81f701bc06c80d7002616cc00b806501f60edc27291bf021e0f441fc8111070e18d413683050afa20dc0a188311196125455841118026273c17d89e0821f004c55484df19de1dba07dc00301f63ba4009811105f2273a07dc5b30026000c0c18aa909be05c47748a54817f0fb405f40d980060194007890900ca003c06bc3ed002e000c05fcebf010e4ef439e81510015024e0098aaa80df005c001800500ca00bc2d583d9012601bc1f180bf01b2042446b8bf30486137c59280c981ba0ac205fc00500ca07dc4328a4c80df00bc05f80930b56001403280cb00de0be450482c31729024e2d5800300ca003c0038cd910fa1fbc12380af0162000c2d58092817f00bc00b800500ca02fc064803901ae03648e988d717e61fbc43e849509be31d409f8c8a81b316ac002806514122fcc39484df149503260028065019601bc06b83b7237e1ad406440d7800a01942d88865235e2822065c003000a01940fb886514621ad40438ef513d902fe001802f00ca003c484800300ca003c2d580070143336443e87ef0127091c05780638c22021a017c013025d008e3cd93210fbe054200bc01300ca005c2d98023005e001c0fb80630126106c1e883b7014213e495688370da620c408c813281430e1c3d04093802e16cc011802f00c607dc00387710026000c03280930b3a16a435789db156e2a6c53a840917e60f8c1ff830907ae04cc43d8e991052491414482930c6e1aca049c017004600bc00385b300c607dc03a809317e6005c2d98023005e018c0fb8013023a29ea049c0650026001453983d7047900be29280130301008e00b85b30026008c00381f700c600bc05085a905f229d2031c1f7000e01942d585df10fa1fbc8e992e5235e2802017c023000e005c2d9801300ca00bc2d486af13b62fcc099887b10fe22ec3f48092805f008c00b85b300ca177c43d887f11761fa40178bf300c6024e009800702762af40fb80070b66004c0018065021a065c0498a7b14da2b248be835f02d6046a049c0650ba203fc3234063800e01d2017c5b300ca177c43f87e910fa1fbc003801300060edc4eb91bf04aa03640cb840500c6089c5314023802e01940178093001e02fc43280230a7d02fe0098065001e000c05085a913b616bc774829281430fe41e88013000601947b580d716fe1d2c1bb8387070a1b4c216409380261fd4001828f07f201945bf86d326424c92017c0170b660194017809310ca008c51391af00722802049c02f002604ec29280130ba2163c55e8075021a36fa03ac01313c500e61f18003051e44f4992402f8a4a005c2d9801300060194007802f07da0a3c36886af0bbe21f43f78039048e02bc15c4039802e16cc03280130006149401786af0bbe21f43f7800f057e2a8c08787011dea02d406c4017800a019403a8093002e001c0fb80a100721fbc41a8613025a2892050c0130141005e1e88013017e01942d8801707e61972049c0750836004c05f800500ca024c0fb83b7237e028401c87ef10fa177c2da80c985f22baa050c00505f229f203ac093000e07dc0378bf300ea1fbc0f5406f802600140328aad174201bc8d74093802602fc03285b10bbe21f43f78075802600142fc406f800600147749196807307dc00980bf000a0a0a017c3e3000a0194007828f1d7e1b448de92d7005e404c2cf8748803301940018909001d005e00980051542008c61c40138202005c03a8013003201bc01c8573239e304a01cc019002e000c03a806f071a1c0437783ef0d8a493c0248038802f000c00c8075071a004c0378017012600640378013000601d41c680170192306400180750e020afc05a80a08193001417c8b88802f0064009806f15f601d45f9801700260064037817b00ca30148b993370b5215bc07d93d502aa2fea03ac075002e06ec180801900de004c57d8013003201bc09e817081270be456f40758032005c037817b019600642d980b70ad201d4009801900de01942a7859709be305a03ac01900de004c43d8e9925962bea00bc013003201bc01b40138006032405080190192000c032801700ea16cc1c383d1255a1b4c009806f071a01241f7924f0d8a1c042b4803880270324001921900ca006403a85b3002e196441b88310a9e03240498003046e004c58840758006032400983ef00320324927873300de000c1c680490d8a1c0404980b70ad201d49de873d02a200e203ac005000601d490c8b16819303240dd909d00ca005c05b8019000a03242b4841b02c1032600c816700ca006406485b3002e196441b88310a9e02dc0c58cca8193032400b412d80de001403283bc819300141828c928127005c03280190006024c2d780a1802602da049c09300ca006400b85af03ad024e03280190b6a005c1c383d123ba20cc45d83f726d6031c2be8143083601bc00280030ba21eec04992ad227e1b4c3a5817b0712382497b83a48127005c03280190b6a0e1c1e891dd106e20c42a78178802f04b45f98016802706ec0094017803206ec0ca8093032a032400c81bb00ca005c0508c4302920c02050c195037642740018195003204b40508017019202dc59181b9a59645f40a387fb0eae2dba00bc1b9032a06ec84e80c900ca006405b89390006005c17e8b92837306540dd909d032a000c00c80c9025a137c05080b71d1a) (ReplayFast.packedGroup 6 0xe0018ee9001e00340158007000a004c03d8065001a016401581df0005004e006802b000e019402c800322be486c0ef86b5185d00160078065001a01640158067000e000c8af8013002e001452a81df27560fe41498102800b0194006805900061c04015800700260afc00281df122602d4132401780ca003402c802b0006457c2e880052479003e032800d00b200ac001915f0ba2001c2d88067000a00bc2d581df247a244c3b58611274a000405785df066604c2006c039002e00dc00c8063001a003c016806f076e004c08e800280df16cc00680650ad20492016c02d142d018e00c8037001e005c006800300ca07dc03186b51dea2bea031c5ab00ca285c3978ef50229003e0078039823e005a007c0390032005c0018065001e0a3c0338007001a001477a8ebf00c602fc42e4063801a000c0028813237a018c809840f10ad00e600c801700060194007800d000a303435a8ef515f900de0098005001a000c0328a97181a1ad47748afc802f005c2d98019001a019401b81e7170d00de01b83e3002e16cc01c80190b560034001806503ee072c368806f06423b042ef8cc3015e1f32031c00d000601941098afa807300140068037000e0194007806707be005c838885c806f00640068037007216cc03282f90656302201cc08717020c145c240198026003454a4017800a309c006c019001a0f8c0018409002e00e466380750b56018c2d9806f03ee027c04985b303ee027c9e4855f027e1a342d985ab00ca171484e8657012a1fb443d8c9d048e03bc2f040938abe000c00285d101ee171422f843b24e6475410680090df603740b7827080df001403285250ad20e7482e8a2309be4b3a031c003000a18346b2806f03ee018a03ac013072201d40fb8ac314f60f5c4f1857315662a7c184837d01b2206c0bf40758ad2278a01cc00d00063a4c00c8017007216cc04981f700ea027c05084e50d6602842d585b300060afc03280b123a615cc3f687ef10fa178426f813f043902c62d98065016228144f491bb103210143f68559146902c62d98065024102862d9800300ca174435080f723760cac7ec87ed0aa60b8a04fc06520ba0cac9d940758026005c00c809315860e440508074812700e42d98019001a005c009800300ca14942b4905d13c60cac0e58a068073006400683e3002e000c002802f0c1a359401c806f00c7018c2da80c9164d018e09f800500ca2ed4195905c8033006400b80070b6200340018065001e3a4c147806707c600143b58063012616ac36893251db601e405782470fda22ec0ab81268127001c0098005030e000200cc0190019018e0098003000a01946498acd0b56137c2f0887d0fde091c0578514801b004c00b80630126027c00683d10b6601941c192ad01f61b4c05881f702320eda058c00502690036032800f000e01940d680130006003435a830516023bd4621409f8126005c04f838326da033c07d409f800a0194007800700ce04c42944093813e024c00b800300ca032c06b8101076e46fc05891cf0d6a1a32080c52505f202fc9d940d780ca4e1435a91bf2409032e9b680cb019f064c51740cb904e0edc9b680b180ca174400287bb0a91027e00b800700ca003c0498003013e02fc2b080650d6a0c1458a8ef51901027e032800f02f6004c00180bf03e5024e04f800703ee0edc00b801301260e4412b80a18ae605da04fc017002615a44f18065001e005c0098003017e20b2037c0050ad22932031c003000a0194037802f013e21948e981f70fde018c41a812d1dd22c3204fc02f000a018c04f8a3101960be4504409f800601940078005164e319c1828ef5192501be0028065005e01bc43283b7237e018c593406f80de000c0028b2723fa2932037c02f00c7001403286b518cd014e2c78dbe802f005c032806f0b66014c031809f014216ac2ef887d0fde474c12380af235e281c05880028143027c00980650142033c03a8bf301ae036443d8597092a137c558813f1581036600280651d3220fc5648a7b15864f240ae40d780262a7a067c013000a0782050c013000a07dc03381dc813f000c032800f000e027c2d58cd910fa1fbc12380af0161027e0028065001e019c3b580070026033c000406380a601bc2d9801300ca027c05085ab0bbe21f444387ef1072474c12380af235e018c0c1861313f9018e03180028143005c0378053013e0e0c1d28cdf0422035c0378053013e02840098065001a046a06bc06f00a6027c05085b301ae03641be80fb800a01942e883a524ad036600981110305035e00986bb153102860098003000a01940fb80871dea08ac1fa409f800601940078007013e16ac050409f80ca001c009812880a701bc2d9806501b2035c02985ab0bbe21f43f791d30b6601948d78039140d014e06b80031d26005c03780d7007203ec02983e30026000c9809151013e29e45608a6b09ca07fc66d876e813f004c03284df0b2e21f43f78a7b05ee027a029c1010026000c02981b914bd014e009800500ca137c0b8805281f7036403a40d781b201bc2d9801300ca035c07d85ab0bbe21f43f791d304ae060a07dc0d701b201bc2d9801300ca03ec09783d1021e0edc03a8387029e4ab2087c0130006019408789e2825f03ec06b80130006046c1db811d8dde046208dc01300de16cc0c1800300ca)) (q (ReplayFast.packedGroup 6 0x17240de876f09d613d40ad80bb0a4e12fa05dc6c102da020a056c0ad05da047a025c04b006e038402481bd018202ec84e841d025604ec11d40e1a26e012e03382fd0095034e0858120809705f405e82f902a1012668b804b0afe3fbc8dc83b902b6493c025857f1a2e034c756804881a706f4070404b809617242f5404b9fde345c025918702b5012e7f78159009605640f280d3031213b40cf937508d246fc4939003124e44ac0b2845281c3038414c41718d960e3a0b7c3d9036e0a2c05988290fda07320b5c4a90d2d05a61a2830d0751054606787b718c904d609280bf02a204d449c811682631ce40988c5e82cf15941c3810d0671058e774811481c7042476c80e282bf36e46a892d925c105562df8f790552135206fc5bf1e8e152c25f407180e206f406f405183da0f2c1df80510d520ad465e40e38612042498e409382c6046202ac163023200dc02a806502aa00140af80630125015601b800502aa01941bb815f05da004c071805480b30164002406580ca055601b815480cb058c08c8005006e057c058815b06ee059c0098065062a0cfa0b3c2bf0125058e002838702c300dc017400380062ae20afc0030c450576001856a82b7000c75e415780062c820aac0032611054e00191de82a3000c501414f80062f3a0a5c00317fd05260018c2c8287000c620413f800628e209ec00318a504d60018bae8267000c643412f80062972096c00315fd04a60018af8824f000c584412580062e0a091c003143504860018c14823f000c603411d8006308208dc00313bd04660018a46822f000c5c7411580062b9a088c0031735043e0018b3c8207000c59c410180062cc207dc00315ad03de0018b4681df000c55340e980062a4a06ec00316d9036e0018a6881b3000c54440d780062f5a067c003191d032e0018c62817f000c5dd40b787b6154205acead001502a62e18f86812f05d434b4095840e0f9475d829120d1024600190fd0f3a3bac9f4840d00f24d14647800317ea000c9a8800680db3e746a3405b80062b1a02ac0032209002e00580b722360122027c22509023192024c049009e002c05b91732296069c0cc80cb0a36015438e809712a1015628d8091017d013e024914b009e01548c791bd22260c4a02ac04f0092146c76a800b016e40fc02a89510e3a1eec7688fef0b8e3c7c5b140558092013c8a5851b0eea474402a404fa296012428d83ef001602dc2c0804f231e46f486880d6809f002c05b85810092146c02787bb0e3a1a14744895100b613ac3928fc2809f002c05b858122e6452c024851b0b8e013c04a819b00da05a204ac00b016e16040a9404f8b0243443a482a30c2d01268b98049034a06a48a580cf0a4e000c0278c7080933a3402480a9012a032405a40a9a2e602a408b8ed5010a1892054c0032296033c2938e8d0092002c05b80db0366057c98482870152036206dc00b016e3a34067914b0a4e01240dd86bf012a03648668d6281b3000c7de8b5881af017430b8748816b02d46ed40cf801602dc2c09173019e069498b40cf801602dc8b9811723a206bc76a40cb8a36463c00580b703760c8a064c00323c102fe1898ed10d29013e1dd804f08ce123c2458e66817b000c99f40978e9213ac39283608123024404b40b580062e6c5a78c068163000c8ff40ab800649c2054c3bb009e39642488e508143000c9a3409f80064ac45cd409580061f1a049c003263101ee0018c7080b3000c8fc400d80060162005cead001a002c049800b1d1a02542fb807b0ffd0256605807b80f61e747df800a80f7002c006807b0127411408b812308121edc74081f922a901ee005914500f5023639686e90ecd01ee046800b00f6003424f809507a216e407486ba80f701ec046800b001a0afc0988c2f18ce127c8a583090b6e34345858c551f2e0d64460814b09c60dec3e585370a6a158c1e4408d811a002c8888093012b0c145914093811a01ec00680931926096474b82ff16dd024e182808d80f6319476a8e8d173e012404682f716a50236006852525e20e6c31280851d66056c2a1818480f745d4005c003183e01ec006800b07c245bc03382f500e901ee03d800d0016149405e8069010f000c3ec407b801645cc08b839907c243bc0068525037610cc759815b062a40b406d808c80eb000c5b5406f800630fa033c003177101969908227073612640a840638dda105c113839b085a1d6c16c8761052a120c48e40599ca64cfa005c00d01560164001800b16d1003e11392f48017000c2db87850a4a002c984800f00c60f445908ebd1ca61e743d9406380061e146168b0903f60f3c75e400b80060fac0dd800d081e0a3c78787852662180475e86c70042002c0b1820b02a101660018c91001a149411191728073000c58f40378006083a017c003183d00b600185d8801b02a4006400f80064b4a006c00f000600345fa400fa28a0034009917522e6045c1f781d52296003a009c00317e90036176801317e6004c006802b208a045c4568d270f0a003e29281bb001d00ae746801980064cf200bc00318fd004e36d85f7000900360068013115a411408b8d270a4a06ec5f9800f000d004e1f0840d04910036001852503760fbc0068c63229607548b981170bee000c631800f8b7e169c2788b62801b000c8ba8c60800f000c648400598c2) (ReplayFast.packedGroup 6 0xfc07680e7024a00d425e87f2807f356c01f8d54801f01242bf8585003a00041cd804b003a017c02480b500020084007804500da0124000801d00be003c2c28021008a01866a39395273e046a022c68b0736089c13e80452252086a022c0451b21003e343839b0afe02d4010806100da233400785a5044e0674809827d068210bc65a406d9b2247ac6a3406195da077c04a822d00d9017e024857f016a0074000814900c2017c0418d911a8e02148ed8602810b36446a39241244a0482041c001003a01242bf814900c2020c34891630182105c3d490e08107000400e80490afe052403080c10b82105c34440618736089c8ec80970cc61984216405f829201242bf80c1082e06c2025c285050e22240534049803a012c024805902b6080c0184049803a0004380805522620e6c006403f81f6355a01acda5021e36aa00ec075003a2d4c182939722522dba00ec2ff06060bd45cf912918c9000600e8001006a03748948b28806b00742bf8001006a4514097403587da13ec01f840f0259007603a8001803a00d402a8000806b0154292823f035606840d3817b1b9636e401880f50692015c02487650a821d743b18df902b60184041814d1c021f843f28f0110223ebc6f4826b1bb600d41104049811602140da83710156016413583ed0d8e246415a4031800a0c1401840018356069c6dc81a11b9603d400e808502f60edc02f80010a5e01244448e4306e237a4701808706aa0b147b7814e80bf162c279823f06e637e40468dff04f2198c6ed85791c0a1c94864901f00be1db2046c0fb1bf5012600e81ab00aa37e200ec0490afe02142df801c809315fc024914501aa10fc2fd80c0801f003c0da808d1a1d01268a28148804301240a280212222170c774857f0346102c20c8130809304fc01091111dd2052c3d687b90091052e2f78020828b008409f88b722223ba44688049809204c63b5886300020bb4098413f804204fc774835b00920edc0a284190361052633e884f17b5051609f80212222149406040dd8c3a037209fd1c5004104a6431800105d604a2010cee90042019409ac01305da0012010cee9004103063b5800102620c14060412f88860bfc18182f5173904b61db876b000204c417f812996921d445b841259b1e043c6ca407580ea0bfc17a80790009048e25f886d0981048623780ac82371b2425f40c78b72051c74c885f1d8a14cc063843c81bb046c06e82f1166d046e06e8b50822f11c4220407b892201ea040c08100f5045626e807a8227122c03d4111891201ea087c48500f5041623f807a81f711f403d40f788f201ea077c47700f503a6239807a81c7125c03d402d869600b204ac3a1012901a67778068818716ec1ab4015802a1f9a053d0cf015901fe380800c809b01fc03d4025809a3494325867311ba36440268d250ce601dc32580e3014e009406191db099213bc26584ae8187038c03b80a70186098c68e40e3809a3494325867311ba351a06ec2ff06060bac5ec40db8f6e027206ccc8102162b22069c6431ecd03463ce80bc81930bf4181810080fb01f403a40b180de04641be802e815b12d4051c4c500f5024638081f5001901ee0488c4d00f60c14639407b8122313403d82f9174901ee894807a8123405c03d40038006046c0918113027d000e00180d301d1003e207800e80f3019c032c065047e00dc095806505d6004a032c0790146024406e803700ca1e7407d80ad24d20562056c12b0205028e3d5806480f301e403a4065817a1c041ef90ef0019011e1a48701057e11c411f868f044e36546c48653043e3a94445938b1c8a361c68e8d8c801b0034023811880bb017408f83d501d101761e883d901dd011e01880cf008e0bfc03a404797e60012018c0cf21a61b1425f804717e600dc00580310f4e021c2bd867b1d4e114c2ae868b1e1202aa018c6c5262a4c2c97e8cbd0062028c043404b81620012010c01305ce019a006c06500ba033c006804b01c60bfc17680ad019204b40a7802101ed02b601b8129015a043c010c0d1004103261f986c707da04140fe80c9025e036c06c80d18412485c0688086820b0c241f986c707da008415a82b701b20a24057859b08561f8c1c540e38d8e0fb401b8149024e03bc08f81b707b204241848ef501ae0fec06481fd056a0adc14480af0b3607141c587ed0e6620a43be87710f4e032a064c30906fa0f6419292df01c5012e01b80cf0156032408283090096049c08880ef242e0f5c0db80b302120484065404b85f2058a006c00d0fba0324055817b006e0414919804b05f2049c0a280ca809704540258134820b047c17c8124801b157400687330f3a045c08241459272054208bc457022d0416093812d02a645cc01b81050252074c40e86348287012c01c41178096021a064c14905f2045a04fc0c9013d01965f980ce80bb033c5f9814300de05140ec80cf00ba00dc032817b0ef60e947e5802f0296444c02d414b82f6070c08484e680bb05140bd863b03b200dc3bd81731dce483412083b900b9050e0ec80cf0f3a05640b2814902a600dc3d3814b010e050c0c6863482cb1e743d38005006e00bc1e88815000d05663da80ce82a3012c1db412b851e4c92090c3ff01c61dc428981c481c30f8c89e40c19926442c62140bb88124f3a025c04b037a427427b804b0696))) (q (q (ReplayFast.packedGroup 6 0x4004402b911200c416a8032800b00b40158005007d010e07e81391efe010c260405787ee0f0a02ac01d003700c4019801b1c4a018c776402b80aa01ea00ec00700e600ca00dc057020a038c70e401980d649d4260400380061fb200bc019002e016400b8019013600746a9801b0d2e356c088805e8037006400b809b003a32746a980190036005c6ab80550222356c1b3802b0106113200ec019002e007402cc04d010227da00ec007003a005c00c809b193a152a02bcd5b01f6355202ac079022603a46aa4053803a001a002c6650009012e3308004808f096c7aa4003818e000a022d017000500f66b88002807305540014037a2f6000a01ac0df000500ce0f7800280633de4001402f8576000a016d145000500ae7208002805345d400140278b7a000a010cfb5000500762f38002803715dc00140198b0a000a00bc583000500562df800280271edc00140118bda000a006c5eb0005002e00185bf00d6186c0a0854a80133d1c00140079f7e000a002c0750d21000e0028bf3000a00840058d470016007401b8009000a0464001802b000e0eac006813700360e949ad86ef264212c2005c01d006e00240028119000600ac00383ab001a04dc00d8015074a016c807800b26b61bbc99080c500ce02cc023400b800a007408c80030056001c01b83ab0012003400a900f00163cf40668eb0801b00340268d4923c636740758dbc801b1a3c6de80f31a92022407880eb1b0636743fb8f9d0d923c22004c01d006e001c1d5811900560034004808f1b7a03cc6a44009800a002c279801d023200dc00383ab001a009c004823f005601346a4827504f649d40208db71b82360c6dd862b1dba42ca006c03d00863642003c01d023200ac02a8db9000e010c01e88211b15001e00e80370006015408c802b1b7200547db8dcb000e003401483b6801b0014465800a800f01348a34003800a1c04001800c800b004405e8019006600bc0b0805b07b206dc008802d00ca03440338031002e001c002806f0ee2073418483ff0fda05bc4148013051210247748eff007100ce00887ab017900be0178031805a1f5c008402f817a00b42bd80110f56021a016c119002200c401680cf010e0bf4178806700d2004a016c02f005a02f43dd8031819e0f8c01b830305fa0bc489e810302560402017c17b005a00bc7998058805f14940eb85c5006e1092016c0bd005a1eac008402d806e05ec05e87bb005e0064025805a8053051c01c402380322fcc80b80bc80333a343db87b5003100868b983ef014a002a008c061019d001605780b3115a016a001c00503b6000a002c00300b20394001802d00b1000e002834b1d520084015800300220f8c3c181bd237e17348e685110a1605746df4011800a2fcc00886d10192033a010c04500090046070800582b6000c008800505f20bb4033802300250046010817b00aa00440158037075601f40af40219d520462001c021005a3aa400180210062056a001cea9006e0d2c09d8003237e022c029402197e6002a007c5650b5a042c27185b7028e101496593d11ed2216c3fc87fb0e9a1fbc42c87e90f96071c27f81910a6618cc01980f7022e1f1439a400b806e00bc0108119002e01fc010803700160434007813b237e0edc2b28052801f0244005c037001602341db805500421c04006805d00b6000c09d80571b720eac0498039010a003c32881c4801f1c0400687ed05da004c06180350dde00a40074093810a047c09e812701964b942dd87ed1d32030c90480d68017001402a91130f3a1b14005802f010a055c1e8841f10663a6401c9167000d0236002802f002e00e40b380210231022e0838118810b1c0491a800c80e701d481f4011802202440164011869602d4746834b00e634a40ea8e8701720044594407383d201cc2e183b91e560f9c0e880f909823c2c28780a8805700ac02d407b80f63832041c53d1ec101ee6ab80f71c3101e66a981051c1501d631c863d097d01b60b483aa807f017c01f8d530222356a01fc0e31c22044c01f4063821e355a02fc03f1aad0126024805f1c2203a470e405f822203ec7054059803a00c6018910f00623ba4018805b000a00e40498f5b10663a6498383b726fe0462018d23500b100ae0848160801745343ce8e8d002600ac3da87a7000a00e401b80a10e02003402a800b0062089c8b991d103760b2408e8a4d0b5e1dcc1db80fd0edd012e05880bd0212033c037830900be012c00387ab00c30c14002404b81a224e4025813280bf0f643f6881b016e0c9c1d9806680973a6492281428093386470680ef1c49011680b8118806b032c17c80be806304bc8a2809e8043008400e80cf05fa01e2010c07f0062008400e801300ea45f403180068043008401c403185ce01e400ec135000a01d40188305019e0be40008ea325e2019c007c28f0be60fb4363826e800300042c4800f026a001418280cf00ea42c4018400f8002162403280190bae01fa000c001001e019400c80010bae01fc007c00101b615fc00087b107460e64007894d017604a2007c0ff013a4f3c1d184090a71000602f80490afe1614000800f016a008400e806100d900766a383670b7e1bbc267400f801e017c024857f0b0a0074000804b074200d44448281203204c46c888b31e1100fe712807b1c1900d605190cf0502) (ReplayFast.packedGroup 4 0xd40de8cef022a2924591804d028e32740238cd4800b009c00480130046001400a844f0a96002c25e81bf031e325a011c02d002a002401380130052001401c80710a950066011802d1d1a013a002c0190009004e01680590025006e019804b1f46006a00fc53b0011006600080188037006c7b38048802f00042c84013809200042c880530a12169c6758cf701f633ba008c0d91491003611f80150026007c7fe8011093a0032008c03f0026007c0088015001a08fc01280170b22433c65190cc804b01ac030401f8026005411f84c1003e01ac01d805f094a003200fc01f002208fc0918252803f08fc25f8013002a199431c90bb0019004e11f8033007e007c25f905b0025007e11f80070066002400f871b02d5007e0048031047e00fc0128011003d009600b860901a6130a009c031098218240564011847e017403b8051002a003411f805d00220cc424e90cd0055004600a8011002608fc02e8673097e05c411f801500ba01dc031800d0002005c25f86a90cb600f41d58219008600440128f450ef201b2031c23f00ba018c7fe823f00c6017433984bf0c7242ec0044063847e00947de805d00ee0184260803b007e0024252809880c31284102405f807e0262012c05d004a048a02ec031115e00ca02dcf83201d01660258032807f)) (q (ReplayFast.packedGroup 2 0xc14585400b93c62af45558acd14da2984271929500ae059c0a3926913e62a7c54a87591519001601680090032001400b800b037a3ba400f90cd1fda006a005c009002e000400590cd2322015400e926d04520104024400b805a33bc08a8a4900220134668805b1939001601680090002001c01380ff000a) (q (ReplayFast.packedGroup 1 0x24000855f001629245918c811592319427180032229002e00480010abe00a4006800b001e0c14517400f801e0c14633400f801e0c1462a400f801e) (ReplayFast.packedGroup 0 0x1b8015003200140178021008a00b400380ff00023ba40a44001805a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28720 : (runProg 6 (evenMask 217) (s28720,get4 s28720 0) p28720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h80 h102 h103 h104 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s28720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,Z4959,Z905,Z905⟩,⟨(R u29 Z1567 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3761,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1038 u88 88),Z5104,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R (R Z5847 u60 60) u124 124),Z1826,Z1826⟩,⟨(R Z2653 u60 60),(R Z7802 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4207,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1219 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2159,(R (R Z6343 u16 16) u80 80),Z2159,Z2159⟩,Z2840⟩,⟨⟨Z569,Z4529,Z569,Z569⟩,⟨Z1419,Z5432,Z1419,Z1419⟩,⟨Z2277,(R (R Z6886 u16 16) u80 80),Z2277,Z2277⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z4997,Z959,Z959⟩,⟨Z1639,Z5646,Z1639,Z1639⟩,⟨(R u113 Z2520 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1107 24),Z5137,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,(R u113 Z2708 113)⟩,⟨⟨Z495,(R (R Z4303 u60 60) u124 124),Z495,Z495⟩,⟨Z1322,Z5306,Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z6426,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z600,Z4660,Z600,Z600⟩,⟨Z1453,Z5463,Z1453,Z1453⟩,⟨(R u109 Z2318 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z990 24),(R (R Z5044 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1735 u38 38),Z5701,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2553 113),Z7522,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3883,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1152 24),Z5179,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R Z6110 u16 16) u80 80),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R u102 Z2772 102)⟩,⟨⟨Z511,Z4368,Z511,Z511⟩,⟨Z1356,(R (R Z5349 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2223,(R Z6626 u104 104),Z2223,Z2223⟩,Z2982⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4712 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1006 24),(R (R Z5070 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1797 103),(R (R Z5744 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R Z7741 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4120,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨Z2083,(R (R Z6307 u16 16) u80 80),Z2083,Z2083⟩,(R u103 Z2816 103)⟩,⟨⟨Z550,Z4428,Z550,Z550⟩,⟨Z1395,(R (R Z5400 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2243,Z6800,Z2243,Z2243⟩,Z3043⟩,⟨⟨Z767,Z4917,Z767,Z767⟩,⟨(R u93 Z1529 93),Z5547,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u16 16),(R (R Z7405 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z4965,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5604,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3773,Z177,Z177⟩,⟨Z1042,Z5110,Z1042,Z1042⟩,⟨Z1830,(R (R Z5857 u60 60) u124 124),Z1830,Z1830⟩,Z2664⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6350,Z2164,Z2164⟩,(R u24 Z2849 24)⟩,⟨⟨Z579,Z4539,Z579,Z579⟩,⟨Z1427,Z5442,Z1427,Z1427⟩,⟨Z2286,(R (R Z6933 u16 16) u80 80),Z2286,Z2286⟩,Z3232⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z968,Z5006,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),Z5656,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z5144,Z1128,Z1128⟩,⟨Z1858,(R Z5998 u104 104),Z1858,Z1858⟩,Z2734⟩,⟨⟨Z499,Z4326,Z499,Z499⟩,⟨Z1332,Z5313,Z1332,Z1332⟩,⟨Z2198,(R Z6538 u104 104),Z2198,Z2198⟩,(R u113 Z2928 113)⟩,⟨⟨Z607,Z4680,Z607,Z607⟩,⟨(R Z1464 u124 124),Z5490,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z994 24),(R (R Z5051 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u102 Z1750 102),Z5710,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2557 113),Z7582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4056,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1167,(R (R Z5187 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z6134,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u102 Z2776 102)⟩,⟨⟨Z522,Z4382,Z522,Z522⟩,⟨Z1360,(R (R Z5360 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2230,(R (R Z6749 u16 16) u80 80),Z2230,Z2230⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z694 u16 16),(R (R Z4727 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5521,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z7277,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5083,Z1017,Z1017⟩,⟨(R u103 Z1808 103),Z5768,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z7749,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4143,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u24 Z1206 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2820⟩,⟨⟨Z556,(R (R Z4460 u60 60) u124 124),Z556,Z556⟩,⟨Z1406,Z5408,Z1406,Z1406⟩,⟨Z2249,Z6839,Z2249,Z2249⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z774 u80 80),Z4933,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5569 u60 60) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z7412 u16 16) u80 80),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4973,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5613,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3799,Z187,Z187⟩,⟨(R u93 Z1076 93),Z5117,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z5867 u60 60) u124 124),Z1834,Z1834⟩,(R Z2675 u124 124)⟩,⟨⟨Z477,Z4239,Z477,Z477⟩,⟨(R u93 Z1287 93),Z5292,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,Z6374,Z2172,Z2172⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z587 u16 16),Z4551,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,Z5450,Z1440,Z1440⟩,⟨(R Z2292 u124 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,Z5011,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3857,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1140,Z5153,Z1140,Z1140⟩,⟨(R Z1865 u104 104),Z6022,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2759 u38 38) u62 62)⟩,⟨⟨Z503,Z4343,Z503,Z503⟩,⟨Z1344,Z5322,Z1344,Z1344⟩,⟨Z2210,Z6546,Z2210,Z2210⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z614 u80 80),Z4694,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1472 29),Z5495,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,Z5058,Z998,Z998⟩,⟨(R u102 Z1757 102),Z5732,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2578 49),Z7690,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z4074,Z340,Z340⟩,⟨Z1191,Z5194,Z1191,Z1191⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z6174 u16 16) u80 80),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨Z541,Z4406,Z541,Z541⟩,⟨Z1370,Z5369,Z1370,Z1370⟩,⟨Z2235,(R (R Z6782 u16 16) u80 80),Z2235,Z2235⟩,Z3018⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4907,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1501 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z7300 u16 16) u80 80),Z2435,Z2435⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z5090,Z1024,Z1024⟩,⟨Z1818,(R (R Z5780 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z7775 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4171,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5231,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2133,(R (R Z6321 u16 16) u80 80),Z2133,Z2133⟩,(R u103 Z2827 103)⟩,⟨⟨Z560,Z4471,Z560,Z560⟩,⟨Z1410,(R (R Z5416 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2257,(R Z6848 u104 104),Z2257,Z2257⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4946,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4981,Z933,Z933⟩,⟨(R u93 Z1595 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨Z1091,Z5127,Z1091,Z1091⟩,⟨Z1838,Z5958,Z1838,Z1838⟩,(R Z2680 u124 124)⟩,⟨⟨Z488,(R (R Z4244 u60 60) u124 124),Z488,Z488⟩,⟨Z1304,Z5299,Z1304,Z1304⟩,⟨Z2182,Z6398,Z2182,Z2182⟩,Z2868⟩,⟨⟨Z593,(R (R Z4580 u60 60) u124 124),Z593,Z593⟩,⟨Z1445,Z5458,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5037,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3875,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1145 u88 88),Z5173,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z6046,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨Z507,(R (R Z4358 u60 60) u124 124),Z507,Z507⟩,⟨Z1352,Z5335,Z1352,Z1352⟩,⟨Z2217,Z6578,Z2217,Z2217⟩,(R Z2970 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4706,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1002 24),Z5066,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1787 u39 39),Z5738,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z7712,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4110 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1196 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z6262 u104 104),Z2047,Z2047⟩,Z2802⟩,⟨⟨Z545,(R (R Z4412 u60 60) u124 124),Z545,Z545⟩,⟨Z1386,Z5377,Z1386,Z1386⟩,⟨Z2239,(R (R Z6786 u16 16) u80 80),Z2239,Z2239⟩,Z3037⟩,⟨⟨Z724,Z4911,Z724,Z724⟩,⟨(R u29 Z1506 29),Z5538,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2452,(R (R Z7398 u16 16) u80 80),Z2452,Z2452⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1031,Z5098,Z1031,Z1031⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨(R Z2649 u60 60),(R Z7797 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4187,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5242,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2152,(R (R Z6330 u16 16) u80 80),Z2152,Z2152⟩,Z2831⟩,⟨⟨Z564,(R (R Z4504 u60 60) u124 124),Z564,Z564⟩,⟨Z1414,Z5425,Z1414,Z1414⟩,⟨Z2270,(R Z6857 u104 104),Z2270,Z2270⟩,(R u126 Z3199 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4952,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z4961,Z906,Z906⟩,⟨(R u29 Z1568 29),Z5597,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3762,Z165,Z165⟩,⟨Z1039,Z5105,Z1039,Z1039⟩,⟨Z1827,Z5849,Z1827,Z1827⟩,(R Z2654 u60 60)⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5257,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2160,(R (R Z6345 u16 16) u80 80),Z2160,Z2160⟩,Z2841⟩,⟨⟨Z573,Z4531,Z573,Z573⟩,⟨Z1421,Z5438,Z1421,Z1421⟩,⟨Z2279,(R (R Z6902 u16 16) u80 80),Z2279,Z2279⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R (R Z4999 u60 60) u124 124),Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5647 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1108 24),Z5141,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1852,Z5978,Z1852,Z1852⟩,(R u113 Z2714 113)⟩,⟨⟨Z496,(R (R Z4304 u60 60) u124 124),Z496,Z496⟩,⟨Z1327,(R (R Z5307 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2188 u110 110),Z6434,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u49 Z2895 49)⟩,⟨⟨Z601,(R (R Z4663 u60 60) u124 124),Z601,Z601⟩,⟨Z1456,Z5467,Z1456,Z1456⟩,⟨(R u109 Z2321 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z5046,Z991,Z991⟩,⟨Z1736,(R (R Z5702 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7524,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3884,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1154 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z6114,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,Z2773⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨Z1357,Z5353,Z1357,Z1357⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,(R u126 Z2989 126)⟩,⟨⟨Z671,Z4719,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1007 24),Z5077,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1798 103),Z5746,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R Z7742 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4123,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 Z1202 24),Z5212,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2817⟩,⟨⟨Z551,Z4455,Z551,Z551⟩,⟨Z1401,Z5402,Z1401,Z1401⟩,⟨Z2244,Z6829,Z2244,Z2244⟩,Z3044⟩,⟨⟨(R Z771 u80 80),(R (R Z4918 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5548 u60 60) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2460 u16 16),(R (R Z7408 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z4968,Z922,Z922⟩,⟨(R u93 Z1582 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R u29 Z1044 29),Z5111,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,Z2667⟩,⟨⟨Z472,Z4234,Z472,Z472⟩,⟨Z1278,(R (R Z5265 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2165,Z6358,Z2165,Z2165⟩,(R u24 Z2850 24)⟩,⟨⟨Z580,(R (R Z4542 u60 60) u124 124),Z580,Z580⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨(R Z2289 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),Z5657,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z5145 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1859,Z6002,Z1859,Z1859⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z500,Z4327,Z500,Z500⟩,⟨Z1335,Z5316,Z1335,Z1335⟩,⟨Z2199,Z6541,Z2199,Z2199⟩,(R u113 Z2933 113)⟩,⟨⟨Z611,(R (R Z4683 u60 60) u124 124),Z611,Z611⟩,⟨(R Z1465 u124 124),(R (R Z5491 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z995 24),Z5053,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 Z1751 102),Z5713,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2558 113),Z7590,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4062,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1186,Z5189,Z1186,Z1186⟩,⟨(R u103 Z2022 103),(R Z6138 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨Z531,Z4398,Z531,Z531⟩,⟨Z1363,Z5366,Z1363,Z1363⟩,⟨Z2231,Z6768,Z2231,Z2231⟩,Z2999⟩,⟨⟨(R Z695 u16 16),(R (R Z4728 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z5522,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5084,Z1018,Z1018⟩,⟨(R u103 Z1809 103),Z5770,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z7750,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4146,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5221,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2121 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2821 103)⟩,⟨⟨Z557,Z4467,Z557,Z557⟩,⟨Z1407,(R (R Z5409 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2251,(R Z6840 u104 104),Z2251,Z2251⟩,(R Z3048 u124 124)⟩,⟨⟨Z776,(R (R Z4934 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1534 93),Z5571,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,Z4975,Z930,Z930⟩,⟨(R u93 Z1592 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3811,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1077 93),Z5122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R (R Z5870 u60 60) u124 124),Z1835,Z1835⟩,(R Z2676 u124 124)⟩,⟨⟨Z478,Z4240,Z478,Z478⟩,⟨(R u93 Z1292 93),Z5294,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,Z6378,Z2176,Z2176⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z588 u16 16),Z4552,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1441,(R (R Z5451 u60 60) u124 124),Z1441,Z1441⟩,⟨(R Z2293 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5014,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5669 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3861,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1142 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z6026,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨Z504,Z4353,Z504,Z504⟩,⟨Z1347,Z5323,Z1347,Z1347⟩,⟨Z2211,Z6567,Z2211,Z2211⟩,Z2946⟩,⟨⟨(R Z616 u80 80),Z4696,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R (R Z7081 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z7691,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4078,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6202 u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z2787⟩,⟨⟨Z542,(R (R Z4409 u60 60) u124 124),Z542,Z542⟩,⟨Z1376,(R (R Z5370 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2236,(R (R Z6783 u16 16) u80 80),Z2236,Z2236⟩,(R Z3020 u60 60)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4908,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2446,(R (R Z7305 u16 16) u80 80),Z2446,Z2446⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z5091,Z1025,Z1025⟩,⟨Z1819,(R (R Z5783 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z7776,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4178 u60 60) u124 124),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 Z1212 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2136,(R (R Z6322 u16 16) u80 80),Z2136,Z2136⟩,Z2828⟩,⟨⟨Z561,Z4495,Z561,Z561⟩,⟨Z1411,Z5419,Z1411,Z1411⟩,⟨Z2260,Z6849,Z2260,Z2260⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4947,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5577,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4986,Z934,Z934⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3822,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1095,Z5131,Z1095,Z1095⟩,⟨Z1843,Z5966,Z1843,Z1843⟩,Z2681⟩,⟨⟨Z489,Z4251,Z489,Z489⟩,⟨Z1307,(R (R Z5300 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2183 u110 110),Z6410,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z2871⟩,⟨⟨Z594,Z4587,Z594,Z594⟩,⟨Z1447,Z5459,Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5038,Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3880,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1146,Z5174,Z1146,Z1146⟩,⟨(R (R Z1894 u38 38) u39 39),Z6050,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u126 Z2769 126)⟩,⟨⟨Z508,(R (R Z4359 u60 60) u124 124),Z508,Z508⟩,⟨Z1353,Z5336,Z1353,Z1353⟩,⟨Z2219,(R Z6602 u104 104),Z2219,Z2219⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4707,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5502,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z5067,Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z5739,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R Z7733 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4111 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1197 u88 88),Z5207,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2048 8),(R (R Z6294 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2805⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1388,Z5378,Z1388,Z1388⟩,⟨Z2240,(R (R Z6787 u16 16) u80 80),Z2240,Z2240⟩,Z3038⟩,⟨⟨(R Z746 u16 16),Z4914,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2456,(R (R Z7400 u16 16) u80 80),Z2456,Z2456⟩,Z3412⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3758,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1035,(R (R Z5099 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1823,(R (R Z5840 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2650 u60 60),(R Z7798 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4196,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1216 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2156,(R (R Z6334 u16 16) u80 80),Z2156,Z2156⟩,(R u103 Z2832 103)⟩,⟨⟨Z565,Z4511,Z565,Z565⟩,⟨Z1415,Z5427,Z1415,Z1415⟩,⟨Z2272,Z6863,Z2272,Z2272⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4953,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4962,Z907,Z907⟩,⟨(R u29 Z1569 29),Z5601,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R Z1040 u88 88),Z5108,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R (R Z5851 u60 60) u124 124),Z1828,Z1828⟩,Z2660⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5261,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2161,(R (R Z6346 u16 16) u80 80),Z2161,Z2161⟩,(R u24 Z2844 24)⟩,⟨⟨Z574,Z4535,Z574,Z574⟩,⟨Z1424,Z5439,Z1424,Z1424⟩,⟨Z2281,Z6907,Z2281,Z2281⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,Z5001,Z962,Z962⟩,⟨(R Z1654 u88 88),Z5649,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1111 24),Z5142,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,Z5986,Z1853,Z1853⟩,(R u113 Z2720 113)⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1328,Z5309,Z1328,Z1328⟩,⟨Z2189,(R Z6502 u104 104),Z2189,Z2189⟩,(R u113 Z2921 113)⟩,⟨⟨Z605,(R (R Z4664 u60 60) u124 124),Z605,Z605⟩,⟨(R Z1462 u124 124),(R (R Z5470 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5047,Z992,Z992⟩,⟨(R Z1737 u38 38),Z5704,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2555 113),Z7532,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1155 24),Z5182,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6118,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨Z518,Z4378,Z518,Z518⟩,⟨Z1358,Z5357,Z1358,Z1358⟩,⟨Z2225,(R (R Z6716 u16 16) u80 80),Z2225,Z2225⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z692 u16 16),Z4720,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1008 24),Z5078,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1799,(R (R Z5747 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z7747 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4130,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u24 Z1203 24),Z5216,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2818⟩,⟨⟨Z554,(R (R Z4458 u60 60) u124 124),Z554,Z554⟩,⟨Z1402,Z5404,Z1402,Z1402⟩,⟨Z2246,Z6830,Z2246,Z2246⟩,Z3045⟩,⟨⟨(R Z772 u80 80),Z4920,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z5566,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2461 u16 16),(R (R Z7409 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z4969,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5607,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z1065,(R (R Z5112 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1832,(R (R Z5861 u60 60) u124 124),Z1832,Z1832⟩,Z2670⟩,⟨⟨Z475,Z4235,Z475,Z475⟩,⟨(R u93 Z1281 93),Z5267,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,Z2852⟩,⟨⟨Z581,(R (R Z4543 u60 60) u124 124),Z581,Z581⟩,⟨(R Z1437 u60 60),Z5447,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2290,(R (R Z6936 u16 16) u80 80),Z2290,Z2290⟩,Z3235⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z5008,Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),Z5658,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3854,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1138,Z5147,Z1138,Z1138⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,(R Z2757 u38 38)⟩,⟨⟨Z501,Z4328,Z501,Z501⟩,⟨Z1342,Z5320,Z1342,Z1342⟩,⟨Z2205,Z6542,Z2205,Z2205⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z612 u80 80),(R (R Z4684 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5493,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z996 24),(R (R Z5055 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 Z1755 102),(R (R Z5714 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2575,(R Z7605 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z4070,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1187,(R (R Z5191 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u103 Z2023 103),Z6146,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u126 Z2778 126)⟩,⟨⟨Z536,Z4402,Z536,Z536⟩,⟨Z1368,Z5367,Z1368,Z1368⟩,⟨Z2232,(R (R Z6779 u16 16) u80 80),Z2232,Z2232⟩,Z3011⟩,⟨⟨Z696,Z4905,Z696,Z696⟩,⟨(R (R u93 Z1499 93) u125 125),Z5525,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3732,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R (R Z5085 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u103 Z1810 103),(R (R Z5771 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),Z7753,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4147,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5224,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2122 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2822⟩,⟨⟨Z558,Z4469,Z558,Z558⟩,⟨Z1408,Z5411,Z1408,Z1408⟩,⟨Z2253,Z6841,Z2253,Z2253⟩,(R Z3049 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4936,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5573,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z7416 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4976 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1593 93),Z5633,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3813,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5895 u16 16) u80 80),Z1836,Z1836⟩,(R Z2678 u124 124)⟩,⟨⟨Z483,(R (R Z4242 u60 60) u124 124),Z483,Z483⟩,⟨(R u93 Z1293 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,Z2861⟩,⟨⟨(R Z590 u16 16),(R (R Z4578 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,Z5453,Z1442,Z1442⟩,⟨(R Z2294 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z5017,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5689,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨(R Z1143 u88 88),Z5156,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z6030,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2762 126)⟩,⟨⟨Z505,Z4354,Z505,Z505⟩,⟨Z1348,(R (R Z5324 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2212,(R Z6570 u104 104),Z2212,Z2212⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z617 u80 80),(R (R Z4699 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1476 29),Z5498,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1000 24),Z5062,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1765,(R (R Z5735 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z7699,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4080,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,Z5201,Z1193,Z1193⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z6234 u16 16) u80 80),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z2789⟩,⟨⟨Z543,(R (R Z4410 u60 60) u124 124),Z543,Z543⟩,⟨Z1380,Z5372,Z1380,Z1380⟩,⟨Z2237,(R (R Z6784 u16 16) u80 80),Z2237,Z2237⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4909,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2447,Z7343,Z2447,Z2447⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z5095,Z1029,Z1029⟩,⟨Z1820,Z5785,Z1820,Z1820⟩,⟨Z2628,Z7777,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4179 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5236,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2150,(R (R Z6323 u16 16) u80 80),Z2150,Z2150⟩,(R u103 Z2829 103)⟩,⟨⟨Z562,(R (R Z4502 u60 60) u124 124),Z562,Z562⟩,⟨Z1412,Z5420,Z1412,Z1412⟩,⟨(R Z2266 u60 60),Z6850,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4948,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4988 u60 60) u124 124),Z936,Z936⟩,⟨(R u24 Z1624 24),Z5642,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2518 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3823,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1096 24),Z5132,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1846,(R (R Z5970 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2682 49)⟩,⟨⟨Z491,Z4254,Z491,Z491⟩,⟨Z1310,Z5302,Z1310,Z1310⟩,⟨(R Z2184 u110 110),Z6414,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z2877⟩,⟨⟨Z595,Z4651,Z595,Z595⟩,⟨Z1450,Z5460,Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R (R Z5039 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1733 u38 38),Z5697,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2551 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R Z1147 u88 88),(R (R Z5175 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1969 102),(R Z6070 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u102 Z2770 102)⟩,⟨⟨Z509,(R (R Z4360 u60 60) u124 124),Z509,Z509⟩,⟨Z1354,Z5347,Z1354,Z1354⟩,⟨Z2220,(R Z6614 u104 104),Z2220,Z2220⟩,(R u126 Z2978 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,Z5068,Z1004,Z1004⟩,⟨Z1789,(R (R Z5740 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z7734,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4112 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1198 u88 88),Z5208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2049 8),(R (R Z6298 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2810 u39 39)⟩,⟨⟨Z547,Z4422,Z547,Z547⟩,⟨Z1391,(R (R Z5379 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2241,(R (R Z6791 u16 16) u80 80),Z2241,Z2241⟩,Z3041⟩,⟨⟨(R Z747 u16 16),Z4915,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3417⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3759,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1036 u88 88),Z5101,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,Z5842,Z1824,Z1824⟩,⟨Z2651,(R Z7799 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z4198,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5246,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2157,(R (R Z6338 u16 16) u80 80),Z2157,Z2157⟩,(R u103 Z2833 103)⟩,⟨⟨Z567,Z4515,Z567,Z567⟩,⟨Z1416,(R (R Z5428 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2273,Z6864,Z2273,Z2273⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z883,Z4954,Z883,Z883⟩,⟨(R u29 Z1565 29),Z5588,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R Z4963 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1580 93),Z5603,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3764,Z176,Z176⟩,⟨(R Z1041 u88 88),Z5109,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1829,(R (R Z5854 u60 60) u124 124),Z1829,Z1829⟩,Z2661⟩,⟨⟨Z465,Z4230,Z465,Z465⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨Z2162,(R (R Z6347 u16 16) u80 80),Z2162,Z2162⟩,(R u24 Z2847 24)⟩,⟨⟨Z575,Z4538,Z575,Z575⟩,⟨Z1425,(R (R Z5440 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2283,(R (R Z6932 u16 16) u80 80),Z2283,Z2283⟩,Z3216⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z967,Z5005,Z967,Z967⟩,⟨(R Z1655 u80 80),(R (R Z5651 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z5143,Z1127,Z1127⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨Z1330,(R (R Z5311 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,(R u113 Z2927 113)⟩,⟨⟨Z606,Z4671,Z606,Z606⟩,⟨(R Z1463 u124 124),Z5488,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,(R (R Z5048 u60 60) u124 124),Z993,Z993⟩,⟨(R u102 Z1749 102),(R (R Z5706 u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2556 113),Z7546,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u24 Z1158 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2020 103),Z6130,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u126 Z2775 126)⟩,⟨⟨Z519,Z4379,Z519,Z519⟩,⟨Z1359,Z5358,Z1359,Z1359⟩,⟨Z2229,(R (R Z6733 u16 16) u80 80),Z2229,Z2229⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z4726 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z5081,Z1009,Z1009⟩,⟨Z1800,(R (R Z5751 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7748,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4139,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5217,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2115 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z555,(R (R Z4459 u60 60) u124 124),Z555,Z555⟩,⟨Z1404,(R (R Z5405 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2247,Z6833,Z2247,Z2247⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z773 u80 80),Z4926,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5568,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,(R (R Z7410 u16 16) u80 80),Z2467,Z2467⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4972,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z183,Z3797,Z183,Z183⟩,⟨(R u93 Z1070 93),Z5114,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R (R Z5863 u60 60) u124 124),Z1833,Z1833⟩,Z2673⟩,⟨⟨Z476,Z4238,Z476,Z476⟩,⟨(R u93 Z1286 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,(R u24 Z2853 24)⟩,⟨⟨Z585,(R (R Z4544 u60 60) u124 124),Z585,Z585⟩,⟨(R Z1439 u60 60),Z5449,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2291 u124 124),(R (R Z6937 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R (R Z5009 u60 60) u124 124),Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5660 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1139,Z5150,Z1139,Z1139⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨Z502,Z4331,Z502,Z502⟩,⟨Z1343,Z5321,Z1343,Z1343⟩,⟨Z2209,Z6543,Z2209,Z2209⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z613 u80 80),Z4692,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z5494,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,(R (R Z7079 u16 16) u80 80),Z2382,Z2382⟩,Z3299⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z997,Z5057,Z997,Z997⟩,⟨(R u102 Z1756 102),Z5716,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2576 49),Z7688,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z4072,Z314,Z314⟩,⟨Z1190,Z5193,Z1190,Z1190⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6154,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R u102 Z2779 102)⟩,⟨⟨Z539,Z4404,Z539,Z539⟩,⟨Z1369,Z5368,Z1369,Z1369⟩,⟨Z2234,(R (R Z6780 u16 16) u80 80),Z2234,Z2234⟩,Z3016⟩,⟨⟨Z714,Z4906,Z714,Z714⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5088,Z1023,Z1023⟩,⟨Z1815,(R (R Z5776 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z7769 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4164,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u24 Z1210 24),Z5229,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z559,Z4470,Z559,Z559⟩,⟨Z1409,(R (R Z5412 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2255,Z6842,Z2255,Z2255⟩,(R Z3050 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4940,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5574 u60 60) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R Z7417 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z4980,Z932,Z932⟩,⟨(R u93 Z1594 93),Z5634,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1083 93),Z5126,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,(R Z2679 u124 124)⟩,⟨⟨Z486,(R (R Z4243 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1299 93),Z5297,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6394,Z2178,Z2178⟩,Z2867⟩,⟨⟨(R Z591 u16 16),(R (R Z4579 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,Z5457,Z1444,Z1444⟩,⟨(R u45 Z2297 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R (R Z5018 u60 60) u124 124),Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5690 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7473 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨(R Z1144 u88 88),Z5172,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z6042 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2764⟩,⟨⟨Z506,(R (R Z4357 u60 60) u124 124),Z506,Z506⟩,⟨Z1349,Z5329,Z1349,Z1349⟩,⟨Z2215,Z6574,Z2215,Z2215⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4700 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5499,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1001 24),Z5063,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1786 u39 39),Z5737,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),(R Z7705 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z4108,Z343,Z343⟩,⟨(R Z1195 u88 88),Z5203,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6238,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z2796⟩,⟨⟨Z544,(R (R Z4411 u60 60) u124 124),Z544,Z544⟩,⟨Z1383,Z5376,Z1383,Z1383⟩,⟨Z2238,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2238,Z2238⟩,Z3025⟩,⟨⟨(R Z722 u110 110),Z4910,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2449,Z7382,Z2449,Z2449⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z5096,Z1030,Z1030⟩,⟨Z1821,(R (R Z5787 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2647,Z7781,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4180 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1214 24),Z5237,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2151,(R (R Z6326 u16 16) u80 80),Z2151,Z2151⟩,(R u103 Z2830 103)⟩,⟨⟨Z563,(R (R Z4503 u60 60) u124 124),Z563,Z563⟩,⟨Z1413,Z5424,Z1413,Z1413⟩,⟨Z2269,(R Z6856 u104 104),Z2269,Z2269⟩,(R u126 Z3197 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4949 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z4996,Z958,Z958⟩,⟨(R Z1629 u16 16),(R (R Z5644 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1098 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,(R (R Z5971 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2693 49)⟩,⟨⟨Z492,(R (R Z4302 u60 60) u124 124),Z492,Z492⟩,⟨Z1321,(R (R Z5304 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2185 u110 110),(R Z6418 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z599,Z4659,Z599,Z599⟩,⟨Z1451,(R (R Z5461 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5043,Z989,Z989⟩,⟨(R Z1734 u38 38),(R (R Z5699 u60 60) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3882,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6078,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,(R u126 Z2771 126)⟩,⟨⟨Z510,Z4366,Z510,Z510⟩,⟨Z1355,Z5348,Z1355,Z1355⟩,⟨Z2222,(R Z6622 u104 104),Z2222,Z2222⟩,(R u126 Z2979 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4711 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5505,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,Z5069,Z1005,Z1005⟩,⟨(R u103 Z1796 103),Z5742,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),Z7740,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4119,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1199 u88 88),Z5209,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2050 8),(R (R Z6306 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2815⟩,⟨⟨Z548,Z4426,Z548,Z548⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2242,(R (R Z6792 u16 16) u80 80),Z2242,Z2242⟩,Z3042⟩,⟨⟨(R Z748 u16 16),Z4916,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5544,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2458 u16 16),(R (R Z7404 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3422⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3760,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1037 u88 88),Z5103,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,(R (R Z5844 u60 60) u124 124),Z1825,Z1825⟩,⟨(R Z2652 u60 60),(R Z7801 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5253,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2158,(R (R Z6342 u16 16) u80 80),Z2158,Z2158⟩,Z2835⟩,⟨⟨Z568,Z4527,Z568,Z568⟩,⟨Z1418,Z5430,Z1418,Z1418⟩,⟨Z2275,Z6865,Z2275,Z2275⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z894,Z4955,Z894,Z894⟩,⟨(R u29 Z1566 29),Z5593,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28720 ok28720)
