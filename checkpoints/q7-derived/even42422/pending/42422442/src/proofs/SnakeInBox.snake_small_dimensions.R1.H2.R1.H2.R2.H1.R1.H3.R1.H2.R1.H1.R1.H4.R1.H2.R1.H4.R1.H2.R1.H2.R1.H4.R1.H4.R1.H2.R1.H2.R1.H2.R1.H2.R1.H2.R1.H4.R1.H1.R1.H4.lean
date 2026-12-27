import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 828743699055116308) (lf 57349)) (node (lf 100617059360903) (lf 1080959579020197934) (lf 1153056760375722092) (lf 100617059360903)) (node (lf 12953575599) (lf 6715425583125804515368) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 1144024267454660680) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270279) (lf 9371765740242601426990) (lf 14564270279) (lf 14564270279)) (node (lf 128108608430249) (lf 1152999579059339272) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973581) (lf 3449251) (lf 9002983976757023670310) (lf 1140973581)) (node (lf 1482805) (lf 9297933711458680799248) (lf 1482805) (lf 1482805)) (node (lf 1974417) (lf 9298077853035035983936) (lf 1974417) (lf 1974417)) (node (lf 62129856913457) (lf 8560172030501967134728) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 900827138327379996) (lf 9003083065844430651448) (lf 1286173)) (node (lf 3825639465) (lf 7084324429206577840156) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 1130534357884059662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 8781713105571002810380) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335443) (lf 3391773) (lf 7969885233938512265236) (lf 1335443)) (node (lf 57728185999399) (lf 1008913530995081268) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 9371846801737359360040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820592747806859) (lf 3539277) (lf 1153022670682914852) (lf 909820592747806859)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9298239972726016966702) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 7231799291609604079624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3473791) (lf 1098979471933243440) (lf 14161191059)) (node (lf 134702591025301) (lf 8264952072126085890064) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 9371909869724328706120) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 9002983960264349253640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 532509) (lf 1144000075715338268) (lf 1153040265016705092) (lf 532509)) (node (lf 499755) (lf 8855247889082935050268) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1130538756333289492) (lf 778333) (lf 778333)) (node (lf 68727329366109) (lf 9002749776382260445198) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 128105521160359) (lf 1144014369366499382) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940559313576148996) (lf 7896017206044386557996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3514795) (lf 9003056033251550101540) (lf 112710479126669)) (node (lf 62125695688749) (lf 6420169578360718196752) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980237) (lf 9298167918430513791028) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091565) (lf 8781388844198808289288) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 1071975465952673840) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 8855301925681393827856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443285653) (lf 1130481580922486792) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 5534689831825006821388) (lf 16980549813) (lf 16980549813))) (node (node (lf 1466531) (lf 1135014319756378152) (lf 8707908146763358076998) (lf 1466531)) (node (lf 2056371) (lf 8265042150715703230492) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130522264732368932) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529086) (lf 1153022669206519822) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764917767) (lf 3473719) (lf 9002983967960930648086) (lf 4764917767)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 9298059827641410191404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 630578717843881992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215997189231337482) (lf 3211631) (lf 8560118003799113007142) (lf 1215997189231337482)) (node (lf 62126769446929) (lf 7379454313390888255504) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630351) (lf 9371864823832450269238) (lf 1630351) (lf 1630351)) (node (lf 140203907735787) (lf 891787497708060680) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972877321) (lf 1135014318145765392) (lf 7969876246530466807864) (lf 5972877321)) (node (lf 9076626847213796245654) (lf 9371909838938003128336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 1130493675819008012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323415) (lf 1107962482066325516) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412490009117514285188) (lf 1008913530458210348) (lf 9076861052532334362712) (lf 8412490009117514285188)) (node (lf 12953559197) (lf 9298239962830412316700) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1130538757541249062) (lf 14832738461) (lf 14832738461)) (node (lf 141304224686305) (lf 8707908115977032499214) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1098959680723877908) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1144009973803499566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564855) (lf 7379517376979811090472) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3211591) (lf 891802890870849572) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 1008918473160097859) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 8265006131814288850990) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 666607514862911496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473615) (lf 3219847) (lf 1153049059096592422) (lf 3288473615)) (node (lf 64325255864357) (lf 7084333429808762830864) (lf 64325255864357) (lf 64325255864357)) (node (lf 16175079629) (lf 9298122889031309770816) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662138928) (lf 9076680864566774104072) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 103364630315148) (lf 963859940924637212) (lf 7969885260326791331908) (lf 103364630315148)) (node (lf 466985) (lf 8264916049926136627228) (lf 466985) (lf 466985)) (node (lf 5973401673) (lf 1130485979774369812) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825528) (lf 1153052355886694412) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8781623037976501747732) (lf 872488965)) (node (lf 57727649128485) (lf 864791194952532022) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441906360) (lf 8855401018067335692328) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3473751) (lf 9002893903664964468772) (lf 42334217707533)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 7527136372163099492404) (lf 1925323) (lf 1925323)) (node (lf 62129722662989) (lf 8707538817509052563464) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1220629) (lf 734172510832263184) (lf 972885277557686320) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7084369458605781860368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449555) (lf 9371909871923351961676) (lf 16443449555) (lf 16443449555)) (node (lf 16577880275) (lf 8781695088973470040072) (lf 16577880275) (lf 16577880275))) (node (node (lf 6510092317) (lf 819747502097350696) (lf 9076861041537218084932) (lf 6510092317)) (node (lf 516123) (lf 7896026204447548293148) (lf 516123) (lf 516123)) (node (lf 778323) (lf 1130504671606538262) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 7969741115451901263886) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 8560117995003019984918) (lf 11074183301)) (node (lf 128104447385737) (lf 918839888039215168) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 7379517379178834346028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3342691) (lf 1153051257985663012) (lf 112711552835717)) (node (lf 35737416622097) (lf 7379400270195359711248) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758931085) (lf 7527136373262611120182) (lf 13758931085) (lf 13758931085)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 900827137522073616) (lf 1062977062656868400) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 8265042144118633463824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070428668052) (lf 1130494775062216712) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800691) (lf 738667307924226060) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414894044227608610) (lf 810742501865848876) (lf 9076861042636729712710) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 7896125283639350624284) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953199) (lf 8781532962685419290638) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 9076843001849941131286) (lf 11208302727)) (node (lf 1417261) (lf 1144019866924638272) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 9002641686692668473352) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 3375473) (lf 1153022670817132582) (lf 9731956871)) (node (lf 91882494649641645491191824) (lf 8855193839290336739344) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040681615) (lf 8855446061760190873654) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 1098953083654111240) (lf 17114734831) (lf 17114734831))) (node (node (lf 729109) (lf 756694358065217564) (lf 7969885253729721565240) (lf 729109)) (node (lf 35737953558581) (lf 9298239956233342550032) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 1130512367516958732) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365750) (lf 7969822179145682452492) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30239724216359) (lf 1135001672419401772) (lf 9076897081329353392216) (lf 30239724216359)) (node (lf 16980091061) (lf 7084324435803647606824) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 138001057775664) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345056) (lf 1153056754067488782) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 8560117993903508357140) (lf 1597573)) (node (lf 26940786663461) (lf 864790088998453300) (lf 26940786663461) (lf 26940786663461)) (node (lf 2089151) (lf 7527136365566029725736) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891))) (node (node (lf 900812293645844612) (lf 3424585) (lf 1071946878650023972) (lf 900812293645844612)) (node (lf 1062952877763625100) (lf 1080976073842098252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13490495625) (lf 8855337970971087274030) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110232232) (lf 7969660047360073564168) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473609) (lf 3441021) (lf 1153052357631524902) (lf 3288473609)) (node (lf 93091568025198314593337380) (lf 8264925050528321617936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101141137) (lf 9371954901322555981888) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 8707754990291166740488) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282651824268) (lf 1008913529384468508) (lf 9002902928456405270596) (lf 990895282651824268)) (node (lf 106115288703145) (lf 7084333436405832597532) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288969) (lf 1130504671472320532) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 7231799294908138962958) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 31339370061833) (lf 900827140072210486) (lf 31339370061833) (lf 31339370061833)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 140754334302278) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3391835) (lf 1153030367264423972) (lf 86321394720907)) (node (lf 855780147877691534) (lf 1144037463741677664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 6125057697579801018376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 774708755769425936) (lf 1107993268392067120) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 8264961079325340647440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836805) (lf 9372081008709192351820) (lf 14832836805) (lf 14832836805)) (node (lf 8389566579) (lf 9003074032256896827400) (lf 8389566579) (lf 8389566579))) (node (node (lf 6510092305) (lf 900827139132686376) (lf 1153055658179723332) (lf 6510092305)) (node (lf 1564861) (lf 7379562406379015110684) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 1130537656955863062) (lf 1007691) (lf 1007691)) (node (lf 141304224653501) (lf 972855590743572494) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 7969876227838769135638) (lf 1006706695)) (node (lf 1044928033423917192) (lf 963875879145463872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027664485213765386246) (lf 7527136367765052981292) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1130537662861443182) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 828753594659766310) (lf 7527046280383705464964)) (node (lf 26941055115281) (lf 8855139796094808195088) (lf 26941055115281) (lf 26941055115281)) (node (lf 121509793800333) (lf 9371810780636921724982) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 8560036922513145774088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 188437) (lf 1008895936393117712) (lf 1108015258624950320) (lf 188437)) (node (lf 135802102669479) (lf 7896125277042280857616) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130512367248523272) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 1153011673955860492) (lf 8523800631) (lf 8523800631))) (node (node (lf 95119098552453) (lf 878307491996762156) (lf 1153055658313941062) (lf 95119098552453)) (node (lf 4094074925) (lf 9371864809538799108124) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118554302) (lf 8707754993589701623822) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 9076897045045469675542) (lf 13355835527)) (node (lf 59926403964941) (lf 963880282359513160) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 9372026947921477763116) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 6124958618387998687240) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3482023) (lf 8781532975879558823974) (lf 11745222795)) (node (lf 3691421747) (lf 6641602564839673528336) (lf 3691421747) (lf 3691421747)) (node (lf 1843405) (lf 7896107289032050409536) (lf 1843405) (lf 1843405)) (node (lf 140203773485231) (lf 7305739390291907379208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 466953) (lf 783712101566103580) (lf 8707836081472738623544) (lf 466953)) (node (lf 4362543159) (lf 7379454319987958022172) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 1130534357749841932) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 7969876222341210996748) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952419553314) (lf 819750800632234030) (lf 9003074085033454960744) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 8855211866882985787432) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 138004279394352) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758318907584) (lf 1153003977911222292) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 9076626827968315326484) (lf 1597575)) (node (lf 31339370061863) (lf 963869282075697204) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 9371810772940340330536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3391821) (lf 7969822192339821985828) (lf 9597722763)) (node (lf 26941189316623) (lf 1144026463994478659) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 8855401021365870575662) (lf 15638143177) (lf 15638143177)) (node (lf 16040960235) (lf 9076464691784659927048) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 3359103) (lf 972878680487821360) (lf 9731940489)) (node (lf 134702322573461) (lf 7084360451406527102992) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 1153030365385375752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1556630) (lf 1134996726765027356) (lf 8707836088069808390212) (lf 1556630)) (node (lf 105565532897448) (lf 7084360458003596869660) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564384969) (lf 1130531059751780372) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 738668407435853838) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 1153055654958497812) (lf 4630814725)) (node (lf 101716168335525) (lf 1008906378532118582) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 9371729710346070769708) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130537661385048152) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3408225) (lf 9002983975657512042532) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 1144046255204073539) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249124504285601153036) (lf 9298077846437966217268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 7305649318299359805448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147990677) (lf 878297594512916496) (lf 1107994367903711280) (lf 12147990677)) (node (lf 65424767508503) (lf 7379562399781945344016) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564237461) (lf 9298240000213807661152) (lf 14564237461) (lf 14564237461)) (node (lf 13724936101522781798452) (lf 1153052355618258952) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 417827) (lf 1008913530189774888) (lf 8781623065464292442182) (lf 417827)) (node (lf 1564851) (lf 8855301932278463594524) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 137999715532836) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 7231952417295469838350) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 7969885235038023893014) (lf 1543626759)) (node (lf 1400875) (lf 1008913531800387648) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 9371810775139363586092) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3195245) (lf 1098969576328527910) (lf 1171471)) (node (lf 62125695672337) (lf 6420223621556246741008) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663175) (lf 9298059833138968330294) (lf 1663175) (lf 1663175)) (node (lf 62129856929839) (lf 9076545756577952743432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 188425) (lf 1080943082922860560) (lf 1108019656671526960) (lf 188425)) (node (lf 135801968320663) (lf 9371864802941729341456) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1130534357481406472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260759) (lf 828739301008605196) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 9076843038133824847960) (lf 125906229502117)) (node (lf 8389107757) (lf 9371909845535072895004) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 1130531060959739942) (lf 1810637) (lf 1810637)) (node (lf 141304359002305) (lf 8781623034677966864398) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1122313) (lf 3547567) (lf 7231871364596804927524) (lf 1122313)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460469257547055112) (lf 7379517380278345973806) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584161833) (lf 7969633025762309292040) (lf 7584161833) (lf 7584161833))) (node (node (lf 1171591) (lf 3252619) (lf 1153030367398641702) (lf 1171591)) (node (lf 16308936883) (lf 7527046280379342618640) (lf 16308936883) (lf 16308936883)) (node (lf 1974473) (lf 9371846814931498893376) (lf 1974473) (lf 1974473)) (node (lf 9372026984762366017710) (lf 9076626821371245559816) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330573028832359645192) (lf 864780749122306076) (lf 1153049060304551992) (lf 10330573028832359645192)) (node (lf 466999) (lf 9371702679952213475356) (lf 466999) (lf 466999)) (node (lf 1108004270019068102) (lf 1130511268139532302) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986815065) (lf 8560181039900245147660) (lf 7986815065) (lf 7986815065))) (node (node (lf 100617059377319) (lf 900827139535339566) (lf 9076870070726705397868) (lf 100617059377319)) (node (lf 4228309039) (lf 7084333443002902364200) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 138005219033136) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 891794094777827348) (lf 90117)) (node (lf 127005875364007) (lf 1080959575597277230) (lf 1153055660998295662) (lf 127005875364007)) (node (lf 1581247) (lf 7084360464600666636328) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3293509) (lf 1153012775078117412) (lf 110512261111943)) (node (lf 130304812884133) (lf 1144024269602144328) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 7379562416274619760686) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 5534689829625983565832) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854093) (lf 3473785) (lf 9076770953051996094502) (lf 26939175854093)) (node (lf 29140480991253) (lf 9371720687753653223440) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101173961) (lf 9371864829330008408128) (lf 15101173961) (lf 15101173961)) (node (lf 62129722695729) (lf 8707745983091911983112) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946329101) (lf 918823944650850332) (lf 1153052358839484472) (lf 1946329101)) (node (lf 466997) (lf 7379472334386467536924) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 1130537656418992142) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 9003074034455920082956) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1153030366190682132) (lf 1597587)) (node (lf 57727112241161) (lf 1080962877555081268) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 8265060171711282511912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3359063) (lf 7305793448880598712356) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 1144031961552699459) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3506559) (lf 1107986671322202160) (lf 12013723795)) (node (lf 103915996881045) (lf 8855247882485865283600) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 9298167929425630068808) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 9076770936559321677832) (lf 7986913395) (lf 7986913395))) (node (node (lf 794653) (lf 774711505823563816) (lf 8707908145663846449220) (lf 794653)) (node (lf 499739) (lf 9297969746852769595420) (lf 499739) (lf 499739)) (node (lf 761939) (lf 140754333892628) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 1153011674090078222) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 1153012774138593302) (lf 10000375941)) (node (lf 128104447402121) (lf 1144021519950659638) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 8264952087519248678956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3162467) (lf 1153049058962374692) (lf 112711552868493)) (node (lf 35737416622121) (lf 6641530507245635469328) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 9002749773083725561864) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159251) (lf 864770297789153296) (lf 1098997064119550000) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 9298023783451228373008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854691524) (lf 1130484879457419272) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443547829) (lf 666609713886167052) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 8781695123058330501190) (lf 1351717)) (node (lf 2056363) (lf 8855337961075482624028) (lf 2056363) (lf 2056363)) (node (lf 137453719142602) (lf 1130531060825522212) (lf 137453719142602) (lf 137453719142602)) (node (lf 14093884496544902398014) (lf 7305793436785970806798) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 9076770944255903072278) (lf 4765048839)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 6789032397843495747592) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215997189231337478) (lf 3244399) (lf 8707691956389057855526) (lf 1215997189231337478)) (node (lf 91880723694654925561987088) (lf 7527028265980833103888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1958031) (lf 8265105215404137693238) (lf 1958031) (lf 1958031)) (node (lf 132507192090799) (lf 972852292208689160) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5973155863) (lf 1144003925214478352) (lf 8560172056890246201400) (lf 5973155863)) (node (lf 9076653869361651826838) (lf 8855446040869469945872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1130494775330652172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 140746883989516) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526037914533249156) (lf 1080958479508570156) (lf 1153051261475323992) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 9372080982320913285148) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 140754334040102) (lf 16980353181) (lf 16980353181)) (node (lf 141304224686273) (lf 9076861011850404134926) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1107966880112836628) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1144009971319988270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1107986671322202139) (lf 1990887) (lf 1990887))) (node (node (lf 756683911430455428) (lf 3227975) (lf 972867685371478052) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 1008918479804039244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 8855301942174068244526) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461608) (lf 6789068426640514777096) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1140957193) (lf 3375485) (lf 8781713119864653971494) (lf 1140957193)) (node (lf 64325255864341) (lf 7379481334988652527632) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101173905) (lf 9371909865326282195008) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792527921200) (lf 1153029265873731592) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 120956816359564) (lf 963856087936163868) (lf 8560181070686570725444) (lf 120956816359564)) (node (lf 106115288719541) (lf 8855211860285916020764) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 1130493676355878932) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 7231790287708884205582) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1153040261795479572) (lf 1409359877)) (node (lf 31338833158153) (lf 864791188510081078) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 8855446054063609479208) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3490135) (lf 1153029267752779812) (lf 42334217805837)) (node (lf 131403384971407) (lf 1135030259721961539) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 7896071253637961613364) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 8781325793804024987656) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 702640711203520528) (lf 1044942872669356080) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 7379517363785671557136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352149) (lf 8855446073854818779212) (lf 14564352149) (lf 14564352149)) (node (lf 16577880243) (lf 9076842994153359736840) (lf 16577880243) (lf 16577880243))) (node (node (lf 532497) (lf 864783498371137576) (lf 1153051260133146692) (lf 532497)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1130522263792844822) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 9076545759876487626766) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 9076626829067826954262) (lf 13221666949)) (node (lf 128105521160329) (lf 918839882200670272) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3178857) (lf 1153052357497307172) (lf 112711552966797)) (node (lf 62126769446959) (lf 7526974222785304559632) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906611405) (lf 7896071254737473241142) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 7231871349203642138632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429905047) (lf 918813493921603600) (lf 1108013059601662000) (lf 14429905047)) (node (lf 101717107957911) (lf 8855337954478412857360) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269451923604) (lf 137997836484616) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896983) (lf 6789140486433576091660) (lf 7986896983) (lf 7986896983))) (node (node (lf 88255274378863047984037892) (lf 819749701120606252) (lf 1153051260267364422) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130538757407031332) (lf 6510321693) (lf 6510321693)) (node (lf 1153061709118619886) (lf 9002893891570336563214) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 1153049058022850582) (lf 13355786375)) (node (lf 26941055131685) (lf 1144021520621748288) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 8855446056262632734764) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 5460875831733246869512) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3408241) (lf 7305793449980110340134) (lf 11745239183)) (node (lf 91882494649641645491159056) (lf 9297915697060171284496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040648847) (lf 9298167919530025418806) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 1107960283043069960) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825377289) (lf 774708756574732316) (lf 8560181064089500958776) (lf 3825377289)) (node (lf 31339772813353) (lf 9372026932528314974224) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 1130522263121756172) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 8707691942095406694412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30239724199943) (lf 1135014320024813612) (lf 1153055659521900632) (lf 30239724199943)) (node (lf 12684992669) (lf 7379472340983537303592) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 138001863180336) (lf 1843297) (lf 1843297)) (node (lf 1157564759124345024) (lf 6789077440436839301140) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 8707691946493453205524) (lf 1138823)) (node (lf 31338833174565) (lf 900818886352986164) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 972885277557686299) (lf 1925315) (lf 1925315))) (node (node (lf 900812294115631238) (lf 3457353) (lf 1098968476816900132) (lf 900812294115631238)) (node (lf 1433647) (lf 1135019267223158860) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 9298059828740921819182) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 8559955857719852957704) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 79724190736521) (lf 3473789) (lf 1153055656166457382) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 8855220860888101011472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174882961) (lf 9372026958916594040896) (lf 16174882961) (lf 16174882961)) (node (lf 141303419363561) (lf 8781541966586139164680) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12819030159) (lf 1080953531236483100) (lf 9076689904751377694788) (lf 12819030159)) (node (lf 864792845495992488) (lf 7895990175650529263644) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 794713) (lf 1130511268542185492) (lf 794713) (lf 794713)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 9076861015148939018260) (lf 4630618117)) (node (lf 57728186064937) (lf 918834384642531382) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1130531064315183192) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3440987) (lf 8560262117887677497380) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 1135039058432458864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601153092) (lf 9371810779537410097204) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 738665108900970504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147925139) (lf 774698305241579536) (lf 140750642249776) (lf 12147925139)) (node (lf 1499191) (lf 8855256889685120040976) (lf 1499191) (lf 1499191)) (node (lf 16443482329) (lf 8855446079352376918102) (lf 16443482329) (lf 16443482329)) (node (lf 7852679221) (lf 9076861008551869251592) (lf 7852679221) (lf 7852679221))) (node (node (lf 303139) (lf 918826693899681832) (lf 1153056757691367492) (lf 303139)) (node (lf 1548467) (lf 7527136358968959959068) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 1130538756467507222) (lf 614427) (lf 614427)) (node (lf 9445872513900345131228) (lf 1062927584633159694) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 8707745990788493377558) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 963877535526600768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 7896071249239915102252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130538762373087342) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582794) (lf 3359083) (lf 972868784883105830) (lf 7527046286980976582794)) (node (lf 62125695672361) (lf 9297861653864642740240) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886822541) (lf 7896107283534492270646) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 8707610875103090622472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675913) (lf 1008885487811190800) (lf 140753326932016) (lf 1543675913)) (node (lf 135802102669463) (lf 8265060158517142978576) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1130522262853320712) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 747674507178983436) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517145063557) (lf 900827139401121836) (lf 1153056757825585222) (lf 99517145063557)) (node (lf 4094074909) (lf 8265105201110486532124) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 1130511269750145062) (lf 1843421) (lf 1843421)) (node (lf 1148555360443678910) (lf 1153030365788028942) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 1153056754604359702) (lf 11208417415)) (node (lf 26941055082509) (lf 963880284506996808) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 7084360467899201519662) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161895) (lf 6789041405042750504968) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171595) (lf 3506545) (lf 9076680881059448520742) (lf 1171595)) (node (lf 7717969971) (lf 6715389541134645952528) (lf 7717969971) (lf 7717969971)) (node (lf 1974477) (lf 8265042170506912530496) (lf 1974477) (lf 1974477)) (node (lf 17114718439) (lf 7969822176946659196936) (lf 17114718439) (lf 17114718439))) (node (node (lf 729097) (lf 810737553593761820) (lf 8781623057767711047736) (lf 729097)) (node (lf 4362543159) (lf 7895963154052764991516) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 140754333827084) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 8560172032700990390284) (lf 7986913385) (lf 7986913385))) (node (node (lf 88859811084653856798556166) (lf 864786796906020910) (lf 9076861061328427384936) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 9297933724652820332584) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 138004547862576) (lf 17248821465) (lf 17248821465)) (node (lf 1157563658807279808) (lf 6125057704176870785044) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 1153022669609173012) (lf 1204363)) (node (lf 26940786663433) (lf 963877534721294388) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744825) (lf 7896107275837910876200) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 1130533261996294212) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3440973) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 61026184060967) (lf 1008923970718318659) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270217) (lf 8855446057362144362542) (lf 14564270217) (lf 14564270217)) (node (lf 15906726091) (lf 1153002877594271752) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 3383707) (lf 1044936275599491120) (lf 79724123619464)) (node (lf 103916265447589) (lf 7379508356586416799760) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718232147) (lf 8265105225299742343240) (lf 7718232147) (lf 7718232147)) (node (lf 16175177961) (lf 8560262102494514708488) (lf 16175177961) (lf 16175177961))) (node (node (lf 1556622) (lf 1134992876326379548) (lf 8781623064364780814404) (lf 1556622)) (node (lf 105565532881064) (lf 7379508363183486566428) (lf 105565532881064) (lf 105565532881064)) (node (lf 123709622509769) (lf 1130533258775068692) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 6789140487533087719438) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 1153056754470141972) (lf 9463472261)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 7084360466799689891884) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130538760896692312) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3440993) (lf 9076770951952484466724) (lf 86321394720901)) (node (lf 26941189365801) (lf 1144052852273938499) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939107644646129676) (lf 9371864822732938641460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 7969732104954111623176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147925125) (lf 810737552788455440) (lf 140750776483888) (lf 12147925125)) (node (lf 65424633258023) (lf 7527136352371890192400) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449493) (lf 9372026976508780085344) (lf 16443449493) (lf 16443449493)) (node (lf 16980549875) (lf 1153055654153191432) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351843) (lf 1080956280485314600) (lf 9002983994349209714758) (lf 1351843)) (node (lf 1564843) (lf 9298023790048298139676) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130504672546062372) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 7305739393590442262542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 9002902903167637831702) (lf 2617368583)) (node (lf 3154485291) (lf 1080969474624847936) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 140754334695542) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 1107976775717486630) (lf 9961448974183116652550)) (node (lf 35737416572945) (lf 6641584550441164013584) (lf 35737416572945) (lf 35737416572945)) (node (lf 1958091) (lf 9371846809433940754486) (lf 1958091) (lf 1958091)) (node (lf 69826572574767) (lf 1153012773199069192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 466967) (lf 1080971122617221136) (lf 140753863868464) (lf 466967)) (node (lf 7010591510958326464662) (lf 8265105194513416765456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1130537656016338952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 972854491231944716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229436549) (lf 963864884029186092) (lf 1153049062452035672) (lf 125906229436549)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 2072797) (lf 1130533259983028262) (lf 2072797) (lf 2072797)) (node (lf 141304358904033) (lf 9002983963562884136974) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2751602697) (lf 3178821) (lf 7969741127546529169444) (lf 2751602697)) (node (lf 90673421238059478307651620) (lf 1080973874818842696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532526851584983048) (lf 7896026214343152943150) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047028777) (lf 8707502788712033533960) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433743) (lf 3375481) (lf 8560262118987189125158) (lf 1433743)) (node (lf 12282388627) (lf 7895981161854204739600) (lf 12282388627) (lf 12282388627)) (node (lf 1646737) (lf 7896125303430559924288) (lf 1646737) (lf 1646737)) (node (lf 1974385) (lf 1153022668803866632) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 864776894858919964) (lf 9003074058645175894072) (lf 237595)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 972895731106496662) (lf 1130512367651176462) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986815033) (lf 8560262104693537964044) (lf 7986815033) (lf 7986815033))) (node (node (lf 127005338443943) (lf 1008901984982138926) (lf 1153052362329145452) (lf 127005338443943)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 17181925424) (lf 942187) (lf 942187)) (node (lf 3449251) (lf 9002749779680795328532) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 972858889278455828) (lf 90119)) (node (lf 6715398561535624495238) (lf 1080971124630487086) (lf 1153056760509939822) (lf 6715398561535624495238)) (node (lf 17114341567) (lf 7379508369780556333096) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3342661) (lf 828752495148138532) (lf 92918464454789)) (node (lf 130303739076749) (lf 963882476215304259) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 7527136368864564609070) (lf 13490512009) (lf 13490512009)) (node (lf 128108474212521) (lf 6051198663690790535176) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140973577) (lf 3539321) (lf 1153040263003439142) (lf 1140973577)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174915785) (lf 8265105220901695832128) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792662171752) (lf 8781532959386884407304) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85837127663780156267462668) (lf 918820090991370268) (lf 1153055657374416952) (lf 85837127663780156267462668)) (node (lf 4362543145) (lf 7527046286976412385308) (lf 4362543145) (lf 4362543145)) (node (lf 6510288983) (lf 1130538755930636302) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 9076861010750892507148) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1144013269854871604) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922748) (lf 9298077839840896450600) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 1130522267014070342) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3408215) (lf 7969876235535350530084) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181279307) (lf 7084369478396991160372) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712141) (lf 7969669054559328321544) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 3539327) (lf 140749836845104) (lf 14161207443)) (node (lf 134702322458773) (lf 9297969740255699828752) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 9371954905720602493000) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1153040260990173192) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362313745) (lf 783718705078321192) (lf 9076843027138708570180) (lf 4362313745)) (node (lf 516147) (lf 7084369465202851627036) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1130494776001740822) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 6789149494732342476814) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 140747555078166) (lf 11074117765)) (node (lf 101716168319113) (lf 900825483422752832) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495621) (lf 8855247897879028072492) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 1130538761970434152) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3195235) (lf 9003074047650059616292) (lf 95118293049477)) (node (lf 26941189333009) (lf 6715317483540607893520) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832738501) (lf 9298239976024551850036) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 1153011673687425032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 878307490117713936) (lf 1108004263508508720) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 9371810759746200797200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679371776148) (lf 1130485978969063432) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1135041812513980596) (lf 9002677717688710758412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29140078370853) (lf 783720904101576748) (lf 9076843028238220197958) (lf 29140078370853)) (node (lf 1126004373065187498) (lf 9298059818845317169180) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 1130533259848810532) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 7969876223440722624526) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 1153040261929697302) (lf 9597689991)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 8265060173910305767468) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 7969624018563054534664) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 3285391) (lf 9002839861568947552294) (lf 9731956875)) (node (lf 91882494649641645491191848) (lf 7895963147455695224848) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16040681671) (lf 8855401025763917086774) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735783) (lf 1044909887320358920) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 172041) (lf 1143993478645571600) (lf 8781532985775163473976) (lf 172041)) (node (lf 9076653868811560468630) (lf 9298167898639304491024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 137998104920076) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 7231952416195958210572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 1080971124496269356) (lf 9076870059731589120088) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 6420241649148895789096) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 101158828245019) (lf 6510338135) (lf 6510338135)) (node (lf 141304224555201) (lf 1153051256509267982) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 140747420860436) (lf 1204357)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 8264961092519480180776) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1130538758749208632) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3293511) (lf 1044925280483147812) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 1080976071694614604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564270277) (lf 9371810776238875213870) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 7231790284410349322248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175837705) (lf 3391869) (lf 9076861025044543668262) (lf 26939175837705)) (node (lf 64324987297813) (lf 7527055287578597376016) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174915729) (lf 8855446067257749012544) (lf 16174915729) (lf 16174915729)) (node (lf 132507192107241) (lf 7969885227341442498568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120958896808084) (lf 1008895937198424092) (lf 8707755023276515573828) (lf 120958896808084)) (node (lf 101717107974313) (lf 9297933718055750565916) (lf 101717107974313) (lf 101717107974313)) (node (lf 729175) (lf 1130494775867523092) (lf 729175) (lf 729175)) (node (lf 1693418338057388088) (lf 9002677718788222386190) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8707908119275567382548) (lf 2483101701)) (node (lf 57728185999397) (lf 878307492667850806) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 9371954888128416448552) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 3539287) (lf 7969885242734605287460) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 1135030264486920288) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 8265006135112823734324) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 9076473698983914684424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3556941829) (lf 878287698908119056) (lf 1062957271447273520) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 7527091316375616405520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 9298167931624653324364) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 1153049057083326472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 794641) (lf 900812289282998307) (lf 9003083072441500418116) (lf 794641)) (node (lf 417819) (lf 8855256896282189807644) (lf 417819) (lf 417819)) (node (lf 778267) (lf 1130531059885998102) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 1153012773601722382) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 1153022669743390742) (lf 13221798021)) (node (lf 828755251310133384) (lf 918841539252813888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 56630687899719) (lf 8264961094718503436332) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274567) (lf 1130538762238869612) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 1153055656032239652) (lf 6346382602072256233604)) (node (lf 62125695688721) (lf 7895909104260166680592) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832738445) (lf 8265006136212335362102) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 7305658325498614562824) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145159) (lf 918841536031588368) (lf 140753058463792) (lf 118209782145159)) (node (lf 105015777091735) (lf 9298059812248247402512) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854576788) (lf 1130504670667014152) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986896951) (lf 7969732107153134878732) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274414891845003001860) (lf 864785697394393132) (lf 1153052359779008582) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 8855355975473992138780) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 140754334023716) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 1153029266276384782) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 9076861016248450646038) (lf 10134610055)) (node (lf 59926672416811) (lf 918844280247222339) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964745) (lf 9298167914032467279916) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 5534662808028219293704) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187983) (lf 3441009) (lf 7969876236634862157862) (lf 1187983)) (node (lf 91882494649641645356941328) (lf 9371702673355143708688) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 130855441318030) (lf 9371954895824997842998) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 140746615554056) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972860937) (lf 878296495806578716) (lf 1153030368606601272) (lf 5972860937)) (node (lf 3825655861) (lf 9372080975723843518480) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130531059214909452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1153022669072302092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 56628540203047) (lf 1144008874291871788) (lf 1153056759033544792) (lf 56628540203047)) (node (lf 16980091053) (lf 7527046293573482151976) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 138001997414448) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124213952) (lf 7969669061156398088212) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 8781478922788425629716) (lf 1204359)) (node (lf 22542605918217) (lf 900827139937992756) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575921) (lf 8855301938875533361192) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 972885279906660420) (lf 1925283) (lf 1925283))) (node (node (lf 900812294115631236) (lf 3490121) (lf 1107975676205858852) (lf 900812294115631236)) (node (lf 26941189349415) (lf 1135019264605519939) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502109321) (lf 8265060175009817395246) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 8707529810309797806088) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956877) (lf 3506557) (lf 882806686598234160) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 9297942718657935556624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16175079569) (lf 9372081002112122585152) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 9002902895471056437256) (lf 16175194345) (lf 16175194345))) (node (node (lf 12751913102) (lf 1080949679992627228) (lf 1153030369411907652) (lf 12751913102)) (node (lf 105565532897460) (lf 8264925057125391384604) (lf 105565532897460) (lf 105565532897460)) (node (lf 729161) (lf 1130512368053829652) (lf 729161) (lf 729161)) (node (lf 1007723) (lf 8707538820807587446798) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 1153051256911921172) (lf 2483200005)) (node (lf 57727649128457) (lf 963877534855512118) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130533263338471512) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3318163) (lf 8707836070477622345764) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 1135039055815114819) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249052438445024641036) (lf 8265042163909842763828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091627) (lf 6789140484234552836104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 783715955024183312) (lf 972886377069330480) (lf 99516339626117)) (node (lf 31339772698647) (lf 9297978747454954586128) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 9298167937122211463254) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 1153051256106614792) (lf 8389566517) (lf 8389566517))) (node (node (lf 319523) (lf 918841537642201128) (lf 8560262136579375169606) (lf 319523)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 140754333909014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131196) (lf 1098956382188994574) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 9076680872263355498518) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1008911880586788928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 140754334629998) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3391851) (lf 1044926379994775590) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 9371648630159615164432) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 8265042165009354391606) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 8781397851398063046664) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393685) (lf 1008913528579162128) (lf 1108016358136594480) (lf 3825393685)) (node (lf 100617327796375) (lf 8855355968876922372112) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1130531058946473992) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798647) (lf 8707610877302113878028) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229469349) (lf 918828892922937388) (lf 8707908156658962727000) (lf 125906229469349)) (node (lf 8389107765) (lf 8855401011470265925660) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002353) (lf 8560262105793049591822) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 747687701318516772) (lf 13355901063)) (node (lf 59926672416805) (lf 1008916278633300040) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161893) (lf 7231763262812585050120) (lf 7584161893) (lf 7584161893))) (node (node (lf 11745222795) (lf 3178869) (lf 1153029267886997542) (lf 11745222795)) (node (lf 12282405043) (lf 7084324422609508073488) (lf 12282405043) (lf 12282405043)) (node (lf 1679505) (lf 8855337980866691924032) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 729145) (lf 819744752848519196) (lf 9076770962947600744504) (lf 729145)) (node (lf 3825655849) (lf 8264898035527627112476) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 1130494775464869902) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 9002893890470824935436) (lf 7986913369) (lf 7986913369))) (node (node (lf 88859811120682653817520134) (lf 864786790463569966) (lf 1153051262549065832) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 9371720700947792756776) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 138004682096688) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162371) (lf 738671705970737172) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 7969876226739257507860) (lf 1335435)) (node (lf 57727649128487) (lf 1008905283517022260) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728441) (lf 8265042157312772997160) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 1130534361507938372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3457357) (lf 8707691955289546227748) (lf 11476787339)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 9298167915131978907694) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 6124994647185017716744) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3408255) (lf 1062950674377408560) (lf 10134659219)) (node (lf 101716973625493) (lf 7527082309176361648144) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 8855401035659521736776) (lf 1761491) (lf 1761491)) (node (lf 17248952557) (lf 8707836055084459556872) (lf 17248952557) (lf 17248952557))) (node (node (lf 12751913102) (lf 1135014318951071772) (lf 9002983993249698086980) (lf 12751913102)) (node (lf 516157) (lf 7527082315773431414812) (lf 516157) (lf 516157)) (node (lf 15101272265) (lf 1130534358286712852) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 738672805482364950) (lf 10000343173)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336097181701) (lf 7379508371979579588652) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676933) (lf 140754334449752) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3473761) (lf 1153040262869221412) (lf 95117487743109)) (node (lf 35737416622125) (lf 6198808649475800924176) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601103884) (lf 8265105214304626065460) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733704834072708) (lf 819744752043212816) (lf 1044953867785797680) (lf 810733704834072708)) (node (lf 65425170161703) (lf 7896071233846752313360) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443482309) (lf 9372081019704308629600) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 1153056753664835592) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 1080971124227833896) (lf 9076770970644182138950) (lf 1368227)) (node (lf 2056383) (lf 9371810766343270563868) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130511269615927332) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 7969822180245194080270) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 1153030366324899862) (lf 4764852231)) (node (lf 7181033515) (lf 1080969471201927232) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 8265042159511796252716) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375))) (node (node (lf 1215980696489771014) (lf 3309933) (lf 140748628820006) (lf 1215980696489771014)) (node (lf 62126769446953) (lf 6715371526736136437776) (lf 62126769446953) (lf 62126769446953)) (node (lf 1663119) (lf 8265060179407863906358) (lf 1663119) (lf 1663119)) (node (lf 13503521126143666995246) (lf 828737101985349640) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 729111) (lf 1134996725959720976) (lf 140753998102576) (lf 729111)) (node (lf 9076653869361651925158) (lf 8855401004873196158992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130538755527983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 1062926485121531916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641602578041397330052) (lf 1008900885470511148) (lf 8781713147352444665944) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 9298167905236374257692) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 1130534359494672422) (lf 1810589) (lf 1810589)) (node (lf 141304358904001) (lf 9076770939857856561166) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 8560036937906308562980) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 1135017065582231619) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 8264961095818015064110) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 8781289765007005958152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 3408249) (lf 8707836071577133973542) (lf 1187857)) (node (lf 16308953267) (lf 8264916043329066860560) (lf 16308953267) (lf 16308953267)) (node (lf 1974497) (lf 8265060184905422045248) (lf 1974497) (lf 1974497)) (node (lf 62129856946281) (lf 7305793433487435923464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 221203) (lf 878307490923020316) (lf 9076861034940148318264) (lf 221203)) (node (lf 4362543157) (lf 6641602571436743295004) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270019068054) (lf 1130522263255973902) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986683961) (lf 8707836057283482812428) (lf 7986683961) (lf 7986683961))) (node (node (lf 127005875314855) (lf 1008901980485607470) (lf 9076897092324469669996) (lf 127005875314855)) (node (lf 8523341871) (lf 8264925063722461151272) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130511270958104632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1153011674492731412) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1062930883168043028) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1135002771931029550) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 7084369471799921393704) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3162439) (lf 882795691481890852) (lf 110512261111941)) (node (lf 846771849111306380) (lf 1008918477656555596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 7896071250339426730030) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 6124985639985762959368) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 3187075) (lf 8707908129171172032550) (lf 26939175854089)) (node (lf 31339638464533) (lf 6715398548333900709904) (lf 31339638464533) (lf 31339638464533)) (node (lf 13758963857) (lf 8855401031261475225664) (lf 13758963857) (lf 13758963857)) (node (lf 1657386792662171696) (lf 9002893888271801679880) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 103914386137229) (lf 918841536836894748) (lf 1153056756886061112) (lf 103914386137229)) (node (lf 532537) (lf 7895981168451274506268) (lf 532537) (lf 532537)) (node (lf 6510288983) (lf 140754333843470) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 1153051256375050252) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8707836061681529323540) (lf 1089541)) (node (lf 26940786647049) (lf 1144021519816441908) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441922744) (lf 8265105207707556298792) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3424599) (lf 8781532974780047196196) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 8264961099116549947444) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 8559964864919107715080) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 702640709056036880) (lf 891820483057057840) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 9371756716550672252944) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352197) (lf 9372081006510169096264) (lf 14564352197) (lf 14564352197)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509797393) (lf 810740302842593320) (lf 1153049061109858372) (lf 6509797393)) (node (lf 516139) (lf 7379517370382741323804) (lf 516139) (lf 516139)) (node (lf 761883) (lf 137998776008726) (lf 761883) (lf 761883)) (node (lf 14020088513050675216444) (lf 7231871352502177021966) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 128105521160357) (lf 900827140743299136) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369543813) (lf 9297969755648862617644) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 140754334580840) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3309923) (lf 9076861023945032040484) (lf 112710479093893)) (node (lf 62125695688745) (lf 7084252365015470014480) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906480325) (lf 7379562420672666271798) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 747672308155727880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282159239) (lf 900799095143686160) (lf 140751984590896) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 7527172381168909221904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854691476) (lf 1130493675550572552) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 1153002877862707212) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 783720897659125804) (lf 1153049061244076102) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 8707745986390446866446) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 1144019869408149568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 9298077842039919706156) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3342703) (lf 9076626837863919976486) (lf 9731956875)) (node (lf 91882494582086001678942224) (lf 8264898028930557345808) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13624729743) (lf 9371909859828724056118) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 1062924286098276360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 466965) (lf 1144021517400522768) (lf 1153029269094957112) (lf 466965)) (node (lf 1515577) (lf 9371954874934276915216) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 1130504670935449612) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280365782) (lf 7305739392490930634764) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368103) (lf 1135001675037114412) (lf 1153052360986968152) (lf 1368103)) (node (lf 12685058205) (lf 6641602578033813061672) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 101163324604464) (lf 8523620447) (lf 8523620447)) (node (lf 141303419248833) (lf 1153052356020912142) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 7969822183543728963604) (lf 1335429)) (node (lf 1384489) (lf 864790095440904244) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 7379562412976084877352) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 140754334187576) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3342663) (lf 1062939679261065252) (lf 7379454313395251101828)) (node (lf 8707709974640019669132) (lf 1080976068271767619) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 8265042160611307880494) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 7305577260705321746440) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 3416479) (lf 1153051258119880742) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 7895990169053459496976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079625) (lf 9298167925027583557696) (lf 16175079625) (lf 16175079625)) (node (lf 141303419363565) (lf 8560181037701221892104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120958896808076) (lf 1008892084880957468) (lf 8781541999571487998020) (lf 120958896808076)) (node (lf 106115288719529) (lf 9371720694350722990108) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 137998641790996) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 6124994650483552600078) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 1153049057888632852) (lf 4630585349)) (node (lf 57727112224777) (lf 900819985864613942) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 9298239969427482083368) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 9002902910864219226148) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1153003977105915912) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 756694357259911184) (lf 1098986069003108400) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7896026197850478526480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161584277) (lf 9371954907919625748556) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 8781713103371979554824) (lf 2007157) (lf 2007157))) (node (node (lf 794689) (lf 900812295390167080) (lf 1153052359644790852) (lf 794689)) (node (lf 94905178124558540946620442) (lf 9371765730346996776988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 1130534358420930582) (lf 680011) (lf 680011)) (node (lf 141304224653533) (lf 828740400520232974) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3211569) (lf 7305793441184017317910) (lf 1105927)) (node (lf 1044936279962468516) (lf 963875884313002048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504451858498) (lf 7379562415175108132908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 140754334613612) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 1153056755543883812) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 8264843985735028801552) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 8855301946572114755638) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 7969741112153366380552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870385950048390) (lf 963849490866397200) (lf 1099008059235991600) (lf 963870385950048390)) (node (lf 101717107859607) (lf 9371846788543219826704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 9002749775282748817420) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413531813) (lf 864785690951942188) (lf 9076897071433748742214) (lf 99517413531813)) (node (lf 8389140541) (lf 9298077833243826683932) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 137999849750566) (lf 6241755165) (lf 6241755165)) (node (lf 1153061709118619838) (lf 7969885230639977381902) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 1153052356557783062) (lf 11208351879)) (node (lf 59926403964965) (lf 918844288233209928) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 9371954890327439704108) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 6051171642093026263048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3457393) (lf 8707745999584586399782) (lf 11745239183)) (node (lf 1466419) (lf 6420241635954756255760) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 7527172407557188288576) (lf 1679561) (lf 1679561)) (node (lf 17114718443) (lf 7231952413996934955016) (lf 17114718443) (lf 17114718443))) (node (node (lf 5973155861) (lf 783715955829489692) (lf 8560262128882793775160) (lf 5973155861)) (node (lf 3825655861) (lf 7084306414808068325404) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050110474928310) (lf 7305793435686459179020) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88858040197222780681601030) (lf 1144008871808360492) (lf 8781713156148537688168) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 8264916056523206393896) (lf 16980091037) (lf 16980091037)) (node (lf 15101305049) (lf 138003205521456) (lf 15101305049) (lf 15101305049)) (node (lf 9482770506746634698944) (lf 8707538824106122330132) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 9002839851673342902292) (lf 1335431)) (node (lf 57727112241189) (lf 918833285130903604) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 9298023796645367906344) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 1130522266879852612) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3375437) (lf 140748494602276) (lf 1006739467)) (node (lf 34637904994343) (lf 1135019269370642508) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595131529) (lf 8265105211006091182126) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 8781316786604770230280) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956873) (lf 3539325) (lf 891813885987192880) (lf 9731956873)) (node (lf 101716973740197) (lf 9371729694952907980816) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069563076752) (lf 7896125307828606435400) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17248952559) (lf 9076689871766028861448) (lf 17248952559) (lf 17248952559))) (node (node (lf 1228942) (lf 1080971123422527516) (lf 8560262135479863541828) (lf 1228942)) (node (lf 101717040857256) (lf 8855220867485170778140) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101272279) (lf 1130522263658627092) (lf 15101272279) (lf 15101272279)) (node (lf 2072827) (lf 1153003977508569102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 1153052356423565332) (lf 4630683653)) (node (lf 57728185999369) (lf 1008906383028650038) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 8855220876281263800364) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130534362850115672) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3375457) (lf 8781623046772594769956) (lf 112710479093899)) (node (lf 1071961176664260750) (lf 1135039060579942512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124496039062568972) (lf 8855355988668131672116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873069) (lf 7231862342004387381256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312389) (lf 783705504496336912) (lf 1044943972181000240) (lf 10537312389)) (node (lf 65424767508519) (lf 9371765723749927010320) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449541) (lf 9371954913417183887446) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 9003083039456151584776) (lf 7852564533) (lf 7852564533))) (node (node (lf 352291) (lf 1008898686447255592) (lf 8707836089169320017990) (lf 352291)) (node (lf 2056381) (lf 8265006121918684200988) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 140747018207246) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 1153029266813255702) (lf 4764803079)) (node (lf 1044936279962452104) (lf 1008911876090257472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 8855301941074556616748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1130538762775740532) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582788) (lf 3457387) (lf 1062940778772693030) (lf 7527046286980976582788)) (node (lf 62126769446957) (lf 6346436645261274316816) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 8855337975369133785142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 1080953530431176720) (lf 140753461166128) (lf 5972877333)) (node (lf 135801968418967) (lf 9298077826646756917264) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1153012773467504652) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413499013) (lf 918828887084392492) (lf 8781695132953935151192) (lf 99517413499013)) (node (lf 4094009373) (lf 9298122869240100470812) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002337) (lf 8707836058382994440206) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 59926672416781) (lf 1008916274136809539) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 7084369475098456277038) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 7305550239107557474312) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222791) (lf 3277173) (lf 7969885243834116915238) (lf 11745222791)) (node (lf 12148170899) (lf 7379472327789397770256) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 9298059838636526469184) (lf 1843401) (lf 1843401)) (node (lf 17114718383) (lf 8707691939896383438856) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155849) (lf 819740898585133084) (lf 1153040264211398712) (lf 5973155849)) (node (lf 3825655849) (lf 8855193845887406506012) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1130504671069667342) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 7969885229540465754124) (lf 7986913337) (lf 7986913337))) (node (node (lf 88859811120685952352403462) (lf 878307492130979886) (lf 1153056760107286632) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 6715398561528040243240) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 138005084799024) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8560027921910960783380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 1153029266679037972) (lf 1597579)) (node (lf 31338833174537) (lf 1008905279020490804) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624304824) (lf 8855337967672552390696) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 1130537660042870852) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3490125) (lf 8781478931584518651940) (lf 13624270987)) (node (lf 61026049810471) (lf 1080981565829988419) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 9371954891426951331886) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 6789077433839769534472) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3441023) (lf 1071957873766367280) (lf 12013707411)) (node (lf 134702591025317) (lf 7896017190651223769104) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 9298122893429356281928) (lf 1990867) (lf 1990867)) (node (lf 17248952553) (lf 8781623031379431981064) (lf 17248952553) (lf 17248952553))) (node (node (lf 237585) (lf 1144003926019784732) (lf 9076770969544670511172) (lf 237585)) (node (lf 499763) (lf 8264952078723155656732) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 1130537656821645332) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 7969732108252646506510) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 7231871356900223533078) (lf 11074084997)) (node (lf 101716168335497) (lf 1135007169977540662) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3490145) (lf 8707908128071660404772) (lf 95118293082253)) (node (lf 26941189365777) (lf 6346382602065745772560) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980293) (lf 8855446060660679245876) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091597) (lf 8707601867903835865096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 819734301515366416) (lf 1062968266563715120) (lf 1237015)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832672917) (lf 1130480481410842632) (lf 14832672917) (lf 14832672917)) (node (lf 139104664461493) (lf 8707502790911056789516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400995) (lf 1134999476013858856) (lf 1153040265150922822) (lf 1400995)) (node (lf 1466539) (lf 7896107269240841109532) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 8781478919489890746382) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 8560262110191096102934) (lf 2617434119)) (node (lf 11745468587) (lf 1080971125838446656) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 8855337969871575646252) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 5534653800828964536328) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 7969822193439333613606) (lf 9961448974183116652550)) (node (lf 62125695639569) (lf 7084306408210998558736) (lf 62125695639569) (lf 62125695639569)) (node (lf 1958087) (lf 9298077847537477845046) (lf 1958087) (lf 1958087)) (node (lf 13503584176538450182190) (lf 882780298319101960) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3825393673) (lf 1134986279256612880) (lf 7305793459875714990136) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 9298122862643030704144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 140754333794312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310421687) (lf 1098955282677366796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113757855906) (lf 1008900880973979692) (lf 9003074076237361938520) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 9371954881531346681884) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1130537658029604902) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 1153040261392826382) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4899282953) (lf 3227973) (lf 8707610890496253411364) (lf 4899282953)) (node (lf 130303739125925) (lf 1135017070347386952) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 8855256906177794457646) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 9002650693891923230728) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9346855575561) (lf 3424633) (lf 8781623047872106397734) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 8855211853688846254096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843345) (lf 8855355995265201438784) (lf 1843345) (lf 1843345)) (node (lf 62129856946225) (lf 7969876220142187741192) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 221195) (lf 900805692213452828) (lf 1153051259327840312) (lf 221195)) (node (lf 3825639465) (lf 6715389547731715719196) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 1130531059349127182) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7852597337) (lf 9002983962463372509196) (lf 7852597337) (lf 7852597337))) (node (node (lf 127004935774343) (lf 1008913530592428078) (lf 1153055660864077932) (lf 127004935774343)) (node (lf 12953575607) (lf 8855220874082240544808) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130512370469748792) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ea619993a78a9e1db29d2c86d111e4c5a9d1c42d0caa154422a53a1882206629cfd27511114e469c8883aa73b22d441c539b8c221be29ccc5690b854e5e97388caa72b0a6c0f95393885618b4220539190da223c229538f8e4a190430e538d867e4dda9c5c6550aae1152403c8b5100d4e26033809086c719a4035846086c30d841dc8362a70f00ec0899344a70b18d43475377836a4dda9c1c14f001a4e06076808ca6ff06d414c81f326fb036c41a937b91f2205a9bcc56d08c14dde327805f03e94dd6125849f01250cc60e9813b065b0cc41d9832ca4e701dc939527d881e49f29b9c48f0c6e1a229b8c1bb008a077236ac11d02791b4636a86010da14dbe3c885cd01521694358936d84fa4dae489884191e22102422c879108923be39a88ef0f494da612d82a6a6cf19140f2536586b20d4c12753638bba062a9b0c52f0b854d7e04c80cca6bb1c943a2535b8e4a4d663208744a6af0ec40cd535581e600929a9c40706b54d462ff934f8c021be29a6c40303354876153879324394d2e0cf81ad171202a45e548d190da23423fbc7f71195072e0d9803104f2072a9a4c5dd031d4d1e3929332a68b026406853438f321e5c3f6476f8132066a3b5c76b0c161dba91dd23b0b854d06098932c841b06f4335820ca5031004940533f823a066299ec3df2677100c2125339876a0eec212486b875e21e44355337868a4cd648f885f9202217a999c6630f921da2998c5dd0a820632997c403083d4cb62ee818ca6570a241488261019d49fe206927ea6531da43b383590af54c9e1a9857aa59306b496453258132033a991c1bf04c2009297dc05725f54c86906813ca63f0cdc0fa531d8802107a98dc057005a4bea443c8030fef1fdc4438452a633005c30e53178cb2114e2168452a62b042c04053138336065c204814ea623012c2a3530f885a018c22a48f780aa018c78a48e591ca23da986c2f507894c2e0de86670c394c2690f8802a60f1e642e14829810220a4982c9091009214647c8850a60719f40f99301a43e232a97fc90710994bf629385c2a5f710b422992f98102221c48388029db3087411a8ed8a5ef1dcc6fc52f584be0ac26cfce09060e367a90ac79124294bce30e879b0e52170a978c65b0d154bbe1bc8387198d4bb61fa841891ff24443c587fb8ff623fa975c3cf0f4910fe215843e889f10b422752e9904e4b9e4838886a5cb0cdc60452e38366072a3d2c7910f494b869138b38a5bf019c04652dd82ca05640b88feaa5b714a42e147a38f221e8a96cc79107aa1e9296bcb4b0cf62ba296ac7410f6d035e20887d081a7034c00580d6a5a71e643b287cea5a31cf439d861c8f731e4c3a787be8b4b0f6435887a8897b1e6420287df0f9e198c1f185d50f721a6421444b7896e169425e52cf8b9a1aac90a52cd8f321f7c965c4050fa14b260cf81ab176d4b1e2ef87b888531e5c3db87b90e4a18ec30e4427837600fc321831f048a078a04ac4290762109a049c0950012024a260c09b09820342962d211116d206e480881aa587103c3e952c18c7208f434652bf837a0d3c120820aa57b189c0e55295886a4a5295dc40b0f994ae628e857ca56f15ac23052b58a5a14f42e152b386b24a5a958c725255f0d4c3b645318a62170a956c2fd0789439e86f877921cd4aae3c2877b22054aa61f583c4a54f04740a747d38f321f4a952c51d0b854a8e2ec85c2a543097c14348df920e237a94fc4d90ae6170a94ecd810b854a6e322804d0891220e45a8882a533242441452978e4a1db294ac56d09021182417c11f07891fe63fc882ea527138426f82b6a5231e6410686670cd61f4a947c66b04154a360de820ca517175c412528981f60ada943c13702620092942c6110e894a0e07d928184be0ada93fc0fb033549f63cc86f70fa149ee0de866d0419203e47c880ea4f30f8c21252778f2e1ee293ac90910f949ce336820a91b7236c47c887e9147246c451483f921e20fa455c8c1115549c63fd88a6a4df22ac4608862a4db1784935c3e1031d49a644188b51059499e2ef84d68197178406552618bc649823e6c7990f99499643e89091199498e3c783370f0d49861f7818ea4bf1cd41ea87a6a4bb1a64366491992321c1a92dc8591202244292cc25f0565495e32e86888d2717fc3b446918d2217fc34952558ffe2452929c6630ed1494638489199232246c47448ef92261c1c3fec7fd11dd48ce1eb9232a49f4844485524d87be107a921c3d32485492e063818ea49306fc0e083c4a45b097c1464c5fa45a2d2c16a8c5ea48f1e5c1f686c90f75491633c8708a4471e4491152438f22174439a87a6a44b0fcc9124821921e2082920d229083148fe0e783e5050d48f607b819aa47704940cc4857921e215a91cc4370872170a91bd2130e1548d6356827ca467174435687a8a4630bd4917c25f07ca0f12916c2d705c22bda915c79106fa1cd420c87a5245324344385227834206ac564522585e20d12911c5d10f4d4886413921f920e20c243bc92508322006400887691871fdc46185fca43b1f14490884b91e2212a90dc2a711d2211e48d8846a433047401252178a3a151a90ac7070f52484e475890d921e2432908c91b1231483e20f83b306b948361c8920b87ba107a904c3e50511481e48c891b10dd032e065882587d6063a3ffc7ff1049) (ReplayFast.packedGroup 6 0x51a63bf90928e1b196c319870d0d15519e20583c48f6717543d9434b8696053a9e5c05f279551962e98544a8c74b9c98b54618e521db2093c133024d517e0fa939d08a9517614c81f2a8b70104a2cc6370891515e32e868ea8ab0654204840d0409514e1f0818ca8a300dc9c9544f88120652a26c2f7024d512e3898688a89319749ee538ba716426c83b821d21094e169c2854aa88f202c40980dca88b4e7c22a5443889219042a3544180d64c0aa1fcdbf0b8550f603393d2a87750cc312803728732334a1bd275088150d602d82990c9e07caa19c6250cf950c63328460902f016c14c881703e550b69ce93aca85701749fa53aba7564c5aa14c63d0891504e0588024a7eb4c5c32c829927554fbe3f38094a7b304749e953c38bae062a9d5c88f283e07ca9c7c7130d214e2e9c5908d043241f29c5c221046641d29c1c66704114dbe208819aa65319b423053038cbe118296ac66b26514b3e23f942aa57b016c9bf52ab80da4e0a948c791259d20ee031883aa4bf193c981524b8c424fd291ec663282548d61ec936ea1cf4aac8735233837a4a42912c3d92469246e219942c921f1bfc9f7490980aa4eaa483c433271d240603193c291e310b49c548d780c64f6246ac1b3257916963c885a491a71e5c96a44bd897a4b323dcc5e90f7123262f0924a8f571e443d541c9836607220e3c1b3038d07360d981cc830b05ec0c244438856110a463c369244907de0da81f683df06d40f74455885a11520f9c1b503e507c60da81f09183103491e47c18f261f023e3c7930f8d1f0e3c987c28f7f1e4c3df48bf8f2248ca45ac79124bd1e9e3c887a688af10b422b47a98f221ea23e2c7930f8921e6238942890cb21e4432489f918222fa44ac8c1113d21b64608894903b230440e480990da2022446c8b51119206645a8818902322d440848b191e222c244ec8f11139224e478889291232404448485992022162457c90f115d1fd648787f4875f243c1d74899921e226234bc91b0d2d16d648d85b490b7246c42d480d92122032003c907000d1a5e46986969163235c34b48af91aa1a5a2fec8c90bf921a646385fc8b6b22bc2da47f5916216d21d7c869075d001e3fa8006a78301749e053ad80c64eb21b1c43506c51b7e23686dea6cf06ec9b341cb8c56072a98bc063262d4b1e3cb92c6a85f100492652cb8f324b2a94ac07525294b0633092c08e5b1e6c3964267837e099a3e5c7990f951f3e3cc87ce8fa31e643e84209837a0822103c1bd040d07960dd81e483c706ec0f141df8376077a0f0c1bb03c108160de82048d431e7435047b78f2e1eda3dac7970f691ece3cb87b288c310d423042ff83820bfa0eec1bb03b91eee3cb87baa4470f6c911444988661122947c073251d23e633488f8a57f01cc95f52d388164b4a06bc79901ad49ee03b927aa53710cc94d52478bbe491a41dc42d0cb24eb441d886d111e4c5c2c48456a85b132422454058a3a15e2148c23f28090a2e14583b5052150ae02084350c82112429e852d27e150a601b9406a60708749815427891201ac21a866508c2159427294258a66170aa11c489086a15ac1b154218d321b2a9dac63d276948c62039230a76f01a411f93b6a83f21b441d53f584664fd29e5c22127955076199854f029d503e331940ea60706d414d870126054c06980867ca837010424a9388a72319349c854198c9a1fdaa0bc6630d321872947c1bd06b24a3a9cbd3970cf950562de8580a76f06f49db5409885a5022a09d39b0ecd50460da82a103e51106215844083eb06d40fa53cb836a193c9e5540f8f921d9aa06c64d08a5000e0018080a80b06f4a0240f581ea0092a05c073069e4a9aa04c55308a94e560da9394a4e706f41a89272a80f10ac312844091671564453c5b5114e24044595405869e49caa01c09b0b85500631286490e0219f29ffc10d01014ff6036819aa76f19ac9db53fb8d36170a9fcc63b0d321eb436548d19012234433e53f78dee4b0a9fac7030cf94fce41d85fd10da23229bcc07526f14d8629585c28a7f14fc9b048f9886a01d42bb8460902f20d447c881701c5236648488d8a7e3129c2e14813920e204a471c8f911c54fbe13b862909624f129f6c83105cd0bae0da82eaa7d700f404853e98dba239e41d886d11cd4f9e13282b0a7cb039401248679236219c1d753e388c602429f0c521024d4f7e20287dd08494eae0da821b27554f76392876688a310b422853db880606529ecc33527594f5e01e808ca74b018c9d293ac8a9b06f493945498a9216dc2a653a5a74a20ea9eac3df050d4f4e0a793bb8812066a97fc09726fd21f643e890900c64eea175c1f305d620c697f8830a7a30ed415853cf8cc2090c9dec4972779139e27385c2a79b0d4c0a753cb866a07d29e4c5bd0af14ed6219804727694f1e14986dca63f06d498f53c58d2a1aca9bcc65f086a121c9bc53c3885a0cfc9c593ad273b4e7444653b589a61122268c4d1276915c62b885c2a56f10d432e8487256d4f063288452a77f015c22946df80ae4e8a2fdc5fb0dbd231648488c50bf9082e0de820aa77b18dc34753bb91124c5a98fc657263d4ee634c86cea76f0d4410553b188564ec29dac4c30b854c16982887ca76700bc9c953b1805e11029d7c1b50cae0cfc0fa53ad836a19640fa52bf8cc24afa9d5c29903e5)) (q (ReplayFast.packedGroup 6 0x20e444684570a9e167a445c81101ba127ca6740dd902239348f9878123fa480429b91a9093617cc44591c908ce037402e8fe30b3e14cc26e92a491174bfc886806923e6204424d878123fa3934994856509b2509206ed2ff221a01a48f99201102217cc24d878123fa14dc8d494bd22a208cca1380dd022e4f5c81984e1006e47249cf939708a5037697f910d00d247cc90088110be6126c3c091fd0a6e46a4a5e91510466509c7f1888b01ba4f5c819803728764e7e37d94930a2e47242578453273e10fa445c81926f6233c445943308a6524c8e440dd82323e1404b80fd01b94fd621f92650cf94bfe8f988110f0247f429b91a922a208cc97f94d3009e01ac03291c91fc6119c9fa52ffa2a208cca1380fd0232045c7c28fe300b64bfaa69d1f310221e048fe8537235252f48a8823329a63e14a6a91c908ce018c92f91f909c64fd47f154d5a2a208cca1384e11fc6521e02d9486a9a7204424d94b2a9a30194a4cc1130119509e4088e4d293247cc3c086490c9a47f48fc942723915266408849f29324434a67c2430d221c7c90054998cb2194ca4c91c8a99700c413992e2a98f018c0339151011a009c01f803b218e3e1413992e3104e487c97393ad06664aaca62c54f08ad530e02f833503e952f640886250c4646a429b91fca90f025c081937ea83b190c0f14811a83a1214a0e806b290e204486394a9807e0242a43c811218e09248f991e1048a521aa0ed4a91022431c124803f283a47840ae938920d952ae200920ca90352048f0541da3922044863803f283a478423180892956045c08c849d1fc63e148f98097297a07843219480a97b19348d48f8500662044863803f283a03f48f08269297a078c32191fd272621ec43f92e7101e5024056906d0302060c36a9032a97b204486391e1297a109c18e8548a97b05d48be487d8c5a00dc43e54ab892e52a68f98811218e47843bf91fd0f0a109c8be4811a83a045c4085483a532233433e4811a906507407e91511fc6524483694c102323e14018827310224724a5491f329262354413882b243e2144a1a82ed221a105ca5554a9892213d4a2d48119fc6507408c8f85012e4544139803129061244a48906d2982019c02080fd23c20174a5e91f328b612bc057880b1022487c41692e30bee5174a548090a97b2354326846b104e4b9c2c68454a9570a448be5483a90641b40ae91e0a90746a4a0e948302323e12a47c24b0121520e8a894c1007218c413992e3104e20b440988830882507407e91e122a21194a4791c91fc6137c8fc829d000950768f09151290652f48e494c5298e431ca0e8027008200ec8d48f8508ca09cca5b541da906019ca0e8463011950768f09483297a4724a6394c323e6431ca0e8631299646a2a0ed4c323e6431ca628067299650748d4811d007240cc22088850ff2073418394ab01155336031865927295326a318826a83b531403394c9106622240458243221a018c32c93ad283a1152a64c06724ea5214a6491a8a997019ca64c4970119530e86394c32992521aa61d151004e010401d91a91f0a09cca6154c988d61934a62806722a25274046823f221a018ca6484912351532601c86272986110443d9275243e23340f982c10cf9531ea4191e1007e531c8f9878522fa0914a4e54c7807e520c124949ca98b454410794c1218e00fca4e54c18452084411291f3221a4afc8be54bda906019c8f09151297a009c020803f007646a48638f8504e65304a6191f3260615cca62820f0125531613986311c9a52dc971948f105620b47f188511106136426f81030886170c8fc84af053a174c17386fb0a2d530e1148471296d53068a88463091652dc11491f2a97b520c24292dea977016c14c864f05d5524e3809498a907520ca495495a35218dc48d5493a92241b2a41d4831f0a00ec032808b20da4784a5d9495221a08fc1219492a92b118c02f94bd218e4544a4a824b23e6189c92f94bf89c647e2a5dd4831f0a0194a59c03b0119512e32d944aa953090c8865483a3c252a47f19483296652eca5ec2450492524aa5dd4b500ca028c8a890c7051609cc57b948f235252e6020808ca96f18c49719269088152ce03280a322a2023c020803f2352431c1458273291e52c60878af6a90752cc8f0906d296252d422585530afe2b9424e91f322a208cc1149482a96b043c8a854b1a3c2083c231906d22a252c4886816322fa091412590c723e600c413988d5104e518ca59c485239152c611f9494a95f198431c820b0412078c91881e0a95b19140f154ab849645f2a54c0d9032d529e1ef841f294b0eec14654a3a8de41b2a50c0410922023aa4fc64503c15276033808aa93700fc0ee549989be47e2a4bd299039952560b1917ca927521c8f95491827e065a43ec87d0881523e2329488a91b0d9c1b083351815522e2f99200a91313848e453878072189c33e88cd24ea4a6421f92e3095e09a49c354878f0a45f2a42c0390881520e863917d084e52063bf91fca8ff193c11181f2a8fb21741a2547b8cb2018c14d93aa855f0abc333928ca7cb04749f25383855e4e0aa3cc409033151de0a18024a6c314d49b0540980c25022959c66b256551d61ff842081c719ac10440e18a820ca2002c0e3000a0382a39c29d0db951c630486caa8df0164071546d8f0a4212a35c21911ad) (q (ReplayFast.packedGroup 6 0xc479980050cce0aa48198323055a0d560b5917c864700c479982a926350ab6039834f04150aa6443881700623ccc8a882351fc6041c002866700a23934a4a80730412082c15682a9069e0d541e2917d0646431c01686270102201493a9299290a524ca4491a88647012419181dd07d61b52443c0311e6611bc44353998092190c19281e2902f205c443d37f2391205e0188f3322a208d47f1810708de193444391e1102e501c8d448178c9a00c4799846f22a208d47f18107102d221e0188f3308de19347f1805122a2041c4439398a80f00c47998539206600ac97d5399841e00c47998081005a05dca5190c6a6ff137c002537d8c4e532a900c85105cd47e6326846f005a189c46845f984ce0f1202cc4df239100168fc8059000a47cc2fc8f8526fa48048639151262b189c32487012906532a900d37d00623ccc2fc8f85005200148f99315100a49d49009407235148069bf91e1240217cca57906d1c9a123494d84c5097e4e642cf537fa62a200c90f91f900b200c4799937f221a01541749150a6ff4dfc98a8807119e4df48fc800523e6192402c94330cfa46a430f86230f0a01348fe917d063e08e40f15315a95e41b40188f33262a015402b910d239219b40188f33252a509a98ad37d00623ccc2fc8f850052016498a48d191a202029bed37d292b52bc836537d8bf23e1400291f300623ccc23791c908ee4784a5a91f9252a19b4270910d1fc60154150809726fa5252a57c03102b23ccaa40c4d90acb15942e145f9800a47cc0188f330bf211bc23b8475239247848d493950bfe14e494a931ba066054c83645f9a90201640188f3326363f8c02885f90102041c8a845f9a6363f8c8fc800523e6192402c8803100e237c46791510e0219f42fc9472a94708e48be54898a8247f298dd31b29115256150947ea9034c6c8e480311e6600b401790c7235219149cac47d12354dfe00291f323f21c048a8531ba3f200c47998057000a47cc324845300623ccc02b8059111e202498d80810222454298dc00523e600c4799802d005e00ac86391a92066191448d848d0a825202409c4dd0b8500160188f3322a20444002480b8c6e123c48d400580623ccc40991c9000a11b423491e1235214e4819803102ca3cca002d1f9102647248a88059000a51ec8864005a6fe46a48fc8813239219440188f33000a0164726806f10164c6c863480b809a202a48dc04712354dfe8fc8813239219440188f3300b2205e01792fa90271384002480b847a52ba174c653272900168a891f900623ccc7f1829d020e00148be82e9243e204ca5f910d257e528a174c00522fa533c0188f3322a2041c028805923f2200c405808105d23e1404b8817206620640a991c920da194495f937f2219205e1748f8508c600c47999495235211a4239881723915256a6786370096531c22490c7095e09cc05742e988c60ba48e488192066010ca4a82e9239200c47998473102f47849bc8816a99f00c47998027005a00ac8639033298f091c31c94c1863a078a002c0311e660014017802b235240cc29c817723c152fe3298908a9270c24a4954bd8c6a1a22002d15123f2016414e80311e66041c02894bd1006204c00254bd80623ccc040817702be05ac8f0906d20664de429c91c908d246a2a4cc631087d524e31781cca917118ca5b542782e64782174c0311e660ba423480472351124e31b84930d1d509619a8c08a73f4c240f953978c721a3a429c4990d2120660188f3302a605b4836937923c1205e0ac906c81bb083c0188f331c9a18e40f1881720da037403994ae902f00c4799815f02a645f418e9032902319b410442e980623ccc2318469292901660188f3300b2431c113915080b300c4799805901bb443410d915080b3083c0188f3322a208d48f986390cc21a2c27c868e8063204424d8059041e00c408c809280b320440188059239201ac01d848901590166018803b102203748be80590c9a19648f9910d093e092c06dc06901210166018803b102203748be915100b247cc24f9375049603f408980911fc601a440b910c80b300c401d881101ba45f48a88059002601a4032910d1fc650d44199299093604640498245218e036c23391a90992034429c8269206600d446a40db9022454402c8069221a01947f19435093620e4446804f08aa153ca45859e80b300c401d8059015b0464046405989362042018c059041e03748be823f221a4544056906d00be092c8f9864f048a431c7c2803104e62354413921f28ba3f8c0f9829b297d0166056906d1f0a204406e917d22a2126c04980fd022e3f8c04b8059272e002403580692392443414c865901b64af440c8211043a20e442990c723e607dc31c86910666078437d839904d2104c17453979022126c056906d27d6054481940ad9022126c7c28811272e506c8d4803300ce45449f58093271240cc07e803f218e53041398631299620ac40781171fc6025c0c180aca72f03748be9151041e0914125823f218e47cc88686270c9e532c413921f286a3f8c408849b022e531ca4452ff80ca065a445c03b29310376408948b22a2222c88682191022037424f94271c9a4bfc7f1805b28ba20e4446859f0a9e115c8e4937909b241b49b0815520654bfe8a8888b221a086440880dd093e509c27084e3239247e4031829b03e6) (ReplayFast.packedGroup 6 0x573e2348452ab9b046401d808eab9701cc1a78204ab931884111867cab8f17441ed87a8902301dc40855c5908221d2173c84f05cd30ce2588c32a7db0a6c9f682e8ab5b18f402084912b59570e38c868aab8313ac15955bdab7a56fc57a82c1168156fe15e82cb15fd56f657795bd16254a1694286ccab7b0b5c58455bb8c661b3c3048688a5f3015c97c86deab73214417155b781562bba8fcc05723f156d6031925ea6fb08a49be55b380ae1152985c699261556c631e95acab5f18f424695ad898e1122ad5c7ad0a8556a638d8852ab4f182436955a58c661c6c24c8688ab474eb4ad0c839111a115aacfc33718015676020803d0a8902be04b8103015d566e91081ca91a3015c3818621046a11bc32688d091bb2374441843e909f4a6442755998962110aacbc56b06bd565621a84eca53b0a6c94e559381120942a41c22929062352ac8c06308ce497a469c5db07d2234aac7c63d0c76150aac6c85f10e5562e0df81bd056156262ee809f0132170c1db818eab0f49840219562ab0b05140a48024ab0714742cc8544ab03099415b557f8812052c0cc557d8bca179c685557b8812051c0ca5415a82a13b2abcc40308221fc29dcc711277155de1f787b6aaeb159c2e155278bc6549aab9c8710831558e2f19562aadf0f2c15e956eaae33afc85f822320fd0ae637b82b585720eec15a45a58b8e537c2d2556f84b609f2ab6c4fd0fd555ae0fc8360aad31f6c375c6eb081e1f42ab3c5150fd5345e62d8d1d0d5e345aab2c0c124c1558e1f7818caa671cd41ec86ad0f4a24444898859108254ca903c419240e1f0aab0c0a302524f0aaafc0c10315552e2ea954aaabb19ac103523584b60afc91a555b87c649daaacc06f0409555e160825b0d5e02ac13e555591f24ca41ae5553880a1f64211555187a207141c08314aa9f12ac050554d8c7e0782aa5c7e524ed4e6e305939aaa9317343d455478582538aaa2c53b0be9550e1ee8422aa831d3ca9fc8ff244554f63c594af0f8554ee84b91532a7318fc0ef552983d20a8a92ad52924aa06129bfc5d326fd54de48f8911284e16843d4553587c24cb2a99c2d3038a09ec1d58310898313049b055318db61f02a97c3e1084554b63f18094a4db0304936552b84b60b0413e55298d6217343d5552787de49daa92c5cd0b49548e20c9521874a0c4a073c4ab01cd1ade35e86b70c39547e1fb94f58bd253d2a8ec3f70f8503be07782b0aa371cd4a7f5519a4321572a6dd4dd0e0e16aca6d88eaaa2f0e3c20f55158cf21c2aa89c2f106de53baa88c1cf05ee0c9aa87c5e7284d53861f694e0aa1702f4a85550d8db61f12a85c0b30049039e07380a0aa1349043d355078d56541620c92290f5149be9378344a3fb47f425955038cf21e32a80c7d70be953fe17894ef87aa53baa70c5d529c153f63338206a9e70faca7954fb8dda0acaa7cc2fb27c153de10a90d4a9c31f84a7054f58e9e1f0aa79c5d7239153c648588b4a9df0c4c42c89110f4d53b60e78328a9d714742bd54e9817e4982a73c1e9068553960378024a9c71b6ca6e46118c061842a70c6c124ed537e48a889f0bd9537648c87c4a9b7226425c5407881a501a92dd25b0625536648e94d7921a22d2a6ac32f29a70efc14454cf883e0eec14454c7880a1f7c21254bf827206325f0c6b117c152d63c594af8ff6247aa51c4010849525609494898bae514aa2fc75b0f8551060a08344a84f0fec3a887c2a80f03ac0cd53838ba617d29bfc5970be94bee3fd8910a43322ac49151fd912a24528f9c64303bd478648887fb0f1d472605f818ea3530a1c13186caa2fb151c2a19151809650a2886c63b0e8a184630886caa18f0ffc1c5920aa0db01240ee504180fe3c6a7f1c1f905613e161c786909d47175c9354e9d8bae063a029c0531d46018c0308e9c9d47014c766805f1d45014e029805500ae4102799c6312995393631c8829807e078240cc48b288100c60369218800b001427180308d1b19640f942af80de0aba2fbc02d021a20a49be43558e2a1a32154c54f0666517a06ec645091a246a02cc06f270500c60188f33055244341aa8059042a3e1402490c680b339340188f3300b23f8c02880dd235200bc040880524ea110402c80311e663f8c02880dd235200bc72680811006487c154910d0bee206202cc00500623ccc06e91a908d2016206ec35501ba14e48f0503390ce20f413e4f8586aa0aa488680311e66085410f8223218e45f4a6391f281bb037481991f281bb03744058f84a0670d543bf948881bb0d5406e91f30a8247f4819877f23c140ce29c835481bb3f8c0188f3301fe00a41aa804b0552443429c91e126fe472432c846d25f6085406e90c6910f01140f04819a8ba45421aad03300623ccc1aa9033103247cc44391509c9b39347f14887855244340188f33044600ac7f18051000a041ca1a8839100e02040a9816d08de41b48f091c90cca4a5240cc0311e6600ac154910d1fc60144002865b110e431c10a8819239219648a8810728ba20e4403808108d246a498dc71526e5221e44391509c9b00c40828f32910f091c31c80050cb600c4799802b055244347f180510436041c40c91c90cb22424347883908c6201c04048178092531a154c2a923e6205c8be92bf2929205e01881711e651c9e318948486471c9c17f42a9902e)))) (q (q (ReplayFast.packedGroup 6 0x216c1a18866add71014b75569985ea5a62153c3fd0db60a9ab81c6770e155c060a5819ca417100c90556ff8cd21da2b7ec3f907fa33b2b7dc66b0ed15be620287dd08415bde11690d4adeb31b40528bdcade73b24758822d1da15bc62df85bb0a895bae3ee967aad7b196cb5e54db859a0ff436d94daac6358c460982df1a195b962f1956306421eeaa7bd6e5211a53dc77256e5adca088c1179074ad235a44b7556ef8dea082c158567f8f2e585406b86632cfd5bb61c396eb8712304ab74c7510f15591eb238c13058a3222a98c3f92a615b9e77690dd042a425ab72ceb3042e3b1ab55c3e503ae5aaa333c6670df15b8e05a80a0adc308c411a821b21c15b7e9aa8196adbb093c38c8094adb71d6c0a08eacadb31d3c67156d79db63bb410e8f2cadab0bd41ad564580ce5912b69c2c503d23b1ab68c1571d3557aeaf58286a7fb4ff40cc56cf87ca04d40628188ad9b022cb64803d03115b2e485921128bd5b2601d808aad8f4d540ca56c5ad8235341198d54ad8716e4276420987ca0822b60cd4b1bd208dc6f856bfa5e21a2cb5ec65d0fa508260ec8635065101be335806f041103fe07f8f6c8f9b1a2c978865d0f995aee32e8768ad73127434856818dae5a02b5bc6770e115ad61fe94f4ad1f1b6c35592910e0e0e84474819b108e5a3ab59c1e906ea3b22b58c067029d5abe331939b0ed15ab642f8346ad5700ec14356a983b21a2aa69c1d929a55a9e006814ead4b080c15956a38cb61be2b50c40324195a7e8a0913d0dfa44fa106c257049e01a4106569d8bd25432944c25f25115a6e206922ea5131034944569982960d7ab4bc13f033158d62ee9634a82b01cca0a569582821d6c1a356938292065ab48c38506e23032919c41124655a3e06c82a6ad1b0f3c3d3568b8eca1f4ab44c5ad0f854a263769288ad0f4d540cd56858bb61eeaa98c7512a610d0e1a187c0ad07198c3b840ff81fe3beab40c7470fa51a7e34f809cacff48e4214567d83a60c9ab3ac5db07d259d2133c74704cd59ee37487d0acf31f5493e56778d7e4b1ab3ac7410f7559ce0238544881f1bdc20742638f3a098c1e24895912a12da19dc33b054959c6032808eacdf1ab412d827aa6ab03e49aa434387560a7c1a1566d85ee48ba07ac0f701e959ae0eb932491b7177491c46b391b61acab34c12f026a0092919d2332ccf01bc0cd566585920b8464d5663877e0ed41945595886e5652b30c1992476053ab2fcaa5154e1872b2ec6ad18c94a0e2e685d11795103e2079282acb70bdc01247638e5e0cba3afc7630ebd596616d82d517dd59561599655056d594e0c69653031d595e16482d5186959361fa964cacab01bc105565380860342b28c18f031a010c9a2564f839e0942b26c3f318f90be617c83c4ac97180c2ff876cac770f94b1d56498036053ab23c2db05922ff2b22c0652c11590e0348204ac830eac1524267827e0d1204ec09d04cd58fe17082d518d558f60eb828aac770a24b1cc317078958de20887d2ac6b04e40c85633863a0a2ab18c2db05c230aa3afc75f0c3958a62ee9628ac5f0d4c0cc55f781b2066aae7c409078952fe1f394bea46f1aac91b95498d565522373c3e703191b8e37186e70c39551e1fe95468693119c1a4539d8cb24e72ae4c64f2b914be623692f88bef08a42fb54bb843a52eaa86c3fd2a1918be31795f6ab7f0b24adf553380ae573aa76c3812a6552de1f294eca62b08a498a51f9845e47e2a2ec039296d0d2e091834a8f2b016ca2e46978f2a1a5a458c795116122be3ca88aea8bf0feca2f560380d6580aa4cc0392931578633195e08d1b018c346555387c6554a9d9c473276547261f591c8a97f1774a5f55018baa5402959c56f256550d610e943491e30184478522b879e48aa920d24125b1581e37f8651053a55de34a86dc864718fcb03431986320c8aa4fc04d293d552e1f1954aa8b7178cabb4e4d8492393224bc49728b54ca603b9328a6cf01349b35417880a4b2ca0b87ceac5b4a6c9da8286ac57063cac380d0ac5306340c78099250d589e09b8190a6a707e49a9545f8bd2517ab12c40d01f606720fdc1fb0dce4962b11c7dd259558863f9927cac3f35ac2e1544f8296513a19dd2110f8a1f042d6833b10cd58761dd83b10511586e16592ecac331f8c93c561781da066a7f1c4071fc553761fb86db05965372b0ac4110f9d584e37480d6ac230efc1d981cf0511539615982b701325392a69c3e529a60ca2b07c6c3051958362f0818eac171b24963560988220672b03c045050a0792b02c63b26150d26326802f0c4a1634a228440868f0d241d283468647047c191547f80aa51fab01c4852b9958062ec84a7254957fe03392a6a73b50249ce94c29a3716542c9858d1a3557f62b5876aabf71eb4afcc5f30fd157de18681cca86f00e4a1b5301a60207caafac4c70d9557ce238943aabe31894238925ea4d318c493455ef81861b2a900c10924014eae03193aaa4d300e493455ed807218c497155eb8d86033a98cc019263149a621f926925c556c624795b0abd313ac15853ab8cb24eaaaf3c4af2bcb189421f55e38cb22422af0c6990f921c3c37c55df88fa56c2aeec47d2bb7131c94d55d7808a575aae1c6332b8557660248548abaf18fc14281e0abab19749de55d38e820cba984d30903dd574657880ab1639) (q (ReplayFast.packedGroup 6 0x5994b1f86f105560fac0659249078a1cac09196cf2c224d5430286ca86af0d5c93cc2812f3a5cd48928aa7a97e0e521abc0c908220664140979d2c2a1e641ab8aa72cca58fc12f92a8954f0a04bce80c92c165854208819906ae050c1a9936f01ae1b5c3cc8aa7224a49e41f3967d24924d52b05c4110f320fbc924967e954f5c3c5568aa72d122962963c35307291cae1ab872aa4f30e0cbb540ff81fe3f02140d2c901920a04202977692335d3cb5848ef8e6a54fa140c28125911f36184830720111ed620283e30f9a18d431987b485030324202927905011cae091872b05fd0a0696497b505025edc06484052e32035c36b86ad05b20f644774281833e2f6a064c0c9050206ac6884281af3a03240cf8bde819306ac48c80c9258e549c9308281016a1a8cab1945b2dfa0fb452a8a590f2e582c6668319078a1034b2e560bab0e1024a3b8198a58f49fcb7e80c91a1a24641f6960b19fa2edc64497070d465e0248cd6fd1a1a032462a976907de4b1cb8a8ccd123249fc644571581925da4ab1945b2dfa58fcabf97150a76451abbac1c518255da6b7e92c8a58f1a8c35792c719f959060f483772c82539a48cc2cd12315bf6a9d80c8ad1f176c2a1553b87c64ceaa78d77529e14d4643b945e819354ec06481ab1a1d0326a9d97b301924d44166927f2ed14d46a9d92c926a2032cbdd927f0d561734bb496fd0db65ec2064d7b32a764b249a880cb2f76102493f976901925a3abb4c1ab19115a3ebb4968eaf7706ac67e5351a4fe54ecb1f81ab26a15ecea9d81ab1a1948a691492ecaf63536c948870702020e8490d553ba67a54eabb2d4af0f195d7eb4b9764aa775ec4baf979d080654ecb8cd7b307ba1092a9dd7bb2f6e5c64180953aaf77067c5ba575f88065d7caa1979d2f65550e1c89542af67067c5cf575faf3a5ec4bda97b9012a0d9cbaf927f2f655ee61c78094af6f067c5c457b5833e2f72bd9c19f17295d7e1ea97b3033e2e24baf979aaf67067c5d557b1833e5e745ed57af84464372b13c5dd07d60314b13575faeea242ab7ac40303311f1e1fd87c6aa770714a9d975f0d5a5bd2a9cd1f32a721ed2bcdc6ad2f355eb615090dcaf570f2418957a98d5a48aa9f9c1b527e607c2b44c3cf25210d0e90887932d120d0abd3c3cf0f5156061f785e3081a4984ac3962b268a5602bd2c04726895dd61ea85ada4225dd42d69426af47461c8c297710e4a5d52bcbd25b2f2d5e862ee92a4a5e719a4979579f84b60f441d7579d87c24ceabcdc7350f495e6624d93d6af2f0f543d5572f86da0c4ab2ecd0d1912032448cc6db123254c213dc83f075e0c1413d535198aa343c6868d1126a23222696d65d1a5a31b43578d38acbb5cbc355965cae5f5cbc6355795a492178446484a724765a1ab05c3ed2c155e4e1f683c4af23138c3e85665acca0324644578f89c64dbabc6c63f0d95535e2d094d6af170fe4644578986da0d12261c5d90b86130c2a557878c3a1d7c37987d28d930fb4364974b248d5e160fc840724b11cb6242808c8a4b1494396578387f61f1c3ad8141266d562e20680fb2b1513362669238a50303ec94057818bb649dabbfc6d70f7d5df61b6830eaecf1b043f19766aef70ffca8b47c78bd21f1abbac2f12ee95b1e1ea9548a4cf06ec0de824e819359941668d0c81731e5c2ef84a70b8648e492386c90a4214b493380c9017251dcb63577982825d92bbbc3df08495dd63c9875106855dce351870699db0fcc1fb8cecae0301140664729871e129c2e180fb080207e49079701056a1ca437a8766aee31c943b4568b88165a2a39bc3ff071e1082399c7330e6e17f2bb7c65f0c395db62ed8428aed70e1c656576987ea0ff468857678bb6556ab7ed6fd18fa0fec64f469f85561a7a907c1f90806483abb2c3fb0eb64cdca2f46eb8fba1baa942c63b25095d7631f975caec70a2402297618c72078abafcf6326e2425abaec03f03c55d6e31c828aaeb30bc448e891f10ae217c3fd8313068a055c3c55757807a04f2baac5ff0e895d4e09182fea95b0134a5657518c6a1d12ba7c00d002a022aba6c5d129dd5d2e1468289283b0114a0e5749803a003c0675747887210cc2a156d9ae8a5b6467657458ea21d5c69b57438e8e0d12ba0c7f111a55a9eb9d96a701a15cfe3a894b4ae7b189c0e6427d879609f2b9dc01300120342b9cc76b230d5cde2ec84d70b7a152ab9ac379070e3332b99c8df0db95cc63a78f3cae5f1ac4695572d8b46157240ad29910295cae26786d0ac7f58fc62a82d91a195ca6b5d94f6ae4f18ec366572590ca2412b91c2d118255c860ed832ca6d706fc0de82b2895312a4952522587b20b64356922526d61e92b8fd11d210a09e47ac571d8c7e1b323e3c75b0f8d51de0a39476ae375894b77807305610be63cd82f8ae335c645f782d918555c6616882df18d55bbeb7782b6acff178ca93967f0d32035ab8bd64501195c562c68d04a8831d5ca2057138a3a152c2a3859927695c4690c8558acfb0f9c09a967cad0f48e4b43570fa47217845454887ae12221c1935709864e190c19553518db65c249a89156ae1b12ac06857098d5a1b6c8a9925d22ad573e17a95ceacaf595cb848c88ae1704a4ab1570985920afc62a46bf8bb61afc3dd57078b9e029ca6d57058f2e580219dc3fd108e0cea1a1c3f92422) (ReplayFast.packedGroup 6 0x98cbec8abf0a4a13cc56884ef159219dc3a7858507c616842e2891f0ff61e1c3c6872f06ce1eec3519547263a2b022d1c5cb04c614942798ad109de2b2433b874f0b0a17141f186c50b46168434886890cba5f6c48f92710ff615740ad878cafb7172c2d0950d2a1e2b049078ac4afb3172c29284f315a213bc56486770e9e16144948263248e1cbc3c388fb242253d4a8783f101722b12bdac36908311b16362873d0f755dae3a78560abf75dac23a846f224d483e1c7920ea9cb1c74afd434980ae0d22941c5c9250518be01a862ea6d74daca72548d827e52329f2c06d27c9555603a9554adc35ed4b7054d38c6a534abebc56d2f9959269a78fa91fb20a6c7d8534fa69e592486957d183d2436a093c501024d03860708326af9b01d423057cb8026002406657c78cda1872be0c38715bd5dae8958469226d5da6be996c59dfe5f3478d4edf9dca3b7c2338ee0865b0cb42a54127824e5b1417b85eb269a1fb2b62c71d2ce95b061f487baacd70ee41d88328ac6b006c00680d0ac6306ecbe85591835a06bc4a254ed87ca0a24b35828ca95f178c3dd41278e2e049a96dd6c52d810cc61ee931c84c717242e58ad2824f098c90594bf01f6098c17b85eb0fda4d0c1f496750e82176cbea86b524721c6404e95cf06625c3c0934331aab23b24bb541278662049a299c3e72c6914962e585c71595098ea5f80fb05ee17ac27984f90e3a1c7c27084dd2cea1fb41ee841b07160e440cc95590a4a4b6c2cf856f0cde14cc131932b835a068c496453385164cac1448043078614cca6a426383b2098a96dd4bf06ce4b6c145932b0086011c0d694d50e5e164cb8396312ed252bcbe595908a4b59d4a5f85250b0606b40d18abf15962b54be08ad28a4b52fc96d81ad0b265c1cbe3426387ca03cc0dd81d7062e0c7cac2935504c61dac292412781f203cc9aa94ed0a42064c09357d58d8259d2b62d6c5046208d4701567f8872185c30687690af159a6b34818c8b1f163c6104ec99d9259fabe9d7cb232e11a48da57d1837e0a22be7d7cb1dfe5f362338f0caf9711bc23a9188af9318fc36957c783462af26b5ce251ad6354c71a952f1c655f162f19261013258aabe1c6350c720ca2b18d6311dc644f486982232ed15f062f385a4ab233b3c78f8f0d1dfe564478d57bf87221fb2bdecbbd1a06029c5a24ba98ea22ea2bddc7fb0f195ede4d182d513555b8684590d3042a3b8a764d6e12f6e08741198ec8af6f5b8476882191de91496292861ca95f2bb456e950f295e1e3abdad7b51d9e084475d57b5844e086c83d57b38fda4d0c2f185c2af6315142a3874308915e960dd81bd04a55c3e0dd970e865b4a6c1965719ae3224d415e8930ae330b5416489c485ef1bbcb8c412785ee049ab32c6070c2a1b4a414c63f1051569e2ff95a6a5b70c74b3245338a664b6abb6c56f0b3d5daebb58adf034e2dbabb5c1b103522af2bb4cae1034e2dc2ba6d637082223e40cc57198fba5c56a5f96fcae1f06f412654d587ca5352b79c2f7065d56463129590ac7301ac01f808ea8cf00fcb38431b863658e284dc79905ea519a83ed07d2e1e426c10b822f2de55c3e83e823704425bca84dceb5044641da83ed07d2136084c11596f2a137438410a8ef4a0fb426c83e821f1d795c1eb83970f042e08bc767570f9d76088c83d5707a1663c6c10a90faadfb17ac0d792c903462b1ab76c56f03315a261df83b5065d59feb3f90d121aa08dc763567facfe3b941108edcacff088c10f911aacfb49d49d848778a3a4a9426c857a8f6b21dc3da5665a5360c7c2a44d018b92171c680565daf4a1512b2dc3e729db4924b2d83c48f6b59743da94ed17d159766188bf905a22c229a7c29d053243fa43bd34f10ed59261509140ac1b0304b06563f9eb609e48455631a27a3b8c2379134aa730874346552f8052043446854ed85760afc56f54e78b7a13b21c2c38506e22b7243bc87715de0b3c56c534f85aa0b2416d8be4a5e3164c3c645918b2211e603e8478a5a70de459448ef8026592243bc2bd05862b5a3dac2c505762bd2395c3f710ee53d2379c4092c2d1bbe076936e854b1cac978927d25961bbc37992792f3a0a921b5d72d11690a960648ae716c62c441638b21080a1f3c3a392cb0dae2b3c3da8b3106d60bc41fc81e929ce2174430890d10960a9412d8afd07be25544a892d124862d923dac4050f9e1d1c96987b507be03245738b2107022d6c567895512a2163447792d116c91ed60648b6315ce19e458882c716422bf40e294ed16ca0f8ca9c87b521194bc693c92f0a5a3176c96887b6a5e31cac93f80c916c62d9c58886db15ce0b1c33c9157229a4bc432d934e8e5749e439580c92a5e2cc4590836f2f3a2c8456792cb0dde1bcca978b3112aa254420287cf2c622d941f1976cac6317441788735025653baa97d2d316b60e3c59084050f9e1d1c2c6952f07062b3c477955316c91cae04a8367071e49e43955543aa1a493caa452a98e6a5d3294bc5dd239149e620196168e5703245b38b2116c62cc4178875107f6100c0cc927f027e2c441a293352a611c969b8906d03111bc6202954286af190c3a242ab8e4a1d142ff929685030e3c1c882fe81930a04bce80c9055658c420881992c2a49e4b76835322490aae064841103324dbc140960b2f3a035cb0a879906ae))) (q (ReplayFast.packedGroup 6 0x380c6ec8df111ae36b4bf38e271b0a508c2448e4506ba606cbeb57e7889e0924c0f823b28c637626c2c44f0492083cc0f921f048a380c11d8dd91be2235c6d6879b0f3236146bf829900b61e540f7931f0c8e0cccc168e449b0b092411d8245089e37c4c058435041e607c90f8e031bb21e742e085bb037613ac7208653053607c46c2833725e639126c2c5bb0b7e608246bc05f11ae0cd41748e2703de6074720444f889e31e61de8198889f083c11d8245303e5f9cc0188cd24ea113c323864f18f2605a227c20f04760914c0f97e7243e1e6c3cc844f301e50d40fa83331b0a6044334982d8aee1dc2c08d2e7041e487c17481f5066660443cd8799305a1dc433193171c5560b62a7856f08aa60a63c28e24b0231e6c3cc8e070cc61dc42a7857708aa37fa6c2c20f303e487c17482451b0a35dc70384eb28c637fa6c2c20f303e487c17492e7263e361472984eb262e38bac07c44f0476607c973980f08a63752c07c23b048a3744c08980e98f30f041de823b048a60441ae84350f3a1e6c2dd85bf0376608c30e8dd30c86377ca288d8d2bfe15b42a1444f98f2113cc08c48511f1113e63c820f04760914c0f97e7243e113c031982930220a6cc15c4e31c55604603190e7041e07c4199817502ce38946ca856f2bfd113e11d824518f2607c973803f0376113c6ea805d1aea1e6c3cc957f02864d543068766889f375422790e698f308ec1228c79302160a6a1a80631af560468739811301d113e0b38d8d2bfe153c227581180c64aae3bd8e2ea1cf37fc0318dd098f308ec1228c792b820ef41e0835d2556439c9559811304a3832c08d2ab066e1e1471d55c1877a066a63cc23b048a083cc0f97e7243e31e4c0894351b0a1dec6bb4c7987820ef411d824506ba0f0cc1495c1090a31e2c14c20f04760914c0f97e73052378414d84eb1ca560a61e083bd047609141ae92ab304b1dec3bc8e00afcf487cbf38dcea55712242b692aaafcf37a49e58da70f321dec6fc87851bde508c2b78ded2fce1daac0fc245049221ecc0f8df11bd21e046fb87851bde14dc6f58625088214ec01b8d8eb03f232c122823b0492083c1de83c13006380c6ec981f1c4e018cc12874712024c7c1ae8dad10722234987854f2bfe609e6cc81671c056096124823b041e09144659803303e389cc1293ab1bb160961248e45303e389c11d8dd9041e1e6c3cc829b1c824e941999252b0471e743cd81bb0866191430e581f849208ec122879d0b8216ec2df81bb086a602cc0f8e4525e6508cc10c6430a85607e124823b048a10d4701879d0f360ef41e081bb0e8e0d74c0d861d0c861ddc721581d853213ac6bf581b9bb20cdc1e183bd0cca0acc720829b18f2116c2448c7b1c6615540b78dad2bfe3662c05c4351bb2380c3ce83c30b821e6c1de85bb078206ec322847f25e61874722835d0cca0cdc1598e41053631e2c01c79d0b8216ec0dd9803086a492c32292f33015492e3ce83c3077a1e649258dd11bfa193ca0094331c0e1bec33292930df1492e21a879d0b821e6c2dd81bb24964bcc30e866530361dec710581ba80260563bd8e52b0273924a008e1aa49718fc321924b0c9e1e046ef524ba4961e04725580387860ef4c019813302a606627182b0b02b605cc0a8dff1ba2138ca158d76b02f19343278dd4b02b1e743cc924b302a198c37c86fb2866386caf08e22b02b1e0492587990ef6001472b87851c76539472d58138f3a1e6c0dd84330c8a1874331980ab0233744c07c77b1bc1602ec05980d8f0a1de4706580bb016380470685370ee63822c05c781300f601cc04c77b1c75601e29b877b1cad600ec018dff1c5650043c087851c2238b429b8e24b0071934c018e0724961e047248e510f321e1471b94e51ca9600e3268701280219f4311980328f6374ac01d47b30056016ad68e34b00737446ef87850a6e375ac00d8011af635d4ada8d80b0034b9c90f94351bba4f046ea57ff9c4e38642348d54affb18943118e1eaff719641088795244257b29fdc3e327f5213e42782e4aff309d497157f7afee119c2358f70afef3dbc2388f76a9770424a5d57f584ea3d32047c069007e08ec04757f3a5c60bb642782ec8acb17bc2b257f1afe22da43588b54afe31abc3568b56afdf01842ab8456a603193c98052a3894e4a8abf6c02f0c521102ae6c49b2b99507618f941ca73b084c9ce57e580ce4faabf1d7e32fca3c62bf5c4e323cd5fa63ca80af101e20d2bf3c33327595f968ca8473237d5f8ebf18f2508d24682bf1c46508da3c2a418c06305360ba441882e4afc3084c86e57df80ca02329ffc02904364ffabeec05504360202987c659261d2376258803311ba243abedc03929255f669738456ae0b174c2a1558f838a0dfc842507fa0fe3afc77b82131da541feac7822b043e41faac7d09d042a438aa0bd67109d92fce3578bf2a4830f2416b86ad24814fee3f287b6a42f174c2cb9216a083563c365879d27f51e1e17897788d8b0f8c3f284248b4723fcb46452585ae1062131c5cb04c606bc56342638b9624a449682630a4a17141f186c50b462b543ec955b0f6e1ceca0b45a38b46098cb8285248e530f8c3f196768b47172c1318acd0b0a1ef43cb85250b4217142f584f309de2b4456486770b461e1ca86950f15822b143948abd0126167c82047878b96) (q (ReplayFast.packedGroup 6 0x4bdca1a82e930a6137cc2758538f3a17042dd8e511c564bccc16c7731ca54bde3ce85c10b7637b46fb92f325ed5fbebf793671bd55fbe17493672beb38449cac4df1c394d9e9b38d83809a0f0c1db97ee8c4718843118e4b2bba38b26bccdef05d260b20fac2a90f361e5ca37820f0552290c9ca95b103ea233c4038d79005e0444bee4d7980aa083c1548a43272a56c446582e9286a38746bc84eb28c638420fad7fd041e015417494350c9e07d4199867d1b061dccafa802f28fe0b34bee967d100957d63cd87991c42494c70e4d839ca2138c6c155b18c9e37ac9ff8df72bea1894b3e88cca7ff1e6c3cb946ea72b290c10793ff272a193cafa95b11bed57d63cb87990c461dfc33e8def0df657e46fd55b18a8214dc6c7816d1bdd4e56467880711960154ad89395021635929cac645272a518c6f655b1810200a46b280dd283305cc6f753ff841e01541748a43286a608cad888cb119e201c9ff95f50cca5064c27c4e31af550665218055283256c2afac6451ae24e54a318e2aab63083c02a82e9304619140268a430552091c227879d0f361e5cc1895b10cc63924ad784c71c6e1b4c3bf964f06ae3942ad8d83100aa0ba4a1a98230c8a1e743cb984f0cca56c400287112be9613ec11866f2bba3922c18c7032b9156c63b998230f361e5c33784e31b0651be18f8356a857376402a8df11c820ba441c880727fe35b44468645272a4c5c713537b863a4d9a521d37b0552091c2278d551bb237c4107800380aa290c71384df09c239046bf865305d2041c41c92bd100e000a521d47b2856290c720537b8552091c2278d551bb201546f8820f2b623864bff84731c66137c720829b05d220d49bd84e11afe041ca378dad00ea15b49ec9830ab630aa4123844f1aaa56c4713846d1c6660f629c9830b0671bfc9f655b18552091c2278d552b624d9c18e983182ca3662bf7c0dd2b5e0a32ad8c6452b624e546b655b187860edc05195dd0519290e2718d7e946b1e6c3cc87670ed2153c199942c8cff389c227820f01025ffc236816b2fde38ca154c2a9089e0952154c2a93066113c1db83bd078228d433f865d0d02196c1ae8a43304210849774ce78e9e396a521c3c1077a0d740dd86392ede16fc52195b11c5e339cc1e8578ab6311b4c10804d07860edc1e08e3d0a7214dcad8880b06560a349b34a43b04236cc7184a35837618e4bb782a9306628d43ce879b30461874521983108c61a24c1ac71f1c6160c63cd879930621d9c0a58768b06337541de83c106ba38bc19b8a3102ee12647124a43877a0f04c188469309e0d74c1a83c1077a0d7410787991486614c3438a830ea228c2c29d8211bc5290e19b8a430e9e50b2c1ac20f1bf23784c298687306a51ec729585386f228c2c27d83108d2083c3cd87990ece1da42a7856f066650b40bb8dd6a85b50b498758319c46320638f9820855360c4c198a35089e06ec6aa86392ede35446409823055132066a4865900c6352c10783c3077a1e641e0865d0cb60d746ae82b31ab24c7c19b829b1072320444694c485535dbc6a88d490f361e64c278d5d0552606cc28c56f0ecd0aa632c8063041e1e6c3cc876705521da2c27cd511a92083c19b93a508c61a24c26c71f1abd5dbe3ce879b086a5dbac25c46f00ae5062c24c79d0b8216ec7108e11086a4bcac23c7850f0238e2c22c17702d6365ac21c7811ab561063318d58b07f1e146a9583d8a6e1ddc716583b8ee6609429b8e08b06760cc6fe98233062380c33f9839b042383ac1bc7970f3257e4c125833889e09542278d4d306637fc2348dd1041e37a4c1b865b307160de6f48dd1041e60dcc1cd47b1c0d60de10798350e26383ac1ac79d0f321be414993aab0671e743cd81bb086a60c470186392edd60c6227867104a960be29b8e32b05b389470b8e370cca608ac0ec4df1ab1602e21a879d0f361e640dd861d0c866074c0587710ad61e6c3cc85bf0ed215f2c0ec15f1b59602623784751c215fbe29c8d9899cb38cc2378d52946b0f041de835b089e083c2df8255302228d4323867f0cb6197c2c08ce53042396a672c053077a0f041ad980919ca339e1e183bd05661e646f68dd51c560cdc14d8c8099cb0f0c1de82b30f325fbc6d28ddd0672155c6408ce70db63392bf7c799263e0cdc41c888d2fde36bc640829b1b4d320663d874f190160261e183bd05660f041ad8de91ba236a46ff8e07067e155cc044db39c4611a46af4a3583760f041de835b089e095431c98110f3a1e6cc11861d04aa16fc21a858107820ef41ad981d1b6660b451a8d5d1c5e11a47104a358f3228d419b833f1b5160b66a48dd508d2374ac0ec43507820ef41ad820f08c61a1cc0e98211bc616fc21a85810f32396c19b8a3594861d3c51a5821876e0ef43cb8799303f107c3f5581d9ba236a46ff89011c1936ce2df84350b020f041de835b0f3228c45398a830eb638346f083351b65606ec0d8d531c4a11a470b581bb036353c2368e10b03711942398d50b0231e6c3cc96bab01f38042358dfeb01b14ec6c9580b8f02395a41bc8e5106d602614d8c7a889f113c63c58039c1e1dec72d48d7b01a235abf3c50926861c82227c03f089e118c96f83bd1b0b045c0cd48d7b0123802244c48908ce11ac70b44899c4a11c4708444f848a08ec124820f077a0f04c0f921f089e) (ReplayFast.packedGroup 6 0x13bc015869090a7214c31c844b0056170424e8e4d06aa4e54a3384eca72b0f0c1db939490a718e4015984d10a6356c348868b093219746a987751ab9214e015939910a65bc29c8c46303a64e449df95a72536606cb2795af1b655bfe3ce87970e361b2a9cbc02b272d593e9c884632b4e4a6c0e993bf303657f6ad78e30ab4f4efc231802b2bfa1a4440595a6abfb4efc9c881d3076e0ef4c0d95fd2c9e1094ad7c5f32b5d593e3cb87991c62583e38f87eaabfb00ac9df939103a6606cafe850910a557f69c893bf2b5e36ca1aac65b06a957766a88e2b1bda38a402a86ff043604449f655af8f2e1e6438f87e8ab4f00ac2e085bb2b4e527c38d84d6ab4f0f0c1db960ea77f4efc9c881d32ffe3554713846d307a33929dfc1d3272254bc231929b277e569c6a8846b1aa617cc6af55a788de11dc71285f31c6154bec048d5108ce353a9dfd3bf076e0ef4a9784f3084a1e5c3cc87e8ab2f1c74212552f80560edc1de85bb037652a40c680cb031e232405b872503c204bc30293fd004952a6964946fadfa2cfc0d08acea77f074c9c8846300560f0c1db93bf3036527c94d80c32bb60a329dfd391277e11bc2338d831a9d4efe0e993911aa211d46c18e10a72b04641465391877a4e4403280670339360e0158d83293d4e46231802b29514dee19a8417180d4dde3bd87731bfa4ffc70f53678ee6394297bcd530a6e1dcc6ad52ab92360a326d8c0fd1c6e045c6be8def1bae1c0410e805b27d9362601580909af306ec31c976e847b0a6c5fb41d389c25702026c54d2b2e4ca2015c04d005608f411c8dff02e2074a3fbc7171c6108f602681bb0692190c11e866d18f216ec2df92950a8519fec23844f9c121dfc700423d8056013411c823d03761914c1183490cd637fc9558e2686931e743cd84352f8d074e015804d047208f4227879d0f3606ec6aa8d4d1aa210d4336867f0c3900ae0268239047a113c0158d551a9a074cc1f43258f3a1e5cb8e86cb050a12bc69f80332bc9074e015844f0692353c0e9804d047a355432682391a9a083c3cd87970f02356c6af8357064a60846a186fb287519fe32198428693013411c83b707820d220e9c04d047a113c0158d5504720edc1e0846708d6353c1a48d528057112c0268239047a113c1db83c103a600ac23697ff1c660d2629b853906564d9a015c04d047a074c11c8e0300ae112c1a498230cd639143fb888f101219fc0158d990a72328e3be8e328fef0d24c118647277d0d26026823d03a6015c2258e19005e0d2433fc04d047a37c411c8e03022219fa1a4c05710064b9c1a48e450caa114a398c3b7077a11462f9841f26850d2602b82a90a9e11420e9c04d03a6608c33583490f021e14c034349809a074cc11866b047260ec70641d388de193402b804d0472083c3fb83491bd237f47048d7903a6073c65187312865328e01788cd119e49d440395e5010212bc07e810d020e359c9a28d7686931fdc0268ca30692362471c815f1b621dec72b8da18ade0aa26c4c04d1af20c941a4816b02be365c6c492b30ef636826bcc79b0f2e0d5a651c7f71c3e05dc0b5980d1c2d290e3cd87990cd60d643b847f7809a08e43fb87811bf91fde107804d047211bc32680570fee290a154c79b0f320aa2521c64d28661e04398c6fb30710aa63358766809b113c10782a9148601346a487311ba611d465198171baa0d246eb92f7119a49d46bc52f78f2e1e64a1986fb2bf2378a6bcc04d1486113c6a4873103ea374a651cca31bae4ffc6ef847d0ee6378223ec79b0f3211f2651c4350f3a17042dd81bb0ef23784979864319451cc602682a914861cc46ea8433037619142dd879d0b824bcc6f093ff18ff1dcc6ef4731809a290c6e7844f1a921cc46eb8c7f005636342a08ca38efe377a63fc04d1b9e113c6a48111009a0aa45218dcf089e35243988dd73046091c3cd879711a2376c263877f2b4e377cb2783568e631914246891b2bb6358ca978dda83ab1e6c3cc96fe81bb119ca28404d81ba232c90f844f055201346a58a43041e4ffc6ad87730efe35746a981d506660d4c9bb8d4483ab1e6c3cc95fd24a63544a668d5881bb113c154804d14861e5c3cc80dd1a9e4ffc6ad877f1aa6357c2f997bf26cd037622782a9009a352c521864f01ba356c3bf8d530f361e643b98d5d1abe07542338d5108fb19a42b5876683ab083c3cd87970f3250cca0086fb1ab21fac1c7925281bb4ffc154404d94860754026846f00aa4e42026c1d5243e232c419927514860aa402680dd27fe5ff46bc8e1f0efe385a0fac6251af103763cd879728de1cc406e81f508fa37b2398d5dd1c5a188e3bf8e2483eb0374231847d306238a206ec64507860edc2dd85bf1236151c146937a809b07544198a430552091c1b383b70b7606ec2c193ff03ea10cc02686453046188c9b3848d2b5e03741c6831d07224a6c0c892f7272a1cc426f8663140738b43b98e2e8e631c0c32781b507860ef43cb879905665f9cc29829b0d2a280c6518b97194231fc46287510e6254fa9cac79d0b8216ec7258e2925e61dcc00241f585524ffc0ea883324ea290cbfe81f51af311d49d841f58f2e1e647088e1f0ee6388c71085f32bfa0e3c3f641d580aa290c154820f03ea11dc23a846f1af24ffcbf781d5309e37ac70882e92729613e21980550376))))) (q (q (q (ReplayFast.packedGroup 6 0x258431f82ad064a12bc017843e92c300ac71a88790efe366a3bdc8cb243e1dec443c02b10fb0f0c1de8853a52620423bdc02b07860edc1de82b30ef61c741468ddb2c060a6ca3f8d568ef74e440158de3053651fc5fd84851abd190e3ce87972f910d5e08996c8855b1e743cb978c811f1dfc047406f80de160c4b0806f0b0605fe2dd85bf0a8505f608c818e811f1e14704406f8ef601bc047817d0f0238020bec08f00de1dec0be877b0e6105f63c08e0e811f023c4298e451c661e6c1de879902fa17fcb76876682fb023c4298e450ef6380c719806f00561e743cd817d009205fc3358da1263236b4be3815f1aa905fe701939100560ef41e08dd902e2355424d98071b5a0d6c0bf942482fb1cbc156406f8ef6023c429939100560ef43cc83c102fa38647198e031c8639149cc8d99006e190c71f8629088221ec973806f06ae376410f930f1aaa153c6d2435782d621f2037c17d10a61dec7198e430f2e1e6c0478e450c8638fc1ab802b273238649c8806f1be121a697d922280df366401b8629088221fc428887b25ce0edc1e08e470be64efc9a187170df6104c72088dd278235b46bf888704d20b94149829b00de3762321c79929ca391a0bec79902fa189431097fd1c2e386ca728e2282fb00ac1de8869119a232c93a92e73012190c70f8d9302fa356a6c9c64d2a65190e973877b011e4e4401581bb0c864e646ce8da91c4237f46c98e0d093605ac6a74e0da5ce1e743cd89b10c3a19ac98b8dd29b534e442208001281921a6c04864d0ef64e4401583bd10d24e646ce867d0df64efc7078da302d605f46af4d9d80564e64326877b011e4e446ce8e0d1bfa364401b844110f64b9c72b92b3055236a42a7806108a9395e326844b272200ac1de87990782439c6e884550446153c6a68da58ed6601c1ad4d9d80560ef411b822110fa05f46a4487d80564e646c68d5d1a864acc0aa8d4490d34e447048da5046637da3bdc08f10a64e4443493ff0ef6390c72b864d2ffa23446ef887d119636746d2c67d0df64efc72c4d9d843a37da43ec8d11bbe018c326879b0f324b9c22a854f0ece198c72895b51bed1dee434808f10a621f47228e211b1a35740178e5b277e1c746fc877b0009363601583bd02f921f64348853272200ac6d288d110fa37646c68d9929820c7483685ff0c7e4ec451a967d1aa93636b788e1890fb234437d93ff08964e44015864d2ffa21f46e98d9d1b1a5144a1d887b1bc61c7438b8ddb1b9e377446e82353002358c6a481150936024a6cec87d11a2374c01594c1063a41b431f93b11bb635246e7802f0ef523463cd87990cd60d443b4487da7fe5ff49c8802b11a21c7438b962f10fa0874ada8a351c3a17fc06e94c11b3921f69c8802b1bd603746c794c1063a41b42ff93b110fa352ab17c3bd0f3221ec973930f288b153cb17876a91a34ffc2dd85bf11a2152a6d2c86910a64e443cd8799277e2344bf7864d304a1d9c3b4854f0ade0d44c068dd31b1a3694a2880612889609643493bf0cd6378c434939110a64efc46897ef301b21a49ff93bf00c64e44a06888924ea60dabf7ce191b325bc6a28887b25ce5bc433593171bb15bc63cd87990ece1da42a78351261e3762468c853272200aca60831d20da17fc31f839706a24ec44688d551bb228d4b3ec21b1be14ec624d9395012523466af8de310fb088c51a4869811e112c9c8802b0f361e642df8e171c764ffc71c88691b2e53042ff8767264e1da2434c44b0f3616fc3cc92d510fa375a3bdc11111a10ab62dd85bf0a95023e04796f110a61decc1c93ff0caa00ac63c9807055a18943b98d5b10d2232c97393b090d31bec9c8867d046a21a29d8c6552a650ab64298c790056601c9ff8655085a16ec2df8e431aaa18b439193b110f6152ca6085ff0c7e0ab471f8dd9036a230c34a8e410e2e593a9d8c62d27224ec2434c7731bed1dee429980d1c65023e429808f304a38ca047c853011e5bc43bd87171c8d1dee047885300565bc4c1d877b307a601c6aa93911c8237c4723871d1c7e18a4bf7869509f226b4b3e8655085a1d64434888d2a6559f631486552b6659f4444583d9c061d1c22583bd078216fc6d6858106be155c19c8c0aafdf1e64610851309362bb40888d548ef7214c0bfc02b077a4b6c0bed8070331023ec1d96f110a605f43bd97ef0c4a4e4438e87171c0a37a496d8e0711ba56d424d8d671ba20464047417d8df619549c8802b2866232c97388f10ef636a4c0395331a99001e0be817f000d60ee4299839a6ee3862c18c773277e60c2972c35d043e4b92c03c03f09364e22bf7c7472c9e4ffcc0156f1b00e6034bf796f0b06f396471180dd1b45530602494c0b0634ffc71c580d8ee660264b08e38b00f214c71993bf1c8d5fbe9ff97e78e8e60dcc0156f190a65bc2be3c49b01215efe9df8e4eade34efcb27ce472bf31dcc72c53bf8f2e1e64afc53979c9638d43ba800490a7214c24c85bf0b76150c4b0c02b27325bc24a6c9610d5625326cdcd9b2732392a429c8532c9e00ac348802b0c720d549c8879d07861e6c1de81bb0e3e4e5c4d8861d1bf6198415993bf1bc54e5e38f93970cc2378c10d8dfaac9f214c015863906aa569c9c881bb1bea1e743cd811115c2252410d861d0cc23772ad3c3bd2c2d4efe14d8bfa90a718e442996ff0e36) (ReplayFast.packedGroup 6 0xac0008645293e0f0c1db83510002023c156802b295a0c7c9cc8491084e00042478491087e0ab401594ad011e0c7cc1193910f2e1e64192877d0f0a1fa438b8e451aaa4b6c335942a887f00ac00094ad011e4e6418f82ad09e24a6c287848f09220edc1de87970f32109cc0f8324884f36440b68d4c86ab383c192c7851c8d0ab60158001293e0c94015808f27320ab400094ad063e380494d8491308a354a192c3c3076e1324263828c811f00ac00082ad011e1914a6085bb0b7e151a047c2ad00020d54247808f089e380a047c00106aa123c156808f055a0c92047c781011e38e2192c3251c850d560158001076e1914a4f83c306a3576c95543258f0638ca156cd83000108de71a82218f0a3812037c06f1b9e08846f442339c56394c2a88e3682ff37b46fc85511bdd01be10e82331ba10146c018e46809b015410d9832804f4fac2a5400180de009c3518001009a05fc71380511aa905fe01586391af2354424e8e4d06aa4e541568e2a809b0004013806f272200ac0268e111c4e10ac314863902fe205c9ff8d951c5a514443d82371c620ade38f868a846f191c32d865d0cc238ac7178dd50d2a1c8c0da88c282ff01bc6ff95fd1c4a05fc32e877d1c5d05fe037817f1bfe18e4013802b0f3a1e6c3cb81bb0c3a08dc4e09835137a1aac27789b4846f01bc1188dec82ff37fc31c939100561e743cd81bb02fe18746f68231136105fe6ff83bd078219743308e2f25ca3752026cd7900024e4401583c3077a01344298df100063762026cd791be2086c4438dd8800301bc00095f500020134037817f046e35446ff8d8d305105fe0bf823780a260720bfd3ff00de35447168d8d0c450136000806f009a38ac15b823727fe0c940bf423780de38ac03c8671272200ac6ff823706a212843fb8c1e86a338ac192c7f7277e38c215bc02700de1c0c6f6404d8002009c9c8802b009a4ffc26f8e51056e1bec72a93bf0efe38da15bc3251bba0adcae443258a9a0d44c16422384460154980404d8002109c26f84810ce24e4401583bd0782381c11b8325252a01341ad8daf18120ce4c0544278002137c71b87851c0d0c9633498148003009c3108671272200ac34a864900020c94213843f1bd6352c6f492db085611040af8da70cca05dc6f746658f3212042b68c21135a23e460d88c50eb237e2220c6490dfa1a54310939100562334470867d2b9208dc2208dd0887f109c192843e88834f1c408443fa722352c4438dcf044656c2213c06f1bd90c9603780511bd90ab601f86d700561704a0b4001855a0004028c03f00d612146c44001855a192401386fd0c424e4401583c3077a00046a782350cfa232c90f805110a6374a028c29b28fd000615680270c424e4401588dd00a20c9469f941d1ab6000493a88cd280210fc3b988d11ab900069c8802b27261dcc0008d5d24be49cc6a44325a72208d4a0082b7919a49d4bf64051804e4e4431088dd055a19c401592db2802232c46f8051056e0a4c14d88111ac50ade32480270dfa55da028d3910ce24b6ca0088cb11be0ab432480270dfa1a5401580510dba0a4c14d88111a9101460159391004e1bf4a00802f0dae0ab4467880700a20adc08388cb11be192434a83c3077a1b74270929305360c9215bcae909f22b82028c3c3077a03f408a97dd01020adc0288325902235d2156c0270dae188403793911c2223746b482ad280223344659275064a5fb46a8432580de38440138621272200ac19295cd1c4a05fc43c93991b290c96032806930010ab60378233043a08d46ff8dd5084e3542013c06f0056009c7088e292bae35a46f68033064a389c2208d51055a08cc10e8dff1baa109e9db84271405190e3b98e2c855b00acaeb8d6900660c947138ded0c8638ac9c89401119a49d4af284af055a1c747184643805611046a8882904d2575c6b48033064a389c6f693910f2e1e6438882ad095e579443f880f015e35ec08b94670a061fa471844418056575c6b48033064a389c6f6863f27221e6c11a810d088250047158711055a190c2578dd52bca4c14bee4643a61613bc4d844418c4a00acaeb8d6900664e44a1c43259bda00acaeb8d690c7e4e443ce87972dfe1c6c257971d04d20c946a884411baa13bc9604441821a086c02a97dd100a200c406921f015e0ba4c158d7a864b00acb5c4027a72200ac3ce879b037610d46bc80271c3238fcaeb863f1ada0d2430e8df10066376432386651c820a6c1928d55007e01ac2428090864b086c0868055273e5f72013c4df00560f0c1de802710a600ac1de843f1b9e088c1928d4a887f00ac1de821d046a3524192c4851b0a58e2013c77b064a11046f9843f24ca009a220d39100561e743cb84411c92575cb8e88290c8635c46ac85050a1a04345704441a72200aca0088cd24ea009c220802f0066355cb018d6e888318949c88440804f4e44015954d0c86009caf3477b80de06ec70d863f26ee6122192c43527221e742e085bb03760c9421f9813280218fc1a492f32496394c9ff9366887f10d49c8879d0b8216ec0dd8df51be6192431f943325e61bec6fc97e71bf61de4c184325a72200ac4669275064a37ccaeb8d650066579425782ad0e3a37ea192c8cb243e06ec1928e490c7e0d246ee943509c23602192c8cd24ea18949c8802b0e021dec60f8481090a)) (q (ReplayFast.packedGroup 6 0x10cc8d091e3047602bc4138fdf243e0ba4bf544c785da25846bf809704864412056cd7f12c2025c125824305ca083c88c90d300c602b4413921f25ce4eb498f8333228a434c32c80630c1a185ca62876c815b35fc4b080970492422c06f913f041e118c00c8011039602b47ad42ed812e118c3068605102d08ee13a95ec815f09d4bfd409781be0b946bf820f12c210cc26580970df602bc8cb8fd523aa18a43d7871723ae44f43288695053a581c17684cd11c243ec21e9299047e08ec8b7808f216502be04b84cb01be0b9421984671f8a466489480af08660b942338d7f12c2025c2658fc501be466426390a5086a083c2318019002220ac0e580ad2fed1dee9008834898f1934107823b225243b43ca8835015f238cb03919b0e2e468204bc96108c60064008808d0996037c1728961086603f408c8d83098e465c7ea91d51ef6017401982770962025ca2380ae898f0b946bf820f12c210d421984672fee466426382770e060a2c4f2453d89c6466a266d1d50d2a083c17686dd21f6238411d88d91af64f12265c01108c600649c0896085db194440640df92c2118c06f8119099e133206fc2ed01be1c6c38e91da81bf10dc06f84cb0872170c30986050f2e0edc1e18001050e1b32176c0df09960b94233877a81bf0b946bf820f12c210d4219853d01fa045c176871b0e221c746c191db08ce5fdc263919b1f8a429402e8097053a4df440a80de8a7b118c266c4cd0a7a1c743d7d1db05ca119c21991a08a7b184c30286cb0f2e213a266c6050e365bfc42742ed899a184c30286cb0d9e53a41f6853d050e0eec17690bc8a7b35fc4b082e5041e008c0088433048a09240e7813d0a7a119c263453da2de059c81244cd8c26181436786cb07da070c14383bb2c2d0bb630986050d961e5c30d802300221ebcb4342e59afe083c4b086130c0a10d4219918905ca43dc11f823b048645a489a90ad236a00e4402884d1056203c266811702320bb47e78f770e0609cc05791bf236e12bc36587ad138113364b08d7f086a0b9487b9135047642b412191b5100a3894231853d120e46dc13a89e50516133428b88531379133621a8e250999241e231843512c235fc17290f7226a090c8da88050a7a256c712884f099e043c7bb484f8a2e214c483484d886a10cc8c486310072004400f937d11aa023c7bb82691409201621a89611afe0b9487b823f22d244d411d90ad048646d400884630032083c37d808d05db03f408c8f77082e09cc176937c85cb10d46bf820f12c2118c00c801105ca42b44029169049644d48da864f011a045c08c8fcf1eee21343ca4805900a10d41728d7f226a0d9c21a90ad03ce10cc8c4820f049e105c37d863100721c5438d91b9236e0a6c13a884f011d201621a8e2512c2118c309860d0c0a185c402890f022e256c8df88530a2e597c0d392390bc2265a487c4350866462417290ad007235fc10789610022007c7e7890f22d2092c89a91b5286a20cc94c937d11aa3ddc1348275140b046406884cf236d243e21a9135086a3f3c40282e5215a258414c8a05121e04244ad490f86ce10d408c8f77082e09cc52f942f13c9201621a8677100a46d2426d22126f90b9621a8d7f041e258412491b5226a193c172811702323f3ca438f7685cb0b9421a8d7f12c209248da9135048a45a47128463082e14f44ad8a5f021e02547bb8853099a145a29ec4351c4a1c0c8df91b710a6145c265923885cb10d46bf8961049246d489a824522d2083c37d853d086a46d432782e5086a44d437d84332312004400f91bf0e2e1c748dc91b705361a5427986dd01a223847bb88d9121d0b9621a86fb22d244d48da84170c9e09a48df87170e3a46e48db829b0d2a0b94b99884c8a7b045c29e8fce9b0744f423391289b030f7c9ef4d7f802200649f189609af742cc13a91d49aeb09cc7be4ae98046004421984391ae92586219843512c226d4231860d0c0a1a24219843512c226d438f97e2936b5f4c236847708e6462a4b0c9611af61c7c4da8ae89af710cc21a97e2936b10d421989b51af311942358f009aeb150c2ee813c95d310d421996c49407184c30686050c2e597c54586ab1559270621984392d1d2586302860d08c6258421984352f9e1a2478d49618c0a18342318435138211944b049c1886610d4231860d0c0a3bf477f846b0d123c024dec011003e17d42eb80ce936b3bf44d6c4711e1d258623886891e1d241e30986050bea175436548dd89c63c7a443d73f284d21fe206819a8d671a543594853886e10e42f885c28ef710cc3bd4829a442524a40bc71f0d112036031829b27d20ba2402c463100718343028688836f06dc0dc83ae8fef17448fe95c68f131ff4382477b9c2e48e23acc435086610e42a4872f0f121e3c3a3858d0af22a72391c43308725c12332c7992471191e38093ec8c8b17fc30486ce8c470cdc14d81f08a7b105ca5d452d80d24faa263c64d01fa046408b8f7122523f1404b84c704764af487644c7a25204647b881171f8a025c326803f01fa13ec7e292bd01b643b2247c6270cf912061808744889f113c08881091cf1113e7d881051dc51106afd8ede887f0f6435685c90f51109e1f0962886a318ec3d6935c864b09dcc19431f898e14f4296871d0f5a4102156c5d527f5023e13a822525c500ae33489068003) (q (ReplayFast.packedGroup 6 0x1bb64ff86d7116e4844376495581aa0f7455b488787ba28521cbc9552a4e221a06ac9ff0e221c5c4fb898701aa06bc0d183972a4e25f21cbc1ad035e164c0d18a4d14d62514532897d0bce4a5c2d289d081ab27fc38b89f70bd6008c008809515620e5c55b83b107c6035255bc9ff0e2e4cea06ac3e126420352558c5eb004600441ff9619084a0f8409e80d4955b425c861821d21052a76496851313012a5e16881c51e912a46312803904524fd24fbc4f313fd1bb63e283f707fa1bb44fb49eb81d65bba191c323156e27ac3578a969517518c413823a94f3516c29d956294e7067c4a24a5994b2068c0f04a5f858e491252cc92d147706b40f04a31835625f2513c3df298d28860008288943754bcbff4a0580020f0c1db828893ff1834309978f24fe1be20b5c16b1fd927861e79548930f261c2ee8664930f261c0d881a90dde24b24c8c2f72cf5261e28086e92c4606b44a249558b92171c54b48878b96171c4c344418fc65e720f0c95514b211044c889ff1436278450287dd15622ab4a5f85dd2e8e28842c187350706078448888b50b4217344438a8b14761414abf859e83c327fc556895514b211044c894bf14420f541c187350bba286cba3858313c228143ee8ab103c221643fd83130f160bc43a78a3b2afe2a7250dc6050c2e52fc3a24a0592aa296422089910bba27fc4f086650fd127fe4aa8a590882264430d802300221e5c2f184032d0d27864aa8a5908825e744c849c187b21ab436d92148a0f5834a74850692ab25540d0899092ab25542ee95a7247125560d589549373178c1f795272cee21a6360962a8eb358cca534533818214ca367c273030910e63cb843708722812220d2790881078636789910256288422081e10eb227fc4dc475993c219ec53c41e1825210cc367899103c215243978a1b13720e240958a2113822ab4434875883c31b3c4c8812b1442004400c81e1143602440d08a590c1a008c30b849f0b322a740a890c714761db40a7875720d107860f089b914371b3c4c8812b13fe2882501c391012927fe4c881a12d422962367c129087210cc2ee854b0c0a185ca5f89fe8a0f1b3ca9341e1825210cc21c81e10882264428383010bba152c302861713ff558c3a2450783c211044c894bf144111060cf895483c3083c3068605086a10cc0f0809714f21284289868a83c305940f0420b87de06420f0ca1b0712083c77a81e1132252fc51341e1841e286c1c48ef50a0e29e46aa860d0c0a10d400c8011086604ac51081a114b20e2c51d820b1da207a44ff84010882084475e8317245e0782283c1290a0e144c501970b132204ac4e08a209407184c30286cb14063c9a513c1292a6a0e6a50dc1290c2e10cc21c8a1b144204ac4c885dd0a96558cba84a1b8c0a083c306868f0d16059450d94bf1321286e30680230032185c2cc8a9d034229641ee90c727be28ec0a7876d2db62ac250ac38b28e923661ee88d893c3184c30686050c2e19e44f04a058bb6170a4f0c5132cbd27662f0955e938310cc21c89bd8e82176c2a549b18fe203224ced0932102086c7614997879e54224b6c55720c125862ed8544921f1e5c2f19238920f5844a5b48d985ea0e2c19540d58c261814008801f132e2364487818312c203543698f8703462ab435889e091b3265c3098605120e267446c86d312da1ac481a490792c2068c48349979516068c4c348d992c24cf446c899092c3068c0d0933d14b1243e4c881ad035e24b493c897c920f2784008801f151603540558f4691b306bc4be48538cf24bc2316d2390c5a5d1a426c76719cd18b62198e230002373401c862d086a38c41db87990782183401180190c2e10e42a5884d06020ca409c885308c61664a42876710f6221472d92e70ff223c40e68db52c9e053c1a7849f1bc608546af48538f32183430b88531506213c2cb876719ce29ca429c4351c6210cc71180190022119c6d9948f1c8d213e4c081a314f121360118011027a2134427859902fa2852427c799144e183430b876719ce286a426c0011b9a10cc711862d086a38c43cc860d0046006430b83091c1e21342318599290a1d9c43d8e5b25ce23c46da814f069e4c5c6f1484d8f2e05f439a8a7e82fb10d47188433076e00640088db302fa023240ac437087239642e1480fa58a17b2406c1a312f9037e27e80df0c1a181427b8688900b29bc53d86130c0a10dc21c8a7f0d961aac72785c28f5f1ebc08581111eb91ebe773810f1ccd1c8e0008dc51c7e39246b793151be508862ea87972471037e27f84f701be025c4a481ab148d037e06f93ef270613c442987e501be13dc110432386462a4435889e486471aac35689d88443184c30286cb012e29ec53f8a6f0d5638d41108e3e81bf13dc04b860d0032185c3d784ff1292037c4d8807b06460f7486394c7041628c454187690ea23cac76c8eea8647037c3028617072e0ffc36287450e45037e30686050032185c1c8838f01be3a8c2eb83e1031a2ba43a2954b0d8a0c8c200928d04a1037e0118011072204f406f47af8032004427f808c812f165404b44cd87be533a265c4e31f85131e20092f485db10cc176846508d6469a176c4350866465423891c685cb175c2fa40df886610e4a3240ad8c565fe204bc2ed1afe258404b8249217a0b942638063015a0bb46bf80df041e) (ReplayFast.packedGroup 6 0x378c32c804f1cb6383c0008dcd004e357c115802d0f361e6444181771c7a014472c9493104e487c34694c31b6a01b42b78d870ee20a843318e5480a314dcc088e2303ea391a027cde3009e383c0008dcd004e357c115802d066e4c7c419883925322234a498e59041a01d471880512749083670780271abe038e0af8db480a3357c36f8db30a6e38f2013ce0f000237341e183bd078216fc6fd8225004e0194034806b00ce361c1588de31c6236d41ad8299066a083472d85810aae31ea013c0e300a219942dd85bf05da1c8c9e78243004d1c8e3cd83bd0f320f041ae835b0cba6142176c0010f360edc3cb83c105d9199602880e300020edc3cd879707821994176c2ed2ea11996c088e5b1c1e1ddc72c40519c1e038c21080508c5b0bb49ae44218002373418483071cb214ec6d140519c8e038c02894231c6200046e686271c1e37ec11284210a6e388c01c8467039a20b444194848843391c70787811cb1038e7078e3d0cca10846f1862d07860ef439182432526038a391c3551c7918b63cd87990b7e18b496a85788c5b38f463c8e0f14861992311c011037a1e743cd846b08ca391c71186610c6e1872210ce3d000237347078dfb044a10846da86231c6251ac9ce883325322032311c3bd0782079c1ad81d51b6a079c71e80011b9a383c6fd82250b7e396c2be85552606093ca4644219c7a383c21088f90cc910867078dfb1c7a188c419929903ce00046e68225076e0ef421083c31c621c8c3168e5505660a6c4068417190520360008dcd08d611947238e23101656b46b981cb1c9d0836000879b0f322fdcb5d820c8e4738f470786658efa396a316c0011b9a37ec1128663146a198c23584651c8e4c6c71146238002373411286231c621964031879505d2361c2718e548c4700046e6822511f2396c32b86230f2a39542758d868c3714e46d14617807a4b7a309c5ff0ecd18163318a348b0b37ec10780011b9a089c1088d5f0a5a378a21cc12124760ec40c642818022561cac242218a3a165c2a141e3880a1f4a0f0c3db015649520bec0110176504a06fd2dd1d16054474f401987060e1c601401183c6078411085d701be00640089239125a05f44a4401183c6078411085d701be06ac91c859d03c6078411085d701be0044523817d8be605f2110c011044228c400c8011034a29ca110c01900220a044a241e380320044ac840239b6a155c72d4019803213fc0f040198c0a140430b85eb00321774a5f8023121e1d1431640d588161f42011c011121e1fca00cc011035e2032008d279087208840f080110bba4caa008c723102a161430986050d96006449c895b129a100c06a861b0046004433289670db63924b43401980320f7c0f14815803208840f080cb2655200e16683fd29c51c8e1108a3a83c7078ca1746ed8bce5432359cfb72f5a455a318c40124b1183605f82868b0b140411081e100320f7c995979d0e3a201446d4437901e543a21ac7d92595006693c801904422962219c34b078900662ee801924710c8e3a791e4812f4e2c04b82250452084487040978dda084cb7b401f916a1614a6f40198f2e1e64110801f0032025c0f0832309de274c53f8a8314f6179c356954724fe27e2191c7970f32088400f86130c0a1b341918434803f13e42798019012e1e5c53f89d312fa10cc30986050da6007c53786b10e4510ce21987970442184c30289d10d9a10dc2778322886f1e5c3cc84358fd2393a219c019012e00044e988030e3e1c6c6e68e4f04ea37ea00cc5bb0c1a006424c95af13a252f43164019876e0ef43cb86130c0a0064acb86cc8033213c257897d0b7610d400c8011086e10cc26b81150c621acc23188148d6712bc00080d508661acc70e8deb1b7a386437e827513ca14144e946b38002035421a86b3130238ac6df8ded0dfa192454846b38c5200047208dc31be21bfca4c82750d652606314800101aa006432689811b7237d401c86fd27ea083c11795cd1a95260631480010e062a444c093f5041e08d4ae68d469303000401780371a8e5e646c546318002035421a84331be638a47248dc51c3638fc38082290ca200e4318846727e9213e11089810c261e5c30286d312fa274400f898713ee16ec935884e93ef1e5c21a8433022e144c50d8a6f13a61ac453f484f930213e41de8435002210cc0cc92df1436213a4e8c3b7077a1c7c21249878e461c7c72747238866386c21a8e2901aa38fc2338722803f004400f811501a1260630987970c0a1b4c19197be92fb0354aca4815811a286a110c0df0be60882402c3c31441088606f85ef044213f4bce80df0c1a0064008862d0b3a52f4402808d102a26040cf8948902b10d42198814900b183406f862d0c0a185c2ce94bd0e8a10d400c80110866142c50188050122205650d92388c5b18b440a4955844e08441148ed081ab27fc06a84fd03c124b62ce80de8f8b41dc842821b1d691bb6868821722350a060d0892c83c7100c30280230022185c502825f05120f14b1d828103c50e5e201961885db14ec19340d593fe261c4aa80d514d614040d8896681ab179c4aa89f713fe1c5c3888397130e1b5c21a80d52afe0bb43e28923113e17b42c1967e85db0fdc1fd8a2c81ab179c4aa80d513ee27fc38b8711072e1c5437685ed05da25f40d881a9297e2a724bec58514a5)))) (q (q (ReplayFast.packedGroup 6 0x43419241c783a638c40318061009e391c01380011b9a092c6af8db31bf600b431b85391236368c6b98273038e09aebec8826838f00046e6879b0f2e18bc0e384811cb1038e72d802300c2013c72381d31c62009c0718db504d638f4154824b1abe36cc0a9861a8553009c0e98e31009e391c03080231cb6038c1358e3d077a0f04348875118160d9433084931b664dd428a859e84d736d472d83bd078211b43118d5f1bc60d94125833f1815038e0118061009e391c0e98e31004e4afc6f180e30d221d449d68833253209ac71e846d101a357a135c061009e391c0e98e31004e167c1358db30a2a4dd2135c00104d63732071c04f1c8e074c7188027000237341e183b70782092c6af8db31bf611b431b8e3d0a6e14e448d8e591b460cbc6b98287061a09cc620402380c2013c72381d31c62009c0008dcd0a9e008c6f181ff1cb615443ad80e31c7a4eb412588331b664a64135c5370a7239643178da283ff1e6c3cc865d0ecd038e0278e470d22074c718854f0aa238f427e859e8047153c95f82a9004501860278e47004e1e64030854f01c6378c12082a919ce3082071c01103a638c40278e4700c21e743cd879901c6395432d8dfb03fe1874540854f0f361e6442641ff8002373431b86331c462a2c72740e383a638c4a3d8dfa80c3013c72381d31c62009c07181ff1caa1944030888f283e08ac6f1806305d237ea115c5bf0455018698784551bc6018495f8db483ff0044071804f1c8e074c7188027000237343ce879b0b7e196c0ff89af0c3a187c31b8e23286e22249878de304574afc468858083ff196c3ce87990482378c32c8063261e223ca0f81f305261c5437c40e3809e391c0e98e31004e00046e68c1b0482092c6f18d5f1bf61964031930f005a223ca0f880903e60ba4bee8e55059a1c5468e404f81c638f4027802711a2378c0e98e3103fe39540718e3d08d600046e68627067107fe0e98e3101c638f43cd87990b7e07fc6f192d501c6013c71e41ff809e00046e6821708d61812071c1d31c6200046e686270ce2009c3cd87990456038c4688de304d6357c1aa84671c4656b46fd8e4f0e0610849298333275a20cc94c81ff0c3510860008dcd1bf6393c13a83c3076e0a246f183bd1caa0acc390829b186d0d5601380e311a2378c11580011b9a189c0e98e31146a198c72a8339ab6a37ea135c02701c623446f1822b03a638c432680011b9a0ef43cc802d08de28d42ff86631caa09aca2295b284d700046e6879d0f2e22244469299119e235424782690df61bf43668e4e81c708ac0e98e310c9a00046e687970b7e396c0718d5f005a015c23783391b6a16042ab88f11a3e2224447888d253220244678dfb26fa23540408773091e09ac912433983a638c40718d5f08de00046e6802d1cb608ac32686270ce210b40d987970f320ce46f1984b091e593c21086fb06660d549d6942d1c9e20cca0f874f0e964a642fe8d270d4e2352210c1d31c6211bc0008dcd005a19343138799084218b43ab85f72b664ba4971462da85a1d3c66d45f784d219c4b27846f00023734016864d0c4e10b40d987970eae1d34ad98889111a4a6446288cf039a1a9c24783011c9e1bec94244218f2e1e64693875119b10d66631875118910d560008dcd0f3a1e5cb9382690a6e5174711433983a638c4013834f1bf60044237864d00023734338879b0672123cb2787010e063954b028e4e867311bc0008dcd00ae17dc6b9802d0c9a233446588cf25324b9c40388d52b66020413482750a9e03f472788ef099e5a9a176cc210ea23022071ce5b0456009c1e183bd05da019c071823f041b0d3c04989eb2c85038e0e98e311bc6019c11580011b9a37ec10680e31c4601446b994c91e6508360e98e310ce2119c1068e2285db396c0e98e31000237341e183b7077a0f042df8db50b02155c1768de306ca240419f84671c4656b46fd82891c9e09d462542ed83a638c4013823f00d2306c04884670082388a115c0011b9a08a46fd420d8a6e593a0ffc0011b9a00d43cd8797039a18bc18093591cb1038e29b95f880a30464a59404f8ef2396a013c0271c1e013cc088e5b0eee1df472c82ed1c79013e70780010f360edc3cb87990782391c1aa8781300638f472c87690bfe18b2013c05101c638c499480271c8e0d54c01856b1c79009e02881bd01c638c41a4866d009e383c0008dcd004e357c115802d077a0f0431a86371cb2388ca49882d11064ecc71e92b72fae0d7a071c01100a206f40138e0f000237343ce83c30f360edc1e080e31c8e198430e86350c6e18ccbe18e591b66393c6fd8289061209d461e40e39c1e009c6af80e300a20d64c0140518666383c0008dcd004e357c115802d077a1e641e08de306ba0d6c47c8e31275a20cc94c949302ee396471e84210ade0734a2486271c8d013e70780011b9a009c6af822b005a0ef43cc83c1009e0ccc02881ff1bc60d6c0a680751c624eb44199299292605dc72c8e3d28921084b9e8e4683ff0ef4b334051877a0f041ae807306bd013e70780011b9a009c6af822b0f3a1e6c2df804f00ee01cc7188db500a2396c2c083390aae302c66981ff1b6611bc98c86371c8d01463cd87992df5013e0278e5b00a2075471840519bc6383c0008dcd004e357c115865900a220e4a618db500da361c4848dfa80a3) (q (ReplayFast.packedGroup 6 0xd4bf4810f030635f408b8abe855f375423584671bae08ce6e9853718fd08360ea80eb02fe0184011800107860edc1de820d04660d641578db70332066c033811700a20a1c19c8d6286b300041e183b7077a36fc0cc819b00ce045c02882871ad20ce613994b0855f018c3a380eb302e07540bf802300021e642df82af0ea21d5c9878d21111e22342bc941f119e4efc17486fb0e2e123c6e342af8e8e008c0ea80eb02fe0edc1de85bb0f2e1e641e0862d285a0d943a78067184201441c7818f26861fac67c8515244d08ce00087991a9209446a88c210e9e1d44a16420d82fe00041068d491a8e35746a88627146a56d4c20420d82fe000410682af0466189c31286211b7a56b46e242af80021e6c1de8db70332019c1a980512666358c98a8ddc846700042e085bb0b7e08cca1f8a352b6a198c6e342338f360ef4119819900ce0d4c02893331ad24c547154233877a28d4ada86630332066c033888b1ae25324a65420d80020ef46f08dcb1c5e018c313819b24be138c729417f800208a410e8db681d7075401188d1041a03ac13582331aba0bb44688d5d0002351c1de819903360d3c1578d59262a34fc19c817f276a353a19cc00107860edc3cc828903fe0d62176c4211aa108ce01180eb04d608344688481046509ae46883c3077a16fc994929324f60d3c1c7857d0be64d0a119c011004623441de819900e60d3c119819b03aa04440de83b704d64efc2f986fb0e3a58a417683bd033600041e183b705121e641ac810d022a2b240d18b4885db00046e591f91c5d09ae3cc85bf0af23484669875102e638ea119c3b70b760ef40cc834f00e6153c953818d03360abc0ea811101d6008c030820d11a20d9c00083c30f2e1e6411993430fd2167c1c8871d051209ac08a8d6b021a164c62e426b96362d3c3c38b2a84671e5c3cc85f304661c0413584ff0fce2d2a135c7eb0a2a4b82075c1d5041a0ef419c826b11a20ef42a682ed022212040cd8ae101d65562240c47708de54bc7128e2f0a6e190a176c54d04d623446ae8d5105da1086a97846b25ed0bb63cc82ec84d7000411482351a8d08361de819900d208fc1e183bd04190756030802307860ef40ea8dcf04d6352c11f8069041a08fc0498069022e5152135c8d11bf2192c1aa83c3077a09ac9df85f30df64d0c210846f1bda4a4c93d838f1021108611783bd0332123c465859f25ce153c2b695b31bd909ae6fc87791bdd075600081e703aa09440ea8d4b28320d540ea8d4b042e4efc2f986fb04d637b41de859f0ada0662135c46f23f206b460e41d586aa085c32787970f32108424084cf0fd21c746f981d51bde167c2a785851bda018c2338deb0a6e14e46fb8d8f04d618ba2c2c21700d611f42b680511bf2369c6b2959b271907563cb846b08e21de43bf8ded1bd637e46fb81d507164d6a267c5f309fe37bc23584711bda37ac249c06b297112063cb87992ada4d0a210c3b7077a16ec0cd819900ca045c028808d012635940c7800d007a489c6c7818317622b241c781ad02d25ac45e085971bdd0d560008db886730d3c0cc4325845208446ec42a98b7616fca21422b8b8216ec2df8299253907fe0008d4704ea355a086c00103fe04346e241ff84ea09cc6b741cb80020f0c1db8287276a20120bfcd590002351c114862502fe50020c8c7030c5200e413a948282ff50dc4664061877a018495f8198821b09dc6b04061804616ec2df80610cbe1c7cad79373297a150a030c0232b5e0182071c0011b9e36e410a8d4a80c3008c3ce83c3077a1e6403087130cb6606437c406180020f0c011806101c6071c1db87990f2e1e7408682890496083c2df85790f36064438f87e90fd613c41c897510396606c9cb81ff1a2e51ec0bf41ff9bae05cc6a441cb8b7616fc31b93110891064600083c3076e0a242df85791bea356471b8233032211b462d41c78e3e1a420c8c0011b8e09d472440e380c200041e183b7077a36fc6ea8e2f0cae038c0008dbf0f3a0f0c1db87970f32083c1258d511bda00b402a810d1c5218ac13a92e3104e487c0f982e9052638ac38996a2821b18cc38c86cd0d96133c14340e38d2237b4389871904220acc71582891c520a6c13a8be480c36044027c35318f1009e32c80632b45008e0278e47004e008c2c2820f000237342dd85bf1bf608446f186612709009e011820f009e391c0008dcd00c2124c330802680c300440e98e31009e391c011820f0c6e515c72d85851b4600046e6879d0f3616fc71e85790aa20184538861d0cc2378c10a8d5f00824e240ab8db480c338f401181d31c6200046e68623004f378c1088dfa804701840278e4703a638c401387990b7e008c071810d1c7a11b46af824b092e5754348858f0a1215e42c48d36821b009c0e98e31009e391c03080e3000237341e183b70b761e6429c8da31bf6202c6b98287032209cc0c18b8e81c700046e683c3076e1e647118db308ca092c71e95a91bf60a24727827517e9008e030804f1c8e074c7188027000237342df802301c61974468981103fe378c19983530cb24eb42bd8833038e4a64a2b84930c6636cc7279375039604646b940e3804601840278e4703a638c401383bd0b7e396c32a80e3045615e42c08de3038e04346d98d8526e9043603184932836196c6af8e552b52202c6fd8e4f1ae6) (ReplayFast.packedGroup 6 0x6f40478e01301e382423883490c8237f2047c785037a00046e08e390c4e03842448e170692137c01c84e10c7638dc6be8e350c921bf434a80eb11c24a640478dee81d751cc6f740e1802206f43ce879b0c82187433588d680df00d43388003004600041e183b7078201bc070825301d6072c0e9810d044a351c6a98d5b08e2353c3208541063e246c1938d431aae34fc1478222844b00041e185c1076e16ec1e085bf08ee11d46e08e391c2e19042a0831f12360c9c6cb8e35051e587c111c30704f22f9a0e9ce0108ee35320e5cd4908ee375a086c00107820edc39783290ce2094c03783bd021a351c6a9830908d6074c6a888f906b6351419a8c00821b00041e083b70e5e0ca4037847708de3704712802d041a524c086882711f2487c9e58daa81d700d4001800101c21e643cb8023076e0ef41e088d70cfe072c075981e83971504193935a81d71bec00080eb0f0a37bc6e08dd71c2e193c0c8871d046d03ae46b80011c0236ec6f48d4d1ba237f431382230c9e0154af881910526381caf0823681c3000c00080350ce2093c11980e118f25f9403383bd076e107c037822b01d6072c20b87851bdd03ae00083c1076e0c9c1de85bb0f2e16fc6038c0306ba0894075422b876e00041e08003064e0ef420f8035047a08ac601423d86e6072e7008de908e2072c02094a10a1a0aa2070c3bd0006000401a8671049e01bc070800300020edc1e08327180a08ae11580ea8467000cc10802284571e6c2dd87970b7e1d143208544844b4d6c2a2420d9c020c2471c410d87820ef41ae8e011bae043471d41d583aa083461f86ab1889083635886ad196d075665c8c470d5e33120e9cd5d0002351c6a683bd078235241ae810d8426567a01ac10d0069072e20b8dfc821b008c0018c8081d700040758dbb1b920c2c6c540eb9b3e0c241868d9080c300040868db91aca09e46f9404f8e321b3201ac0030046609c0308001006a093c1de803d00d23614046403580c200046e18e031be208941de804f1c3200d40758c05060e03846cc40eb80c200041db83bd07820c9c070d7e50331013e0008dc31c0637c411283b7078203ac070804e81d700046e18309060e390c2a08d98806b00d471383b7077a11942288e32806b01840008dc31c0637c411283b7077a0f040758035060e3664bf28dad10fa107c6ec835b26f503ae0358001076e0f049f58326806b00046e18e031be208943cd83bd0f320f0443e80351bb2380c1de83c11c8a0d74acf40618002370c7018df1044a0edc1e08d5504ae00b407583291c860c24a498c05104e487c030804f10fa286a027cdf10002370c0e58be704ea09cc02740619aaa00046e18e03044a1e743cc8dd900aa4c7c1748e451c8201843318e270d1a1c5c14986f881d703ac0008dc304ae380c6f88225076e0ef40e9841f082e303a075c00104ae0ef41e080eb10fa01841ae40eb8002095c701854d00c23764722833701d5074e6aa8e27143611b4c1740eb8002095c6e18e031be208941e183bd03ce03ac38b8e41056608f2075ce03277e328a030c79b077a1e641e0803591f219a41ad87688007008c030803503a6389c0018d551be2570408b80650002370c0498051011a083c11f8d6d008237641398e1900c657b4413921f05d2138c72040039be200046e1802d044e000c4688e4501d6389c0ea8e33277e17cc37d871d2686044471f841304ea18acbf941d58002370c113802d02224be2075c26b10f9013e6b693b51c7d000e6ec805500f200041288dc3044e0f0c1de811100060acc720829b0ca62fec2ca8e33277e17cc37d934308260baa001c0011bb2370c11384df0e2e389c9df8e3308da000a01ac061004600043cb879903aa03ac0bf803500f20944106804f0e2e1fa427f811115c1013e0bf83c3077a0acc5fd804f181e044493c8ae0841b01e400083c3076e11bc23a820d277e17cc37d87170e3a4d0c1448413045637541ac95dc845705fc23e822b04663782115c64f055e138411542af80aa0444175420d88de11dc0bf800107860ef46e08dd71c4a015408884df056638dc380829b0c8e2ffc13a871d1c69013e1db82bd05962fac60f871d100900d60e9802303aa083424780eb02fe00041e183bd006a0abc23582ed0566013c6ae8de11b9638ec729848100c60a6c2f987010c8e30d40d88830809f008c01a820d03aa03ac157846b05da01843cc804f0ed631e42b78ce509120ce46d8806729710bb63cd87990b7e1c5c9df8e3b24a64c9ca0742af9c5e1e64027876b077a1654b768e24806b008c0ea820d091e03acc0b817f00020f0c1de879905da0abc01a8dbf0c4e0d6421087170e3a0acc7158e290d2a0a6c61c89c70ea21d249f94421a77e1de47124359800236fc3cb827504e638a46b4871d2e5500d63a381d5004616fc235803508420ce60008dc104ea0d6201ac46b0046075407582af091e605c0bf8001067237043b980348673008c0ea80eb055e123c0bf8001277e17cc37d871726860ce420988311b8d123e1db880503961c749df8488890316fc13a835908434efc2f9871d0b3e04342c0806700a10d66c0284888673119c235802303aa03ac157981702fe19dc3b98035277e17cc38b9343082620c472885371c3900d62e083b70b7616fc2448e39008219042a082a9123606346cb84af2c3e))) (q (ReplayFast.packedGroup 6 0x1d861ee86070c321d140de81bb133a49e436f421d80420f8400783dd027a06f40dd87810f0a09443b08a1d136e26340e2812b04391d860de81bb04a220143b087ae8f0b02541b383e107ba0f1c30381bd0c3219c43a28785071e201c3d787c5034626644ba85c90f56164c48891130ff6498a403ca1d0dc626345548a370256174417897968f0b186430383dd0e8a1e123d7c1a312e51e161f0878107ba1ebc402878524f224ea3c2c7c50f0920160d189688f0b06f40dd87848f8b068c3a547af837a06ec50e86e3136e1e160e2899c8f0325ac0d189dc8ee304ac2e8873503c2142c4d9421d837a06ec7fa8ff3043a3fda3b0c1c50d9f06f40dd8aac8c9f49241ee83e10c420f1c327841d24f2181c00780210c3206ec00e80cd125224ec49886cf0ec24c843a286df02563d147fd827320111d8649d8607037a18640dd892f038a1d1436f90972182087484046cf9276181c30c81bb04961d1449781c50dbe4332327c00f003a025432780cd125224ec367892f07021d72367c95d2b8e24543ff85d1126224ec30a86070c3206ec933804f2ea21d7c36f86ce8ebf427488e82731ed5193e04a86150c0e003c01081bb0c9e1d74933804f027a427488e90130c4e09cc7b5811326991d7604a875d0c2a181c0de81bb012e013c84e90e3042244723aec0950c2a181c0de81bf0c32269c4df87450e6a4394890917b0d9a1c3c159918105362692327c1bd0376193c93380970706269a367d14f218a0c1c367464f812a18543038619009e5d443078607001e00840dd813d02ce193c3ae8973093e068c34493ef14391d760ba90268e931f1476e821521a1193e809903106123fe2310d24907c2003c00e80fd019a0f740de8017004206ec3ae875f0f5e3d7484790d702023ecc3b0912d0ee2452432782170c424c8404690070e92118ca1d47718c1e181c007849d2ce2092c40b80948ec3003c00b849101191d7e30a86070ec11d7692483dd07c21d74007801d01fa033430a86070ebe1d8636684f32cc91d7e084810f1e7e138c0de810f1eaa06fc1598f81053627ec0d3896e8ebb003c00e80fd019a181c30c87450e921d7c3ae810f1f0613f438a475f8c2a181c27e86cc8ebb1d2430386190e8a003c00e80fd019a3d748a787150c5202a4052850913051d2630386190e8a003c00e80fd019a185437d86cd0e923d748a78629014a25cc3a5c73513311d2630a86070df61b3430c8745021e0b643148f828e632aa435689dc8e4706fc0e083df07891c56511873515651b8e50e873515511b7e4ae873512751b1620186b68c8306f40dd97a50c811ade1f19248844f089c1088ed68d6b1ad40d781a312f11ad64c681a114a91a9e0b38e828d431a840b4817302ea3a2a350c6a11de6059c74846a182e2059480746998d321a840ac81651fd91a8634c8e9102a23a9234cc16902e60574741467f82e2056482343a787be003c0df81bb003a57acb18427d9226245c420880104fa0e9c20c4667928219960d089288c9706ac0cf89788c93283c52d96c71491191e30a860701960fac36596308c870b5417089e28c8341f44d3462d801e0074a70967701a118ae3cb83ef249118a64e4873513cd189e4e4812b12d5188e4d38735137d18864d180a512d1187617897888c371ad43e883b1077649dc2dc86a08c0b08b495d45f796ce1d4459845c18b8245c43ba917a8b831ddc3be91de8b7f5fc457c8aff0d562c022ddcd791df90f0e12780971345089600083c3100a0a1c38782248027004c00480ce8a9b100c36244898a9a33a424481af199d168e07681968b1f10449b78233094e48ea2c2c40d067115362448ccf09fe06ac59944cf857a4bb225ec0e10f9d123e1f085d71d3a10a40c6448988060f8451e848183364ff4115447d8ec21d740474451ad62003496f4429adea0c7c9a6442788065e52210c4590af50d669b780d789c6035a1a4c7df080a1f3a19cc19b00220662194c5d50f9e03843e842838e6a0df42d1427f84fe0a0c1e2432784360ba218fc09900860042185c19b0762063a176c7412e2659d2175c5d507de063474e95870336066404c801081c3198c93b869901c10abe08a934480631db484d87668023004401842a9802259a2147c0112cb509ae00892d084a70044a3b423d80225e1a11bc0112dbd08ce008935481eb004407a422d80221d7a115c0112c510896008936a8447004435b420d80221b8a0e9c0112b090736008928683970044a85419180224f92086c011264503ae00884bc81c30044214408f80221872012c011004901be3f480c880770104035847f08c258042244035a44e2ce40cf8bb080570044213402380765342001c02300061cc401a80030f3a01bc0de808f11ae19fc01580ea811f023c03781bd006a000c00080e11b82380470b822d01d60d2408688cd1bde500426f8e36821b00046e080391c0208b431392992bda0734106863b1c6a09d46f740e180de00d400180e101d71e6c3cc85bf25aa235a070c0350006000407087851b750386037808f006a000c011879d0f3203846f480eb021a064437d87010cce381a0c8cde91bfa072c38b8e070c921c740c88e04839708a43ce87990cce3244703829d0c924c546bb93871acd04361e183bd252503ae338800104ae21f2070c7850069023e001803500de023c397867e811f) (q (ReplayFast.packedGroup 6 0x24f437c896305961b6c3b4875122a92036b7283948c5b203431584090c5a1b1446b8a55101a18ac4458a0f10d22474206841113e6299c3768a5b09e6236a445d4bf101921a642b88690e5e18b446b880d0c56238444595792a4d222e31686c511ae2954406862b0d46222a470c6c514520bc440695630252236c06589cd07a25cba46dc80d07de178c07e801d119a594a434c80d07de178c07e801d0f76236c35f886891b720342f183ef0f761a8c31686c511ae2954315888b881a104444548d78c5a03f43b848d1a5da21bc1a1c7510685233e1b482f12f5523363609630918b1004391488b94ce27cc52d85e7100521f62de84e50af1213e17082cd13e52046bdb82db05a22732316c1ab0c5a1f943eb8a670fc2296c406862b0c2a183c30c8409081a28a43b489f30df220443a882cd22a9213619083948c5b2034a2d85d50c5a5514a44462d901a0fbc07e884d0c5a18ac427860f0c3229e49bf9501149e1d9c533858d0e9e4512427ca5b059a10344f9484da4c22032418c0a92add205e1fb83f5141120563b3835c9023296c4f986db14cd203632586c58f2e1b12316c7e10c59201eab185d52a8a516a402c74b141d0c96b1895c306491c361ef820f037a18c420096310e461c3419247af8dde201a3c0c7eb26fd1d2e0d0874a8c430294310474b882606f40df8017038206ec4cc83cf070e1e044cf83f70f5e2624a7a872b0b1a1d3c48f87fb0f161e34397874b0ce2192c4b98929280e25bc15e82c312d625a41f2923f296e0944197838d02264a9c0cb47af8f021ebc2098804901355b49bf4807aace4dfa402c64b26fe559c49447c58fb6584a3c0c41103561e023d7c4130d691eae07693d28f03585c4944771835606bc4a847618b1a1d5c3c5475d9e4a41940a9902a8e2b277415e89fa8e2704fc2ad40ef837a06fc20680ee8d6f1e4c12d86db0675193e3eb945a8c87183c30381bd001e005c0dd808d0d120942314c79908224922105c5e30415189e313864312620b5c4ab46279282296c16c89cc878705547fa41a7834e27144f982d71401069e0d389cd0596278a0d3c2bd0582296a08cc1bd0376425cbf0912481a35dc4891409184ea1ea2030c6d70d660a7414d8fac809f100c007801d02321e643cb83b70122013c21287e90006069c030850524f203420d3c1190f2e1e641db8425009e1c743f4404f82320edc2128091009e181c08c87970c2a1f9c00186cd034e13c431341a78c0e18643cb87451c9637cc38a82d90a221b7a048c04f0c0e186408c87970e8a18544f386291cb202443f386cd13c6392c35584f113a902460dd804f0c0e186408c87970e8a18a46e48df7037a377c10889a313ce1e644f68e59000627244ee87e90b92179c34388b524ce242c1c79211284e272a027d20d02320edc20f81a70c1e181c345811907160f0c08c804f0f3227b40de81bf01220b4415d896301de2822027c6190f32183c3b486070d1606f40dd8091009e378c1088dcc809f1e5c30a8607037a06fc0dd8713009e0acc3278dc71b6e372c14d875113e1193e0de82111bc2376c3a882751395024630786070d1606f404880e287870e2c32741a782320edc3cc860f0c320f0c192875d1386069c497841f07161da432789a913761d4416c8df8834f1d7408c86b7034d1d761c892668d6f0c94863864f935218643cc860f0ed2270c3a88e5b0fce52fc40289b6864b06f40dd817f1be236e410b8dce82ff06f40dd817f064a370a1e1c7990c1e06f430c83c313da0e441c589a30ed2272c3a88df902fe391210ec62713ce278c35589d4834f04641db842500061e5c3cc85110fd1046635b86070c3208740d3875d24920f741f08745001e06ec00e864f044e0464066464f8c9e003c00b87610d621ab438a8771011a143427f8a870346260a3b8c49109361522048c00f002e0244289808a8ec326640cf895d022e4d323aec1bf03820f141f0896b0f02067c27f89308c9f003c010813c878706f40dd83c28c83183c303868a8c4f189c55986af1525189e35886ad1519089e113827904ee424a113cf4f04ea3d7a0d3c21d034e089c3134621837a06ec7a98e61042a3d22113c3e107ba18843208607037a18640dd8745044e268c8ad8275219919060de81bb0c52188cb7382751d8a086c84146218c0e003c010861903764c843a286210c5219047fe827520191906320827502ca3b12320c1651dd918860dd915b219a188481c4627834e1092310c2750c4d069e10e81bf03820f141f0841d2e1e18843208969137e268c35886ad136626ec28481a7136d1906b87860f0c0e06f40dd82b7012d188620e83dd037a18640dd8621012e5d440dd81bd044e025cb87860f0c0e1a3c34585130dbd188620e970f07c225a44df89a30d5a26ec9f781a3136d087692483dd0c42193c10e841d2e1e1d74b8783830c2a181c0de81bb0c82269c027907e844f267411390d9042a3ba210ec3e107ba1854303800f0042186409e821d0e8a1d844b989290e96142c369903102ca3cc23b0c3dd043a0f8404a8761071e1dc23c2c14f2de91dc630386190e8a0084007813d002e5bd490b814e8ec30f74303860f0ee21d84347850f0d151d860de81bb0ec22554a7b4771934e26fc4d18771125d1d861ee86070c321d1401083e1001e04f40dd8761134e26fc09587351ff5) (ReplayFast.packedGroup 6 0x106c4a28df70dc606b436f41c1809e0f7cb1881bd03765b72089c295022618b40bf804f1282188c35a4113852a08a4303800f037e005c01086190376044c3e0804f12ce0f7c144974909aa07041c78391027a1d14b89878483830a5408987c1009e0f7c9974113845206f40dd81c1009e259c201872307be4cf4502888b269a1c64089825083830a5411486b50606070400b80210f5e053c2d141c18c1e06f430c81c10dde1024abf838d10290c0e53089790c0e003c0108619141e1d1409e83830e6a04ac80b86f307290a563a58295034205fc4b586cf060603bc4b782bd067a1bbc4ba8373133e106443792112a1e13fc4c6433d8de60c0e19e8664852b0c0c027864b0f820fd414a833d8c5a1d2a14ac295067a24d4b3c86668c970c0c02780fd0dde0cf619e83f7102e03bc4b1433d9282299c1fe830d81de27ca181c229060605fc13483f10c1e181c0de800f00421864391920d07be1e6420f838f26421d1406187691b1e37dc1aa8dcf1bf20c3419e8a0c860720440bf864b06060a544f983fd0dde299a408c17f0e9508be16a80c2845308bc114862d125e188e28a85072c2d08a64b489ab0e9625f411486070c3225241f389a70e8a188c1be839b224108a64d189ab10220af4114892e929308bc4b489ab0e963a7405189bf12fa268c1e5897301de58344d289b304b625224b9c96912e626aa4bec969135608bc0bf874b29e625ce0d5892e92d308bc30a860f009e09a41ef8a271386100c39184250fce030cac589bb0df2269436d8df4845f26dc1178969135606c4076892e92d326dc93c81ad125d08be117934d1355259e0df81bb27aa013a117c1af136d0856ab8822f220e0854793422f845e085c769495b835e256a4aec9cd14c21ac4524495b955227743588a8692af19244aac3a52ac209f24a6c25b054d030606085e101da0c2a01dc03b08fe000a398c73115492526358936d2a4925161f59248927b244448b88591002548a1d2c37d079e48ac96c83a524b515f628e85970af9134e20684d29277527caec45df8bbe1eea49cc74f29ea1634bb2449584aa00fc12740db8082125406d42e7815a09d4173493189c20ad2327d5630c9e14eca8048ff8b921cd447f88b4925b0e0c39a91e10c9124a61f794ae921f1124262c4c5097e4bf2480c00d0012053a478c5f30932167a470d00f02a63bca46dc5e92ed5191e0bf864684ff000413f42ed8bb60bb20f0c5cf03c1235e2368d788f0f0db43c344bd858212f2193c055064d186e3ea861a919b00f4a4e48c58b2e5012175c62b05d508862e982208a5b08fc296486989122eb2427c0011a8d09ee1e8827a900b0dbcbac4771a7fa5982386c3f92c810cee3c9833a8173102405c46c391de5a9a154c3e7055119261e8979a8c630b5cbd4423d881608f2263c379288112f61ec966e884318cca69431b80020c6a1d3c47d0f9d08961f1840504490ca628e8599084108963ec84bd086906a63eb83288187235c061817f90d21c32061c0c311ae06f40df81a9044a0ec41ef83eb29f605fa181c64b01de0a563a58940844b003c0df802103760a1c14a80bf0606089449a81ad09fa27ea181c1bf03760a1c14a80bf060627cc0d58934860758c40de81bf081a1c4415942978ee2213c4a04295ac621b0c0df81bb050e003c00e80cf052a03bc0bf4295801e008414a8225a946100411288c4852b25bc0d189fb0fce4cf20d4c0c311ae191c14a888b03520a5c4b7819f12690a5e32384c6852b191c1ef81a9ab1605fe3a589f28187235c0de81bf03760e9c0bf81a90c1a18c44668a5b12f205ec386888b14c20f1c1f287910ba2201446d828b0146030c52486490d56242c48a910f21921ffc14a8297030a0c0c43348db8e1a29840dd81bf0c1a25e452d86150c0e1a8c36595c7121648442858a550dde1bb453348cd8e1a1d2a318c1bb037e235c0d4860d074e18c435a486987da2332318c8d70a2a06a61d381a9128218c427e884f835a29520d4c3a70c6213f43b8417f874e05fc31888690592213c49481a912a253843a54869874e05fc31887c1109f0fac38e96308f83192c4a04631852618c452d884f128105fe0bf870d0d8a222a386c1bf0382141c269417f82fe1b161d8961682ff06ec0df860d074e183c0de86192c620a1c31488cd0d461c640bf83f108121d2c4bc8a6714c228a43b495c70ea2242c90887c105360a740768faa82ff06f40dd924902fe066c08982510e9626aa1d3c3df2c620e9c2019596874f0f7cb1886a311b61b144458647074e1c34ae3890b2422067c4ab8869058e0ffca8b892e90d3255c434896280c301847f382992221236e0df81c10f3210141e243a7874e25741668ab28e1b24a41d382cd132518c616482cb12ad134e3cb9792898f0a4c0de800f037e06ec31888c507be131c5028003050e4c9423184af09a613ac38681bd0376236c9d58db724d2374a46dcdbf24d23842306c3eb0c19235e02789cd24fe069cb8c81af0a2a1c52445c6150c0e06fc0dd82872bde58c2367c3cb079a25aa283c4110cce1b1428384ff0fe1141e1d885070d8a199c27f86b4845303bc4d24211837a1b3c10890dd042e4532108c21104524422391c723009d141e33386150c0e141a434d5311279199e31686c50cce1b1431689410c56255c30a860f0c3210342048411126a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c9bf8a9e8c0b191c2848ab52aca1812323c0d70c8d190e06b84f10c86192c3278a948c9713c406b864709e2035c34389d70c8652fc50b8735079e0e1c32586ad12ad1a1e32184f101ae199ea7986658356252a325c64309e2035c17082d7129653cc4eb464789fa2a3a321c4f101ae26143778641834a252a316d6bd0d1113ae9b784eb2e9918ae072808913b118a627b80d709e229b2313c08f032d188e00185c28c43112411046198b12123a06bc0d709fa06ac30a421187d64a2c05a818d018a0842303c5d50c0d185627f89588c0f1f842fa4479885610b423c46058356256225ac6a30e5e24a206bc4b5034213dc302897f01ae268493f897105961b6c33b870911d24844a98969d12ee55fc4c540d781ae4dba302c4b508560bac9308411081a028c3038a0b0c0a27bca7981ab12c9181e25a85d5095e181c27f860fab0e558c93083ef0f2e5cecb1a82332ca604649ec860d89564a92303c4b505d61034a798607035624da303d4f305d6102427b86db059610ac2168607145e24fc33b807d0e1211ec43688f28c0f52fc36d82cb06e654c449089250ffa2004384961b0cee0f2450946058d5e0f2ca9588951085149619d883c896b14940d0899b0c0a12d42d0860713d253cc0d5895e8c0f49fc503842b0d5e12dca6e80a915761bbc4af46058a4a06844cd85d7112e228490888450c0a27a435783cb0c0e0c2c93f80ed140e20c44af460793d2028ca95927f140d18162eb83eb251602d40c680c504220834503841108122aeca988a3e896b10ac21784b3096a1abc051928b13d1035e3eb80d68b1f137c8d745078b1a141a2c2c5d707d64a2c2b1c22b031914961e785cd0915111622295828a0f0fdc24744d5885610b422c84ab29d64624222808e891f10c4216874f29ea17a4b88448b885610bc35591fd2a910a5e14b88a50ab51206a9286b11226227425d447d8396268221cc7e72eed0c96215842f064910a64a1802512c9109e1f781a8883710c4216874f0ac50e9e218842d0eb6158a19ec5d10b9a261219cc6ab2b8d0c9635587f6863f292c4a1956512f50c361ee930c808b097c1d982fb051248b4022801c856f1774044854a85531b043ea952685470fe40f482c505450a5e21784310fe901de28e804326c2160404d807700390a562ea87ba8427084c98f428f83220662140c3cb0a4909ae2e494d92a1d094e1ff93532ad607e41df87472efe0aca11ec4a70bc203d411e83bd076e0664008818c847b10e42e1423787c2109a119c3ef2f89087e776821f21b908be3c4891283df0a6402d81ee844b18ec34d8020801f003c112422d801e0e9a115c00f063d08a600786048447003c23e421d801e163a070c00f01c108460078584841b003c19c41a9801e06a20e9c00f0851073600784808397003c24741c1801e0a020bec00f02f9004600780108057003c01541bf801e5dba0dec00f055106ee007826a8323003c129417f801e08f208cc00f046d02e600780b88227003cb4340f5801e08ca077c00f01e903ae007822c81c7003c11540c3801e088a048c00f0419023e00781d28113003c0e6405f801e072a027c00f0321009600780ea8043003c047401d801e009200bc05f275d003e00e81bb002e06fc00781bd0112083c01080ef009e044c0488119011653dc071864107360a5c20487e1051e183c044820f004203bc0dd8091037a003c00b8119011653dcae181bf009e0e6c904874b018504663798112812303bc0278090822703bc0278089041e0e62077c089041e06f40dd80970c1e181c15b80208187003c00e80cd011227344a0897905a21882027c0210112083c307804f07be0c94010841b0e450086077804f04d2030c01040ef8042024604480c3059e0b4415d830d1281008604481bd03765b9c08c821121ba425c107860f0c0e005c010868f277a118c24f848b2266451c89d872700c6196443d92e7281211549d190450a9e4f348ae40898452044c14a8089043a0704377817f01de030c19e85eb0fda030c53086f307b21724533860f0c3206ec3b48a292a1e1d4448e90cf121a02420e0c21d01120a5411481130bd605fc0df81bb0c1a1854303822f03820f9cb0686d322a6256c4ae41c18c0e18643a281c122b508be2f5817f0c0e18643f687f30c52141c1f3874503821c7c93383952afe167c2c99142838306bc0e08a60843b02242f58229022605fc14b41a787fa4872044c229022605fc04481a714aa08741178950843b06fc0dd860d01de13520d3c229022608740bf81bf037618340778515034d141e0de81bb0d0e564a10ec229022605fc27e86470c4d022614a82290226022427e822902260a540bf8647043a1fac377822909ee190a10ec6070c2a1b348a9821d0a16140c321408982fe185430380890c8e1b3439883038fe6454a044c17f037a06ec181868704a2022414b430394aa0e1c30386190606167ca5f957f0e8a1b8c1ca9120860729d42ca9147052e1bbc3f642958452044c0bf81bd037618ac1f7829508120c0ca93880d0e3e093a19ec2bd06790c0e11481130c5610240bf8303154e499a26ac71514a90cf60d789f286071c6c14ac5070c55070639a8a0e82ff181c027817f0c32191c0e083910e8a06fc0dd860d04d2030c14a915b0dbe13f40d686e2852b181c30c8745037e06ec027860d0fce) (ReplayFast.packedGroup 6 0x215c44c83a3075a12cc25a8312867b12bc03b81ad06790bb6ab1850680ef003c283802b01ae2a6c06b80770c1e295a03bc0d705da2aac0d5807712a6501c4fe848b252e277a245c3cf07ee035c15e841910e22434a9280c115110bb606b860514ae06ac240895280ef035c1b8957f1471003e283802b01ae01dc007848b1555082e09c82ed0415003e015850700ee003c2ac858b835e298a2acc1ad0b15003e28385590bc6003c0d6927912c915660d78507085229a226ac5990a8d12062f180ed032e0c2cac380b1011d01de03b84810c1e2942240caa303561bbc4a7407780ee12042e484d512ca06c43078a6889ab55fc520940714160fe493c8a6906e64a5ca5f89ef144a0af439a8996890301dc26a86ef0b9210ac21793a126de15640518099011e031c062894b090224ca2acd36308224ff49b7851d2b12022226ac07703561e642e4842b085a156445a8911112218542c885dd0a3a29142e1859909a9185620885768ab310442ac857787c207322acc55908221e7c06b8a1113221fca2acc42d0ab24e8225dc4110eca5a620a6c7cf0fa61ba43f9407781ae2abc06b80770a3a05344a993a1029205149b7817d2b120c920a6c0d70c2901de3cc80772c0212ea03bc0d7080a0f843cc85dd0a3a52fc9a0945324d6170c50f812901361cd41c1808929de0bbc1788a390eca5a2c0a6836500ee21f22add525057a48a2097c523028a04bca2645078a0e035c0d7898e8a0f035c283898e8ab358542b78577237d12ee06b85c90b9a2a221d4c197052f03a4072801c832b03a4abd402b852e00ac0a0897708125a5a015c2970282065401581af027e51e4515431f8c564a8a015c3e1265a04fc9ed802b00e201940ac842b085a3bf429c8f0c852f06542ac842d086217942ad88a5121a06b40d78643052e0c7c21485c7075229a214bc797046e10b421885e50ab649c448f829712964984ab180b1011210a4074957b0c810a5e93080a32ac60fbc2f1842d086217942ad88a5113210ac21785c709761a8c3dd93310a76385470982968c87183c5318943252e273ca9280c11495190654c945f146511ee3a7847a8c0b0fbc302462b8a4203d2187c30f26dd15662ac81af12f518a62ed800e8ab3104c283c1ad0a0d065606b898f032a2abc06b860f0ab2295a192c08926c5065606b94bf143e0c9451c8195155618661f783a788120732192c5e907f61d6c0a083a706da0bc4937419581ae52fc50f81950f0e28e420486190c8e254a187c0e90c55065606b8a89032a18644a941958b9a035ca5f8a1f07aa17a42158431085a10bc94b89df0d62065452b83f706f6549448589111226245c451832510b22274400855b075a12ec20c815104e60c3a0cac5dd085610c4216842f24d6514c20180a3016212ec044889701d2228c38981948c33035c30786158356295a307c3e10c0b100c0e6458ba4f2257a2acc1ab0dde254a247c1e9068d122e06b8aaf08534e84930956304564dba1d4c6050752123a19ec31f14c50c96218842f0f2617a42da40d781ae13dc19e8a45085229442c5848b12f60c9453494bf0c9e2844531864107061cd41ea8677125a1e3c4e788fd01962434aa48a4a8917035c19e832514d21bbc0cf8942867b0c9419e847d134249e40cf896488fb4b3423cc4e326990cf61928181067a1f7c23e433d8bae17d453c85d728a614e429d94bf085610b419e8a2515761cd470f9191083713649b0433d8bae514c3cc92cd09b64d82192c32508f20cf421496f5039604fc4c5841b24e2247c93f96b512e111e6192842901ae13dc218842d148a29444bd85890bd21d3c2ac88a311f652fc508847907e20bac531873508f70e0c3c5447981ae10a452884f70c32291219ec4290bd2072c4c5432581ae0c9419e84f114950cf623d85e9030205ec27b96f5027e183c20d85d1115249c4449891f067a160c2a68a7d091611e44af448ba80e5ad4503433d89e20cf223dc42901ae122c5284325885205ec2e786150c52174c23d860d0bea2a843f38325153d18a630a860f027e5bd230ac42901ae13dc5228a510b121812307c793086210bc2f488a7083518163c98431085a10bc2f4874f116511ee2c185cf02f610a4b7a813f08f6122e93c819f129d11ee3c985e9052d10a62cb84290396035c31484fd01ae03f42788a4b09ee10a42eb800314ba11ec53192612b0e183c05a808f10ed11ee06b927f13ea175c2e6848b246a11ec1e389cf14223a740c696cf016a04bc047811888f70f54245442981ae10a43028429033e10a4278833d09ee25fc4c284fd132a11ec35186ab2a96266a23dc677085610b421784b31136226444888eb08f60444b814605833e25ea214c4f10c0a185427f80d7129624ac214832512bd1816302861589fa1852320c4fd14b9181606b86050c5313fc4a1460d8baa1f942fa4605a4f213dc4a3957f24fe24fc49b86772a621d442ca83792ec9141e495927912f50cf62e285f501ae0cf43f2897b0b9e292a19ec33d1336173c54a4297886210b414b40d78a0e035c278898509fe1902283c6430c52035c20985070df613c454c83f70c322a143c080d709e2199c06b84f10c862a6431484f70006175c27f83ef07ee1864542860d2ca5141e302879f0a0e035c27f85090cc9192e060894e8c8f066c9fe862a8a0f190c2098ab90fd6)) (q (ReplayFast.packedGroup 6 0x2b4433c90d521a6166434845f987be06b420f836703462b0455e8ac515aa1d44a8781e90c9d047e28184390fca0d2a00dc01b023e17e22c5c4390bc6140c3cb840328a6561c089d33f0225140e066858b0872140c332926109e208ccb1a973b2625199606686650b1706ac2c546658872140c1f680cd085207940d594e10d7219946838d0b190e332c36d953112421ff4384867709ee33c235cc40d05d5140e28180cc8d6b031400e469ba4fe321a343c6c70d720082281c1ad0a05199e6858751199519963328c8705c23262332c2c9059a341a327d6ad123d192e1b9961a843b17843cc821c8c8f2ea45ec46438cf20e043c7443987e2033421c83f1069603340cf81cb17ad0fc606681ab07e108463cd92ac81d7175c108400f81d65852003c00f000d190600787328bfb003c2fe462b801e230a2c8c0d92921141e1f581e487e3141c1f885908c3719dc3c643f1819a067c1a584fd06960fc4278834a87e32f540668bc9269a036430d8bd907e20e7636d839c8c374d3406c92cd0fbe1b5c1ce927d17250e7635582cd25221c1c1d0839d243516d61cc96b28b23141c066858b833e2ed22acc7db2cf5141e93f834b0396033464385070396156462992350a1233ea2acc1cb0bae0fac065818d03ca33ec0948ccb0b9a0de4a5f951b1955141e1a581cb190e03340e58d070a0e314c91a84f119f5141e0e585d707d6032c412818d19f6028c05a80c50b9a1aac10694db0822342a281c1ab1a090d2e0de834b1a0a06ac066427b921a1e44bd392eb0b4e09ea26ac3eb08220732251c3eb0399122e1fc861c888b128c03a84ec887306ac684443189565b8a216d66d2462053a1f8d27f17250d2e0de860f019a067c5e942738b26089e1c188fe80630be401841bd835a0332039d559040a01cc9ed40cd819a2cf41138b1f079206f422281a106f62b3417583f1082210242068b61165e2c3c17884fd16ba0b2c4684227819a2cf40d094bf159906f65af80cd167a11140d08acd0bae089c3cc841127424dbc9fe858515f609cc59787c50ee2240447783f306e22d742de820d037a4f0c58f9241268a1cbc2614273888a033459e81a1159a089c9b793a10b0a2bec20883cf03ca10c41f38b5d070e2c7c16b86ad0c921cd44aa4227819a2cf40d08acd079e2d841fb8387297e2c7c39a8227165e0bc43a88805284e1684a7781690505089e22280cd167a06845668b61070e52fc58f8409033606642c28afb085a1cd40668b3d07ee111415e89970b9a13c45a841e58bae3a740c6804308121dbc14740cd888a0334a6383dd163e1f7c04a8a2715f61174566802516be4b341a48663080a04ac39a934d2dea4ff495883532c96240495384fd24ba07949af82272061033622281cb088a15345668b5f07b61744222834b15f6033458f812b0706490c39a92a91222245417888590ffe2cbcaa88315030a13f457281c3014609e4139838f0ebe4a1489040cd95f62b34201844527fa5bd45b083dd218e48342128b2f120223bc9538ae50fce03345ae876b05a61d4480581831ec10d2e2228acd269a03642018b6108720f7c5ae841f06ce0d2c58f812b24864aa448583ab05e2211c597838f15ca49fc58782c7054d0d2e222840307be4ff4b7a841f06962d8421c8b5d269a431c9068b2f12021dac3a8848b04be5a6c18d82870006140c992448b95ca2cbc5878205058e5f42222cb5b091611140d18b5a896b030c022448b835e2cf222fd24f2a1d11761f094c683530fb40d4445b82565542222c60f159910c63ed95690a121f445878b510e220af43589152846f100c3cb82370466066a217c7d52c1510b693f8b0e88571f7c93e41dd83ba47cc49d431382725222176c5eb2e81035e43e92a4801f003c0d180d705da295c0d0800e85db49e406b800f033e254a11ec6e10c3506c60eb94d4801f08f406b800f03620bb2112c7f3019106c611e80d7001e165453b81b1155e263c2ee87990a3a170c11283130016027c03b4225847a035c0d893a1155d06c611e80d7131e003c2c1842d085606c43cb85e328b6549c469873b143e0e0c2c68595153629dc28e86050b86089422d94eb22da052c1ca41b1847a035c00781b105db163454d41b1847a035c215898f001e160c217860f14ae16541c38a770c1e14742ee94bf036255fc1768545072a4d6c8c3442b81ae08f44c7842b1556003c2c1858d0b2a2a6c19e8a76885f08f406b800f0b061d1c3a892b9029628e2215c7bd047a035c4c7879f0c1e1fb2038c187026e01dc11580e300e253aa0cec5552325031e047819c816f02dc063801c875b18d431989288747117c2bd433d8362558a189c5dd0292023c0448444847b164c007420b8bba20920d8c51d026204dc03b9589011e007422e94ea80ef14742ee819703360c2c04783bd280500ae079823c801f00ac283800f00ee06c4307820a85db177428e84d48417082c0d794bf142255fc1358a2a8417179c1058a850bba06b44a791c90b4a276a105c20b035a253a105d26d05d906c6015820b154201dc007850706262a143cb81b1046e29420d8c1b10c950c4e2f387932ac604a409c831314310bb60d78a508417141c10586050416156403b420b80ee162c03b81af05da04a400780770bce1e4c283833d1496082c50883138706171c2158431085e17b445b88b90b6a) (q (ReplayFast.packedGroup 6 0x19e452f968125e100c6331803081ef06bc22281bd0aee030e0d68b4481232bd42d28b42808b011410886bd01860244b52404584be10241f5922d140a02d410083c5056203dc022486d87d60e9a2bbc1ad0aee049c22281bd0a0621b443ed4bf163121b63a785870f0e089c5948619168515de22296fd037b11140de8576901f1e5c2f195870226558a2bbc4030aee1a6a1a0c37506811a6e0d681a315a906f630781bc899f1d6ca8c448981e606420dec445037a161c2f385c70bda22dc90896b524fe205a0dec127037911162e381270a02203c24492792afa342c68985870bda22e445e88990ffa03b493f85a3191a4a5c62c86af0b4a133c68a86d724c2558c05193d9088a12e2244c80f0a02171c09385e724f21bcc244869b0b0e17b445b92110dda517c436469b8d361bb436d89210ffa133c94b8c52891312246838787297e32ba429c74f10a521b693f8c7690871d3c113480f824e49e4abe81a3177a049c0d18bb5101e20c693f8b90901f161c2e3880f2d6902c693080b12ac6065404444b3a97e32a2129c1a3035a2b2a093d27f024d04d61c7825280330e2400c4127824e04d442144598e6a544a0d3d1e1116904d60d381271062183c40b81a3035a164c3148007157e4d3420281990b8e2b4c3589525122622743fe96eb0fb62b44160813510ce5c0c2d2870b0dae2af456485ab0ce21f4c0438459096615bc21d84a090cf0b1ca8a48458346183c5e841a7834e049c421c831034606b43078aca834f210c093860f034d117e03f8eb2834f117c09381a3035a4d3406c9279000e2b4455f8ad50db6096c16085e7034d210e09388310c1e205e0d181ad1581117e0938397024e55fc40b81a3035a49e43078ad5158a2afc22f8ad2906349e40934817824e49e400348158d5e2f82408c375091d1e1626d97a08b331d0c09d9720867b0cf405380a916f50cf6adb8ac0857f166419e41c1857e03f40e046b587d61ad23b0c3d30f091d561f2951089270b044a64237a4f208da186c3ff06190a3e204828e88ff11fc249435780ca0d5a38bc25f1fc5036e11f80da86870fe41a1427d879609f2374ca052c751ace1bc87608b970fb436087ba88bf117ca9245b98b965bf214fc29f075d156e1b88232899f1abc2dc4127835e049a21bc08f03310ea61e584ce84670f3c2ad413587b20b04948412f825e04d405d80b1052e189a09ac12f026a0ea404782970465049eabf8127086e068c2b985cb8dde2ef209ac3e7026a06222dcc2c10e0d10de09384370b96171c6808481176510de0d184370ae703b42b4d6170b460eec0a2814902fa553c1924437974a164c21b4127824e06b45948b3b0b26171c21b8359168910de2f3843685ef561c03b42bf857e322c16c8c30857f0b3415f8c568467066c1dd85b90615070617095bf05aa30da093c12709f207042f580070fe608ccb7e41c1824e17ac27c879c824f070409385eb27421acc3f641c1832e049e0e085eb028a15cc07a86e905ee049c3f6861700821d542b489bc8dd315cc0c981c10e460e5438f84dd0fea052400385eb0fda0534919856f102115ce0a481c10bd615cc17b81270fda023430b803f07d2066c1dc95d28ae707042f580070dd21fb438b857309da5b0c40a45738bd615cc26c97b32df9205625596fd07de594a374c3950e46052400386e9082248cc3e9856f0e3e204611887b50b2644620e0c5eb2af206642f587f30f3a03cc0e096fc8f3b4dbc3f84231849e095401f808c8403097c100421f8ea22c1a10dc65f0af1086610c912521d2086c77d4219843e08c410c44a98f3a12a2406c3df2ef51fde94d962d05111ace26e87f4846b08d410d910880c3018435944b59f920a6c7d342fd8c760cba101c65908ad080610083c505fa080c25a47f58f2e176c952468bad7a1a2a3aac51d12c11a2e34586cb8c665d6a349c6030d251ad69a086b48c7f1474ace808d00ce01aca75428d851a18fc365424d84aa1d5412647db8332051407a47c1aec60a323d7c5ff28e11e6e8d4828a840b49ecaac94fd040a5574a0a4789a28e3c940838fde8df31be4a73421984323b6a31fc28d0c7e0a1a3c2c2f102565cba3c0c2c3162d1dbe17082c905b62ffa3b4c2c9172d1d5631c868889a7097c269474d808250a23a5c3cf079a2b4a399c38725a51cc621487f28e5b0fac0c64723870e1c8a393c1cf24111c8e1bc838319491c6e35582cd0e0d1c5638796368e270de4603436585ea0d92386c0b50e191c468b38efb08d245b2386c0c5011d16e62dc80a083a303140e8828a8d6b02d435a470980d61cb2371d45b12521b043f846df811a4b7c97f40ef881a066c0cc814501dd1b4e3148ad28d9f1d44386434183d20d02135c26b15891b36b57911e8ccb5af4ae145f9aa1e1d441b794b4862301c40c64007800e0c441f5843181f2038a188d62700ed07ae09796cf023203d40a4808f021a10c2096cb0505862b6a003d27f2afe17e4b7e83df08060664906841f027e0d9c0d6820f04d2098c0d18ac1124e2b1456183f90b260bc43328ad51b0218a45688ad30f2222d439a83d511fe242c48894ef0eaa1d3442d88590ff604b41a083110f1e07ac33a88d5104e001c315825d10cd19963a893372a1d17e6b7e957f269a100caac8199027e17e46c081ad03462b0455e8ac515a207a42c982c7157a) (ReplayFast.packedGroup 6 0x514c0e9818e908752fc3b2c1ad15a90bb63b282ec906f0e44a4f4803ac0213bc00147d58f3258023e3c6ef09751d96b3a871d11a512ee27a813882470af409143658822513cb4584bb0eca052c1b2838d00b11e2e3f697388ec70bc41fc979f28f90dae39a878b11f623f4451890d06d509ee13d88708eab3bdc0b290128d9b012c22440e1a4f2038234bcecf02ca3ffa140c0bd2c79038607088d305020384bea86ef0fe113a6274869719360b0c61544e9991234341638c1281c349e407043d7801204f2070d27f0a020f5c65686f319123434666836d05020fb41ca86ef0fe234443a886db230e460c2ed80e087af0f5c3e3876287af14043e3837b07921bccb2687550faa0b2c976886f2422216c2ed81a10d9a0bc4a9884c707ae2f4c208936f2742147498384e9027e5d0c3e943d7850253a41eb47d583422e52245d531058e122a3e3d4e9050118ae31588f50e711d8e0d08b9e85031404140444187a211041d446cd83422eaa167c2cf057a2ff21ebc1a117bd06ee3ea81ba85030a041eb92791a1914963a8852487af49e41eb46bb906e1ce2292c6cd2245120640287c287af49fc1408c89090232b43798ccd0dde344462a87631a0a04bc35d8c55176e0f5c36d825b0582149439847639a22322436d87c7123a20fca5f84f5176e1cc467e4481a4fe0a043798ccd05e20db462a83d10dde34441fd8c890db65e0c68284810d7713d467e448198aa096c16087930d5e120462a8bb70d7605ec819473187ae555a37ac3890d6f19e449c46458b1a1bd2140c2810c8a13d4695428189ea0a0432281a11795186e2c4861a850319141f782812c1a3192140c3ef2c1a10a416b83cb0c8a34bc1fb86f319ba0dc4140886f280e1adc64a46d986e21b62322c4130de65cd43228ce90e621fc469d875110861d52398c7630c8b104c37997350c8a313439887f118de1d444018843a8b61204ab1876b109a461a398c6450852200a322c4130de65cd41e586af05ae1bbc676841910ea1ff432281a12e0613ec5e046458dde104c3f884af0de6549ca2d86452ee2516c20997350902558c29d884d230e45dc2c68730900706845c4476388521d560d08bda89670f2c2594731ae8a338a37ac74f296a5ad2372c1c518190da61e7836904f655ca36cc3f726a1017e02f811a8da71b6c16591568d9f0bbc3b1429f853e4342363c37d2c351a5e16e82cb17f9039e13080e684bb129436c86a504ba1a5a35dcc5501562eda331d34d0ba613dc2e3c4dd00064a922ddc36f29e116e627192cc89171b6c24545a58a3a165c2e988c110fe03c407780892ce60c922c8d6cb2a490e861ed85e92a850d0e1a1886e854f0dcca98892510022484425891f10be1d44b0d83a1073e0a9c2c883448aef19dc38244cfaac209f203bc19700ee1b0a259d52b2b8a0ea2080c5cd0d560e7408094da89172484425891f10be1b3a222c9b10e6203220bec17d031d11062d6886e886b200c2d094da88670fb436386350f750f1637a866d12610efebb489b50b75035e3cc968b0eca035a17ec79b077e0bf211ed4f9003906eea9386bb047a0fbc0dd43419092217c40842538122094c1a081af035a2cea1a0c60f06810d1eac688c684a71bbc09cc091016204e40d78d028273024442280b18122049c0588253068e06bc0d18cfb19922ecc3c39563027232a21a3c09104a602c40d781a30c322eca129c0b10122181412942298712214a058c091024e06bc0d181ad016233ec5d98b3b0de633243c384b2816306b404881270162094c1149279165a1e1ca5f8b1c816306b404880b124f22d5a058c0b10122094c0d6927924fe179c586950d123a243421f886d15f102c604880b1035a49e45aa4253a4f2094a113d45f0282133a058c091044e02c40d783971a0502c61138341297e049c04881af068e06b42208b3b195202c43c38cc8868f0e5c67d4227835e02441a38d310122089c1e28cba844f049c0488d290b0e0d0411381ad0eae2d640728ce0868f0d041a383c5a97e0d021a3c091068e0f143078ca8878b161c0d680910f0e0f14072884319bd10b62c38842878b161c4218b56868f049c2c5927919f50d060d780910346094c93c8bb2845349e421c41bb84521b940dd40e5832a4eec07280e3064a02241d980bb02fa06449f041cd82821d5c30e404588120fac12f804483830dc41a341bd85960b245b440bf838256f2027c3eb017e013a091c2cb171502460d7809081ef05042454091835a03dc2f58123037a024421483408123048c0de80f7024e07342f2858701221bbc07b43418dde52a20dec60f0682161c2f2812701ee06f40d1927915a6169455f4341824e49e406641cd8dde03320dec41127fa4e849b7879907c610d4aa9869f0865048e09180f709aa068c3de85b8824703dc0938341024652fc0918d81080a1e6493c80cd0b2617949b793a127fa23bc480842d029e00440de83910ea9048e1ef8405039a36041ef840503461e642e39279019a2b0c56885e50b0e4e849fe85ed029e22e4091890d078a5b1c56987d926710d068638340837b068c2e3881715a22af40de85ec868303dc1ef8405039a03dc6c081a30b8e049c93c80cd15862b442f285870bda22e448696c70da5013e9d0936f1202013c0c4421187f20d020dec389037908061c18b18837b22ec3fd88bd0ffa)))) (q (q (ReplayFast.packedGroup 6 0x22de0038b649167001c64a48a9800e2e5244fc007192d225e0038c9a912b001c6444893800e34aa43fc00717b5215e0038ce890a7001c6914831800e34423e3c0071a751f060038d3c8ebf001c5b34717800e327a376c00718dd1b9e0038d248dcb001c68c46c9800e2d2234dc007196918160038c8e8bf3001c62e45eb800e13fc65f45e78d26495a2f2c0fb0e2d172600384ff1a1d16b60cd9589041903e607c80ed01e603d4071832507d658d21c2c58527410dd61c283751651164616382c31681161e04f853e888b0ec4a524345800e0bc49d085e5027e1d1c463978b06890c3e18784448a7b001c5ca8bab17be2f742dd8b9e8a1b1d7c13a82771e95124e2eb86e684fb0df416b86490d5a0e940c1827c888b3ba40828fb4887f44843be9158885b001c62a8d0f19fa48d464443d1800e59621b7c00718aa5dd4656431f863e0d2e0039656868f001c62a9723167d0c7e0038b3f15fa0af4588430f8222042473f42a7800e2c845888b6516ce53c459842a58e321f020dec1bd16290896003822484d71ab413e95611129094e0038c0d185a16446114237868e15120d7c2cb054d06b6b6587a68347065c0cc83b12ca1063e1b785ac8273001c22241278e9e08da060c0070181030e00396d881831b9462640b98a7a3f12048c0070549007e00394e105523442003c1af0346001c05c80c124fe49e400f88970d360c7c0d6879f012255fc2168438818302e441880b92dfa143400380b910a62e6400f8bbd0bce17245dc94d92a1902e693f860f01820d2c21f80b904a6032c05f80070b9206b45a089c115e902e600f80c281232b0c00f826b15a9001e0d68006808b178c2e580450632134a003c5eb000e024405c8007024e17ac00380910a1a2b1a048c091003e063a048c6050122049e39482528123558c09483ef2b0e227c2f3801f012203bc2c581390b0e032c35f971515ea1cbc58c874f07060f44091c47b11f623f490888572a421f0a048c3ef113e024418780cd024e55fc35f812316510c3e44f86c90121001e2f5830f000e02e656992791775001e2f5830f0f8e49e493f8ad11582024437686db1242212c05c8ac50f0e0334003934d01b217e205ccad115821bb4490884b003e04e420180b903362afc06c84928f8f17ac18787c7158d0c3e00f818f061e18160608b42861f1814187484d8f0e2cca187c89f2e2a2c6442680cd2afe0c3a426c89f2e2a2c64364c7870c322ca22f5c1ad003e213436485eb109b007c56a860f16891b2668a88a917c517ae00f889f10fd164e1f1825f2ef61b22187c01f0bd62d0c59487f128b6048e2c98122831f063c09c427387da5e0200fc84d0dde09cc00f96fc84e710a4187801f0bd609cc3a38892861f06b40d181af04a6007c5dd830f1685224e208814c803f49fc3149279035a22cc2e48091112e094cb7581a326de03640c7889304e6007c48587470872211cb1b80072afe1b5c2fc48b38346183c56948a9a4da094a1b0c66106c121d63cb85db10ed191e43a8646914f4dc4836818a91431d3c3ab8cd0913f559412940c18182094a286c50d04a522761e795068c9f1d6c32744bb8b1a12ea176c7bd05d911061be8440844f17a411343a58e6a0e922a2c3c90a8917f61fc85fc8d8f0f2436341db8e86076a44dc09118e9225e180809081cf02cc0734895879224f2246c48d121d1d1628f8744912722d456148919006145a2e0c5c10009222e445963f04ee5fd2445d0b51aea44fa2a2c3f32f69111e22385448e2b5eec47645e58e2a5852131c4390a06047ca9d401f84c61794561801f15a521fe93c8bbc90eb1d3c3ab8bae8bf32b4455f8ac1158a0b041fc936884d709ac56941238e5e17e2058c1230161193e327945e90a70c04426d27f01211a3ebe1868e90931edc38e87ba83b704ec0ed9688877f5da41df89b511ae26b2422cf231d4a155c7864843881a5c6a340c2d517e108d6b6b82352f5e4532045c0690115008634086850041205eb4f88170dfe1c048ea4817a3ba1c0c8eb47d58e8e54fa3b2d19f0aae41420b5c16b1d49199e3cc93f08bdb0f742f645fd84b60aeca9445ed87225be2058cb7b05ae2e5a048c1af016217b4048927918e502462fe9279012117f693c85fc8123024464245fd8a66068c5c845ed816217b40d68b048bdb52fc40b443f835a2c22114c60b2ea902c611486ef016108a60589279045206bc65985ed195e1bb448e890d0272199c658843f1876032c2fe4667845206bc09c80b12aca17f60d18b988bdb04e428680b08bc3029c0528c3e843b507c2fe40b184520c7c0588229035e06b458c825307c2232410e40b184520c7c11481af0bc206b4593818f016117860d68b18831f0f840c7431f834606b4561422984521bbc18f4211875608421bbc75706ee123cb92878c8abb0ddca8144bb82821d5c2ae431f84525c5486384bb04a64dbc9d0879912020c7a25dc7d504a50bb63a78666846f1d5c59b42298976068c17682290bc208dc3b245e184520bb412987290bce17b40d68ad10b261bb4491889f0bc117b611482ed046f094c065823685db0bb4114d71504520d2e27982528453210c2f587e92f3a0d2c0038a0308725ad448f87fb035a2b441148abc8697094c2f585ed10060d2a2f6d6b5123a24340d68ad115a610fc55f45e18bda06b4131418f8bc2) (q (ReplayFast.packedGroup 6 0x181e93c80768b8f171c0d580768c0b14742eb9307082217e626e819a8b8f13fc4494423a432236a1b5c1e100ed0aae705876283c313fc2a7841310fe038449987f3297e03944b181cb10d20e5439a82aa80ef25940f08b6906d618345a0860503c22da403b83ed08462dac1b58965297e4984ab181e5039601c45998787019901de4b281e116d20dac3068b4100ee1024175860480ef01dc278896480ef25940f08b6906d618345a086050baa0fbcac392612ca201da211c36b12ca0784a808b6886d725940f08b690b2e15345a080cd03422b441f794bf085207940e5884d16d507860f08b410f3e25942fc842303960df439a937f019a0dac599839505571d5c8c382ab23090dae2fc896526fe033421181cb03c22d041be84090b8e06645b5813f06d518160d08ad088470784a5f842315a117e60f0879f0fd6171e9d081e116820e1c9b789650bf22b442c28aff24fe2c4c11985c68bf30784211c1a1168107864b296f50c1e04fc56885d10bf2072c09583830e6a07843ef94ff16d62ccc1b5957f019907862fc81cb0e6a0e0c3078ad1025617440f094ff166507862fc81cb0e6a0e0c3078ad10256100c4b296f52afe03342c6954116d60d241a9842307be2bfc0f085c68bf3431c599849316d625943078ad106f21d442fc80cd0c0a485c397953f0b2a13dc5a546058bf20334b7a8145269a04ec07a45f992ca0de42498b6b07f60ccc2e983dd0c1e2b441ed85d12dea4d34036854f035a5de449c814f0e5e0bbc08e81250656151c1c8859d25ad171e2788b548aef0e0c1b5449392ca0f74a6343e787ce3a74249936f04564e821f4c3e9121e0b2c4b4455b927a1bb44a78787125514ce4a282cb12cd14264a281a112c113a616581a111510fa616082d711290bb617688a11a150da627f836924fe18121b4c0e110a61bcc4aa83f907d223243078941059613a42fc825b0d5a0da434d85330ab61b92274c0e110a60fa4464860f12820f3c16586f312aa0fe48e480cb0b8a1b9435583712a090fa693c81a1128102c633b86791835027626e8770804b027446b83e901622e043068b8d07aa5bd409f8025171e0e0c39a836b170e55fc5bf83fb0ea2187440287c329ae21721b5c5e90e9e16341b540b18aee14245c5809d06f60f240128b8f07ee501c5bd80b1035e1cac2744509804a2e3c1fb83e9013a235c3038509171a2e142e688b512164844a7a8b87035655fc55f8b7f280e16ec5bd451987f606ba274cb7f2afe2e1a1f4c8d70be6160c04e8025171e235c2748b8b26fe16745c38b83070619dc1f4893907ee2e02274c8d709d2145455f44e983562e042c183e991ae5bd409f809d004a2e3c9bf8b870a9a0e0c2f4874f06d62e3204ed27f013a171c5c6409d96f614640128b8f0a162e041fb8b7d11ae1e5c1f487e1171606bc5bf84092b9e13a404e819a8b8f142c28c802511ae1e7cab6451991ae146427f8abe8a33142c5be88d70b8e14645c685d507d21edc93b873f17162e040128b8f11ae13c493f93b90da62dea28cc5c7171600945c788d709e249fc28c8b848b8f13f446b451982022dea285cb7d0a16431c5bf450b91ae2df42858025171e2e1c2f4934d2dea01b41fd945f123e217c93887fb0ba60ccc1ee84bb098e1acc0a7851905de1cbc099832f065620dc2a5450b91ae4d3428585598ba6171a285c4f711ad009646b84f711ae1bc43ef8411004a0d9c21183dd07062df2012cb8311ae1bc42ca850b157e1454012450b9706235c37883490e8e4b3436b87df0ab22e2c33b878d12061ff428596b68de32e04377857783562afa2acc4110ab2235a285c2cd24fa2dea012cb8b170619dc46b8025171a4b3436b87df0a162e1436885cd0d5615dc8fa88eb0d22243437888b516f926360cf860f11751a9e00185c309ba4d3223dc58d08f505de06f92dd0d4d05ae4c6816b02ee05bc741498d9d3e411c0b68fea93172e143568bce902b2e2c40a8bcc931316fcaa5895d125a1abc4b249878cee4eaa3d1d1e10f4526164b7893b0f0e1d7a191c58d06451d563aa817102ce3a524c1c0cb29512606178812b2ef925fea5f94a892670e1c1c189351266257c4bed4bf259124ce37989768bd7225c35588b2811708fc04544e98f2e0fa4ae7869d2ce9072e49984e91742072c65785eb03562c8a274c19f1646068493c8cae800f001c27442cf800e0b3a070c00701c101be003806e8bef001c2fb497b800e26c2064c007019125e60038d2c92ef001cb9a4975800e5a424b9c0072c8d25c6003964c92df001c598496b800e2c424b4c0071869259e0038c9c92cb001c5b14963800e34e24b0c00717b9257e0038b3e92bb001c5a9495b800e31f24acc0071755255e0038ca692ab001c66a4953800e33324a8c00719d5253e0038c68929b001c5e9494b800e34124a4c0071a65251e0038d34928b001c6874943800e33f24a0c00719e524fe0038d0c927b001c621493b800e2c8249bc007197924d60038cac9267001c65f4931800e3302497c007198524b60038afc9257001c6264927800e31b2491c00718c9243e0038c5491ff001c63548f5800e309a479c00717f923b60038bee91d3001c60948d7800e2e2246ac007176d23460038bde9193001c5e048c7800e2f2a461c007173d23060038ace917b001c61648bb800e2dd245cc00715cd) (ReplayFast.packedGroup 6 0x4a92038c137026203d42ee80710615021605e851d0bba02141f787f5095602840718103026e022404780c7074655e429d8848820702f4ab1808481c702f404283ef0861028604287f5095602f405080fd13720322042c0bd0bba147430780a1044a13e431184d9017a183c28e85dd0142089427c8623095612a426e80850fda10440a682232c12031cbb68137088d021605e860f010a14742ee80a1044a13e431184dd289e0e5426d84ab1266153cb09916d23063f04328805d08ae223ca0f812f04525dc42bc8581230e14dc0a480e30e2201447b68103224904be8c180fd230a03b403e8efb0126083ca0890e900d2090c15b95ad0e4103b634d873510a5038e373875112a902f6abf80ed03a204bc07196eb01da200c05e92830f3e0214149853c81c7200c07688c701c6063c1b682f1025e02f4050887f0d565b1c485891310b61ff40d888d124fe22a41fc82cd0e365c0c36b88c903c6099c19441b190fe5b1c48987fd0362074693f88a883631b6c38d418f840a028208dc89b059224d2076c19f0141029e05380a9004902f605080bd01c655fc13d80ed01f6046c097d2c90141046e05080c90fb2100c0cf82050422075c0cc887f07f21d4409f9531266a1872076c0bd01424d349b7897a81cf1b6c29240e3814202140cf88c2817b02840cf80bd11aa0e5c4b040bd8356028605e9279014203b42808007034215a443f40bd817a021449d88b701c6257c0738077100625744f08917100249fc363896a81cf039c042893b01c6257c05e88b7034223041bd83d50b9a22d4485891710b6200493f957f12d60a9c4b7823325da10449b78345125a02cc0e887da81c702f445b860f1182021449d812b2afe25bc178836d255102f6070812f02361f8c03b87d90ebe0f8c042893b017a2304401895d01c607ac17883fb0b9e1e4c09583d302f6063ca98881f107a215448e81850e6226041d780a3125a070c12c8286825f038405e946e82370384042893b017a230409583d307c60244394895d0b9e5d9c2ed892d0f6e02ac3978185104621643b0955112de1cdc45c40e3aafe25ba05ec3ef017a052407182f6817b0384307895f08521d7c042893b07920decb12896b2afe02f44b786e3031e1cbc42a88fb2dd205a44674085823604bc0d880e1082202144be81a1101e23020d8c12f0c52046a097c12f0602076c30781b104f649fc1088803033e142c91a88c68363046c0ed92790c1e06c40978493118222dc49688bf12262104073873103d749fc4b541db836204bc08d8365010a58844be86ef12de22dc496896b06e208cc07341b182365bac280897e825f046c09781b12dd625fa0d8c1b102360d942079233082207ac14081db04220814906898d03d20b140cf807b10fe3b1c33c83570d1643520edc11b050207ac0d880f3025e0d94207923307ca10444b7896b00ee483421b8425117207a4163867921aa5afc332880303b653b2140c1eb025e52a213dc19f12c106c69b7811a828b068443f411b823604be93c80fd014204bc00381a10a0221fa08dc30112fe100c307811b269a49fcabf819901b204fc0eb820504220514906898d033e142c3a881b0828b25fc307811b24fe0844abf8205080648340a2898c8423067c4544205833e25620a2c11b12fe55fc93f8403241a08149a687db033204fc06c860f03ae100c0a241d7833e23420a2c38903d20b141ee8751091e218442582a304b20be40eb90db2d565ca208dc97f08061d7c9a6927f2afe066406c87db12d625bc09f811b116e4834b0c81448237183c4608403023506c61a085fc828b22e4245807682370f6c4b7875f241a22e42fb881110ba218442f890d109654dc09d92230bfa1a8c39781b11259039e401895c817b257c4b5896f0ebe24b4220893a816725cc4af896b058622e2042c0850143257c0038501127d021696486ef12be10a49b784110fb649fc09c84f32c4e10b2003c4f5000d017e1fa825b04f60ea2003c00724f2038437d927f07d225e436880e10605001e93f853324f213d43779297000e017c37880a080bf001c27a8533252e4a0c93c927f0de2250c49a88d506720f5409589150ffe0614b0b85a3014603b407383b10776023c08d8287088a0214bae4007800e039c07696170b460eec0a28149011e5aac02f4007a4f214cc93f84f50dde4a5c0508007016602f42d1819112e213a40d085730e25028644a89431062252c1d088d4800f4a5c93c86fb0dde13d493f85a307ca03843f7813f052e0a04050814305fa073c0038f63201a060c10888d485fb0f9417e828a85030f9414081d705fb0bf4143429787ca038408e80a100121eaa050c2970142046c033801c8e274a0c1e795050d56068446346f183420f3c94188a9118e230c16583f50d560deca82457386e22562299d27f01c21b9493c80e10df614cc3de87ef12ce1b6c8ab939b01da4eec37885730a111bc64a887bd128e5a0c3ad915c845f08bcae34059a51e01643e946e58dde1f02256c58d06ed10ce1c38712842f085cb83433b8baa10ca130c59d253508464ba850904c206841e7887f115223444ac92ed0db621bc42d821106750a8615088f2851b0cbc17a8398842f05a40b98e871d26085c742426191d2068445d40a184c202cc05084ad05191b4ea5f887e8b8f171c67f86070b8e33fc307819f1799))) (q (ReplayFast.packedGroup 6 0x5249b793a12b1225ac04780bb064904f644f80a9112a06844548735027a03940d5896a827b256c4b882f10d665c942634135826a02a693c80a8826b04d445481a1112904d605487350f3e0c04307889506fa1bcc3f6871712b60e543a897a2815325ac0cf88a90c1e06ac44a40878c1e003a03cc5eb12cd012608f801f0df6032200dc0a90ebd003ea54800188060124000924d1259000602488c1000224ec00d80790ba222d439a890b1222484442c87fb012a1f743af811b284e25bc00780a912d6046c09a814b08f6033203cc049003654b445b4049800224ec00d84031182586445b85d1116a1cd4485891124222164024892d1b021d7c05481ea809301243b0896e80930e3c007c45b1171000600d8403010e000437596230fba17b44b586e1001e48cc45c896f03d2437415d892d009208b4066858d02820ddc8218671123208d2024c6bd03b21d0ca6a400f87ba0bd41c59709001d0006863813d07ba4c74460801b0df6007c3af811b12de509c48e890d2b8e1a8c1ed85d10f4e1cbc48f87fb10be24941fd813d0f26021c1ee817b0002012419794d5019a0bbc1e0892d0a3a21aca92826f04e209b44ae84c31e9100061c888c12b8e1a8c1ed85d10f4e1cbc043840300020c6c03c8265125a527ca92895d2e025cda09ec75f12d602a448f885f24160d9c1c5839112de22e40f49695053d021e043920a81535ad414f4091810a1daa043c0870ebe046c094801b0df623041c58391063a25bc2fb801f11720fec3e185d107b62474410890d030a571c05186a30eb224b4054827904ee1414364809308bd021eb75801a80f35a6c18b833080931acc36784c6803749fc4b580490036013c9d0813f00f20e2c1c8896f117219e4256829e80f3482c024c8c10036013c49d83d302560e0c02488b70ba2490c39a891129fe206c42c87fb274225bc18a813f0296070c066858d0c861e3c0bc88b90ce201e41c782568093006c3ec8090803707ac46081e712de431c49d838302560f4c3af811b0f26013c201817b05260ff436d950d123a247c48687fb248622dc3cb83e30bb60954abf80cd0e9e11ec30d86b712721cbc36488b90ce21eec1c782ab003601240438256803704f436a82fb105e0d7c12c869d2bc20ebc00d830504fe427a155d015247a406212ac1e712de431c04841e7853e1d7c08d83fb0ea21f0c48f87fb10be0ccc027854f0ed6153c3af83fb0ea20ccc4c28379098e5a54359814107ba1adc49c82ef03ce1cbc45c86710722095482595ff06550aa62eb93c3031a52cc032935684f725640f488a883f70f3c1ec890e82934e84036936e81a322ec16288a8818303044ab404592b21d44468401f809e09ec0a4801f01c252a4070895f12de0fcc1b885e3085e1d7c08d80450bee0344a8e872f124a172c400892d07961062022c0e112be0114397842f01c225bc1f983710bee0384217875f01a2046e2f4829e81a30384a9e858d0b2a033415f86c8808b03841f785e328b624a42e586bf0e1e560418f401f829209ec02782f7008a046c15581ab0bc625dc2e582a90d820fbc4a9801f0ea20be412f840d068e5d2c1ca81fb01a10be600f85e30b961cbc4bb80e1112a19141a242ab81c2013c0d582ab12fe24d2155c30112a60db4217890f01c20e54155889501f63eba155c95310621d44180839506da1e4c04285030ed60504155411b84f64b22022c14904f6013c964804505f20d2c0708347023659e41b282d5068220c21b2c0850ab50d1e070897e823724d416a893c808b0d1c08d80452ac5046e36080e10166046c39383bb101d0d1e07081ab12a6007c1a0c78706890bde0a4827b05ed0ca602d921f018d0bde06c936f010a0bdc96442f992a60b5449542f781c2140c0d5883112a652fc3c38934857b0f441a3414984f6251415e814881d303a4b4942bd84f61b944a88085128e1e1c49894bf0a1109ee02782bd0fc609ea15ed53b04f7183c13d9279116d0a7e04280cc847b183c01241458c1e230a027c329009e225c14f940700ed013e1a082f910ae0d9449f823d010a0bdc17c804f028908f649f82f910ae0d0447f836d075221bc4238871127e0be442b834111fe0af41cb841107920fcc1b682f1060208f4afb9368847b0a4c91983951bce08f21cbc2f910ae0d041b2c7c70f0e02144a44345810a140a1a0c1cb065224fc0d086d286530a7c30343038f3e01ba17cc6f305ef0a7c03b409f813e4d8214fc19f035621fc307893e847b379414f419187c65a12044c78712a5020e04180870112064411e42b792be177496442a784961a42151c00325450a5e0ac8e9485034d849c142678c06184a114c22927b9088e2ea80e083c71434b8f41d183a2078c5f98c2483c71ab43558bec83a3171c5f886b1185d05260d588b6815302a44ae80ab118102a605480a5118d04be27f80e08207040c31040c78ca65042005c08509e2031c1d8812f00160524b6184ff032e074427e84f729ce13b42048411080604c49e485e7006a17d43f5959d02060efc3a0804b072a1a820edcb0903422b020e8ce9d0e1a594a0d8c1512035063e0b281591fe1053674d81511d5d0526063819329d604c62cb8084825f04bc27684ab0c4d04be0638085032603d429185970af5040e110804b242d031e063808501c713dc00140c7810a066c26e80a18ba6) (q (ReplayFast.packedGroup 6 0x921a0c3890d2209dc03f8ef483c30d040f0439d8aee2c121cbd495004908f6095823c828b067c0a2437ba0e6054481d437787f61bd21bac6af06d5094e12988f486e3001c00f436b831e1c2a1b4c007009d0d961ed83d9004907ce0f98839111a0c5a1afc5f32f210d061a0896d23d102c6058827718510d2e0c78076806300c43e843478b9a22721a2d14b228a0af489c43418aa615448384331a25644dc14f913c865744a415e912684b31d948c441578656055c56f82591611055e0ab82cd17f10cae60a815700ed0c7e13394568103118c040431d88c619f218dc46308a90c5e2318452806b11cc01a431588ea00d2182c47100690c062ca803485f710f401a42f98b1200d217bc46f00690b3e2368034857b11ac01a42ab88d200d2151c46700690a7e23280348507113401a427f88ee00d213bc67b0069063e33b8034829b063c0a641398d46262207cc60f027100ae01580f884e304dc2d6426d841e0dd20fbc65903ed09ae07e82bc84b30b142c8413d893a04f2063c05b018d095e24184ea84ab13fc00342338b922d0a0a5c14b2d8108b602584490a5e0a8a0fbc0632b4207da111c6370d99084600a83d6817702ec44d4205859e25a416188ec8403072c4838c5683d7047c281955b0871079e24e82a683c3473c8dd905b0afe155428182ad0871075e3b48bb880fb01f401a41c7a22a04247dc41bb83ce07aa0bbc387040105ae1c38b3a82af0b6c16f82c5191505560ab815502ed058e0b281691e3d055e0b588e102ae0584745415582aa058c0af8e90835f127c153401b81c2006a0a5c2230baa006a09ec24b038d048e03584d90142118208dc127019903be39a88c28187030c3c540d9871210ca03fc07f0069022649a894b011220c2043c79f010d02f61df8034810f1bec30c801e80371e7c007801b003e1bec04381392591021e3cf801f0df6032430787d9040a075c93f821109165a844c6401b8036561c86394a8803710240cd84890331003e00d94bf001d017e2b085a90abd006e02f80bd116e003c00d85cd0196257200dc05f017a22dc49d8735001e589c2ee808712be5a344859211104a1ad40a4875f00360fdca7a896b01de140a05ec05f010e003c4af893b079202f44b780d90ebe1b8c2fb811b0e5e048a06cc429001d02f602f808712be24ec007837b2afe033406c87bd07ee1b8c39780718bd21d3c2c6953c80bf49fc4968087063e021c4af893b06f625ac038804f00be22dc007808712be24ec1bd83a910de484402780bd01b310a43af40bd8236543202fc6ad00bd01c637d808712be24ec007837b12d60ea4437921100e2007c45b81bb003501c6043895f12760dec4b5823309e6257201ac0bd00e2036401a412387f61202076c3830b1a1d3c2f4812281b303f407680bd1282145411640bd817a01c40a5819f24f21b2205ed279017a036423e81e081b301c40a5854d033e2d3405e84392dea04fc12b80d912164844a2f90c702790366038814b033e15345a684fd00ee0ce42788b46817b01c433180bc80e3183c076894109e203b403880d90c1e13f467a407180e20366076860f128101c630780ed19de01c406c8cf68303147482040d981da060407686fb045a040491a8cf9189e0e149b7407187de3a7405180ed01b21f943eb8cf919de01c437d86b9190610d4116407181b206bc3f280ed19de1abc62794f30d4624a439787d719f20fbc2eb818d0d720bac2048c8325de19140388502835f183c0768cef0d5633da06cc4ff01da201c1ac80d907623a74051860f19de33e467b8b390d5610d40c0d27f1905036630784ff100e0d640768cef19f233dc59c819b01b203ec1ce8c8280e3165c03840ed81da06bc12a87c5030109560d7841304aa00d421480ed07ce06ac58d87351699060612a841304b2140c0d7936f01da00d41c28c5f07ce0e1c214818103560dac58d8b4d15ee09ac324425984aa06bc07684130c0a00d212ac6ef035f09c407681af280e1ae41368254835f03b427f81af04ab09545a741af81da0fdc13683ef09fa079409e81ab161606bc03b40ed84b20384379813d01da1bbc37342718342052a136c0ed027a1024abf8413297e03942818199027e06ac5a682578aee2c6a076c0ed082600d407694bf04ad03b6076826d280e06840a594f304de324c2208c6084df0f243a8837307ee1cd440294270b420a0c0b494fe81db1d441b983330f7a104c3f681a1029652fc1ca80ed2f4509b60d0814b297e0da428a81ca84af096412b81ab163509660d586c884af1ef420987871012140a0f0c6e703c2052c0cf84ff169d078637381811a4209543078b4f19f20da428a81e084ab06ac3078cf8846b0fbc0f2422d99ea0da459c41eb9586029c5ce41e78bc257420ecd1292c92222c619913e82f739740ac8f4081bf037c0ad8176829723240bd8bc50296153401a417b82f62ec4464934d03b216e45e341d982f62ec420188c903ce2e6c0ec8bbf03d60f7421290c7241a1f9c09e8b7117860fec35b41eb87ba0d9c20f41e783ce2f1c0bd8bb12dea04fc0ec8577177d079e0bd8bb108fa23220ecc17b176223240c2c559269905ee2098035029723241b48515178504f609e895506d2145466b413d965604f4663860f033e2e9a09ec1ab165504d600394a8817702a444a81a1115204d409e851d0356) (ReplayFast.packedGroup 6 0x169c1d782ef065e04ec0894045800225641bc840311a200044ac8045241a230c17880852ebe2532022c001008a49e4007927f117601cc068827b0122436a077c2a31de101be042894c80371d5c07b97250d65000600d88bb0002234400e80e1280e55fc4b090c7115225344618381028d007600790c71186000400d88bb06fe0074077814501f62584042894d11a201bc0a39289115103ee00d88bb001e431c00e80ef028a02144a6800111a25d9c02786f5269a0ff407d88a8828b003c9a580d30289051e39a864481df22ec16f80d1047e4a24027401d801e006c45d801d05be13cc027401d803622ec007807b010a253486388c3000223443a7801d004a071400b81df2936099c775401d89e6006c45d800f218e230c1bf8085129a0004468804f00de19e449c859307fa22a2000c01b117649e400790c71186007404296eb129a013c00086790fb225841ea9237118e13bc2cf86910635007645d82df01a21bac027401b810a25341c7801b115203ecb1281f9241e52ac7f1814702860ae415a87471186099400e88d10dae12542f486710f7e247c2c683832f75006e1c783ff2f72006c181924d010a25342c69279001e5bac02782cd0fb225843cc8025246a231c25392a3223214a49b0912111b203ba181c383218e230a00dc8d1010a25342f49279001e0e3c18e804f059a1b6ca86891f12421fec3fe830312c2006c1f188c308f61cbc2ed97730f750c0e93c8303001d0c7693c800f07fe1f8c4b0924d004a48d427988c686370be40c7913c862f44cc89d82ab1dd90bb6003800e8003183c064800085b712fc29f42d19f263e441558e6c858b3b8c155912884d70cc419582a3060a44d211ec3b127a10516007814500f63984ba7975729363d0c54b823c834b003c0d594a9056e209206dc199027e15da059c09901fa49fc4b987b50a0e06ac0cf81a48133026427b80fd016603ec07e80b304d6097c421409987320bb416d807d01b20b1408482d11ce60c5c06d8105013203f420680eb0332033c480822b0b2e1a8218bc4fd05db0b6c07e80b304d64a2428b42db81fa13c44c1826a85a304440878e62858b03f404942a19e5a0c14785429185223dec7bc829f1ee50a461488f7105463dda148c2bd060a3dba11fc02505a222ea0d9c2d905c2243a0d2cb6f058a2e4209ec13d057a0a7c8d2413da3b20a8c8cf411d8222043c732411797720b345c8410581fa1dbc0ab40db81b60b6c16f82d118ad036e06d82d905c22fa206dc6811829022e17681a50c8d01e615a80c9001e454c03084f500f101260d98653018e1a54419941f0c82525a00bc0331d66005c0b9908a8067005c84580db093a4234a3680db002e422c0248511023a3fd401e808b20ea00cc082820f119a045a019c11d1fea036c24e908d002e422c019877f0ef2425c8499095268e0c8484883510dfa423a08ec01702d2422a019c017211600cc0b48ff48067036c242908900660ccc0248511093a4234326803d011641d4031831b111e507c33c93ac8093036c024851306d1012606d849d211a124484384852112193400b908b001e0124107823f20ea018c3bc9095020a1bec06483170efe20ec4449093066649d49a3887921223fd437e832106a2423a082c0db090a4224031849d211a124484386250c9a005c845831d2be6232c7fa921f25ce4eb418d83330282153caff903c8093036c24e908d002e422c0248779212a0d4c08b404981b612148448105010a012208bc15d2079012600783f10091041600b908b0a9e154c0828033802e422c2a8855300664252082c9192079036e00b908b01b6422415e908d053e421c24b84f3002e422c06d9089057a423484b8105027a4212082c0172116036c84482bd211a0a7c843863724ae1df484a40db81b6423400b908b212e04f40ba908481b7005c8458355060a421c9679468812f4ac41a994610a8500ce1a9903c802f005c24d8eb30066042c082816502b23d241d48f988067005c27d83c1001d005e08b908d06aa005c75982f7062a4224843852709b214c200bc117211a025c842801720ea036c29690871fea0a8c844829102a240f200bc117211a047400b903d0ada15bc84490950546421c29b87732125005e00b90870a7205447fa4017823a045c84682a32112508c035909500a23d242cb9097006618940c78277009e005c38e8833211e49d4acc424f871e1fc208ec3c10b3d025e08e8117211a025c84482a3210e14e41e7409786ce045c26f909102b640f494a84e1078a19b47cc809720ea093c150411d82b6059c81e8ff509fe185a08bc3bf1d660f440d790850786127c0ad8167207a3fd408e8617022e165ca1e43d187860efc759849f0a2a4dd4842815b02ce40f430b8ff487870efc75983c3035e14049ba43cf82ce3fd21e1d08502ce3fd41e1815b20790f0e1df8eb3093e14ec849976d0eee42521dfc3bf2112126415590870a7205947fa43c18be6425a1dfc3bf1d664de40ac903c877f197c2439423212a0f0427e83be878352f415390930eee42121dfc3bf0e3e425a1dfc65f2b4a423c2708f9926f240f42439097077e13d400783c103ce01ac84293d707850f060828eb2877f145c07084df12f21fa4b0e859f0ad61f4a1d4cff5045640f21d1c6730ea61e3212ac25503562be212ac92304aa14542e343a18342))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1416780c90c061a0c31986370c72002c01b8053041e015c2f990a5022200b413a804d015a209c90f95e30171015e00586330c6a1a0c342804f00ae01e407083e307da06cc007405780161a0c02786ff0d0a0b3c06480030c0618cc31b8639006e014c1208367041e1fcc3f4839100ae429c0ff84e327ee3e7414c80a880af013c37f86370c6a19c40168275015a209c90f868d2bc60b3402b800f027604543658927127a1e840d3413b9f8a12d40b284db26c23e2a064c037049618dc78591950c6618dc01b91ab006e18e431b90ab0c061a1434186330c6e18e4005803700a6083c01680ad104e487c19395e31f9a138c8d740579f96138c8d640538482092c10790ef1d9641e401680ad104e4b9c87a824121d6092c76582cf21da015c2f9804f0dfe43c40ff90f30caa115c2a788f0806f09043428037055604ec029824f21f1014e09d8685006e0aac00586390c66083c06480530be64734193883325320a4a064c13b019220cc94c82c50be6014e029813a858b00dc34282ab001618e4319820f052742c411d91ca819304ec34280370556002c31986350d06083c14982c501920b46197800e858b138c16291d309b617bc27f84f10f660b447e88e290b8607bc2b383332c950b467e985ff0c06041c0f785bf06662814aba876c858b195c4848fd2852704ec127c5f300a507fe99987c9049d04ee3428037055600d40058241049618e43198603041e04ec87b90ad0476209c90f8327237246fc2718fcf03de1e541998657266646f201bc00b0482092c31c86330c06083c01b8eb91d9a3c44162823a80a71a0c34282e6806f090412586830d0a0a7c01b80531d9e0b9c12582410be63b6a01bc0370016092c31c86330d061a1441381ff1d7e3aec149884f009e167c37f8535254a136c76041ff8016092c31986830d0a187c10795ed0476532c13481ff1e3a399c16882e78b3e0cbc44842d1808613fc2604053841e1a14125800b053e00dc90f86590f2a018c174805305a239f46ac84dd26c10b4627184db1a824d82029c8dd1cf100de0058241049618e431986350d0a083c168803700a60c0c78a8ed71e6202b405788f7104e39fc90f82e909c63cda168ce8f1d0e3a1474a8063007202b405788271cd6487c17484e31d2d014e029800b0482092c31c86330c06083c75c8ecd1e2218bc162c827243e237c07b8f1309c639dc0f787950666195c78b93331e3103de37f86950536194c36e4053806e002c120824b0c72187c1078053088621ec442921f0ff218bc75880630cb21e541748e6f09c63b02029c685053e09041258683041e12bc1978517058a18bc07b8827243e4b9c0298ecf1d4a4eb40a0820280a709041258053001618dc3198685041e17cc05d82751db65fec9d682e90406050475584e305a10b1612586391d760a4e2f98ec481ef12bc3418685065e145c14f800b0482092c31c8633041e18bc413921f25ce0a4c09d8ecf04ea018c17488dd01ed0a4e120824b0c6e18d434186010bfe083c2f785f3058a152c2908edb0d1a4eb414983331202592cb0a80f50df10b162a78edb0407018c101402f8dfe0b9a005c24b0c6e1a1401784e109c60a24162800b0b3d0cc63f980e1075a52a2162c6850c6e092c01784e1051217cc18b4289860207661629134805f4d34017407981c2177c28b402f8482092c31b86330d061a14017879d01920c5c00784df025e01e2017c24b0c6e1a1401785f3062e4de40cb402f8c72005c120824b0c6e18cc31a86850c3e083c180914321a644fc7719129005e0aac89a818b9f62012426f914080271a0c34284af0026145a07bce791d9e3aecbfd8f0c8027174c270824109be1a14341832f05f612bc31c86370c6618d430f820f0316004c19882b50c7218dc31986cb017e0c040ec8f5a80271a14001832f095e092c31993790026034c20d80bb096203da009c6cb2902004c981418b89b2137c2708003051252049819361031606341f5973a85130ad41a880bf07d60a241dd84a286a3005c1808fb12286434c8a08049227d0cc6009822126050cbe27f82ef800e0bba195ce7b006a3f5a09dc13b1e220a7c78e43218602069a18ec3010b9a069e39a81a6860742bc1558ec285df1a0c27f804e84ab095462842c783422b2a146c28d07350a5eb3a874122f909ee0ac906684cb466c8c782cf1e09096e3d6917c83bf077c12d82bd05ee3c7212dcf1104fe46da11fcf17062a464a0efcf2723aa0b3c8e041c59e6a472c15591aa838705ec78e8f03060a3c9a0bdc17b233209fc8d1417b862a00d48ea4145828a3c4478e829f1e05051609d9199059e463209dc035055646da07dc3730ea2481a07bc17b02ca054472f40d1902a0094357898a817702ec0b281511d5102ee14b8fee806300c43e740918be605a478d40738176259a037c18f05f21e3200dc6f32951000600d8001026a0116280804e803752a4000c07311860114314896124fe22a400089590e6a006c0374073808a101493f88a9000225641ee920d27be22ec027827b058e19e40399233000e4dbc86a800f2d7e01ec36583572da501ce02283dd27be013c202920d117649fc454862912c20094356807311d6219a039c045080a0f749ef804f0c5225841b280250d5a49fc454825b0f221e64000895907f220fc48684bd0f4a1ea40e1872f0b8a) (ReplayFast.packedGroup 6 0x1702019c6330c6a1a0c34280330be61fa43f883e300f100ce31986350d06012406884ff09e200dc0a583ad052a0cec3f280d3006606ec09181d5017e3d7c3c18f5a824713c401984ff0376034c31b86350d061a140918f7f1eea00d4734412389fe13c40dd80d30f06048c05f8f5a8247071c09141d58486048a08cc22104cd00ce34186350c72002c27f86370d0a17fc019824d023202fc0e3c1f90e45046600b830922863ba401a912e80671a0c31a8639001604641d883b30d0a090c30b835b0d26048c05f8033061210fc8a14123876a0ec40914119876a0ec43508243023202fc091c1d5056504663e68032806f1a0c3f580d109e217c40248685001618e431b86330c6a15240e381230602150c29085490442000c08c8009007a4c0c01b817106123aea08cc119269a064c08941c78d0a000c00586390c6a59ac2cc81128323598c18640d18c6618d434180d0809318cc31a8683009203463f481910fe10126024800b0c7218cc34181c70fd613340e3868309e213fc09c819f0c1e03420e3c4f109fe002c31c86370c6618d43418685075a0a54306833b01a6071c0f181ff047a3da401a8e62847b12c413c825483ff426401a8eb483c73bbc0b99160838f0ed41d884f109fe090c0f18255038e445437f80bf22ca0756271823c838f12c41208f59056202fa091c7eb099a0752024c1230d06013c2f98683009e012427f807680931a0c342800b0c7218dc31a820f03fe090c02784f10b8e071c25882fb0482093c30f8033002644848688faf09be012488f424f82123e947de8f9b053e08ec7dd882709be237c07b8fbe848313840118f67053e3da20e3c1c7222a008c0878f6483ff07fc03e8eee83ff01f4779829f1de2138473981091db9048e341800b0c7218cc31a81ff0d0a1a0c31a86370c72090402784ff00ee048c1628309002e093c16681111d760a7c75c42cd89c21e0c22742c5806e1384187424f802e044475b41238d0618dc31c824102460c2400b81e10f0642920f0c683009e13c42e384b10d0a13fc03b863902121e0c7a680231f3d048e341804f0d0a18d431b8639048213fc03b8123002e42e48548109053e3e8427090ae82471a0c34286350c6e090409181752339048e02784f10b8e12c4183804f09fe01dc31a81230c2e1f347a2810900463e32091c04f09fe18dc31a85ff0c06048c110811f0ece0782091c04f0006048a120c5f3009d07fe0e5814b2cd648343f541a7a2da43a485080af1f810386070868c8277459c0b88f0a822b045479d4135855605c48b6404d9e7600d48d84037809a00da08ad1b105564742070c039105102b67799161055645a204bc097059e00d48ca40979e320a7c785404d809a3c1c14f8f1480a70aac8df404d859e00d48c84037a33a46ec1558f208027445488b829f2231002e005804d0212025c02680370016090431984df00260a7414c910a802700dc270824109be0ad402983670c6a1a0c3428671015a12bc19780130a2e0e441568b05063a2c52056c0ad09e213fc58640ad801e13d445940978d0a014c05680350016083c070823b105a220c415885104ea00e404b804d021200dc120824b0d06187c26f84ff00ee1bfc76a8299022a110a056c0530016083c070823b1056214413a80ad012e0134084803709c2090426f84ff09e20ad49a78b0d022b0b8c209801281c302b404b800b009a04240298037049618e43418685022a137c27f80e1216d0456084803509be13fc76080e18dfe01da064c41b029902b601b9379015313840cb40978016013408482d080af137c8f3404d80a6015c01b84e1049618cc342804d06564de40ac8f94809b014c02b8685006a00dc2708241009a3ea49bc81591f1d013602980570d0a00d404b803709c2002c31c85ff09be065cbe6856d1f3e3f6413a804c80af014c01b84e10016090412586390c66083c02b409780a600dc270800b0482092c31c8633041e044402bce711cde39ec11d882711be137c07b8e7c80a7002c02b811100ae00dc270800b048218e431b863300a63e747e38fa704ea013426f8fc880a7015c01b86370c66014c0b9919926f20564829405380ae014c01b800b048218e431b86830d0a17fc1078097015200b40568159104e487c06488f92f9a15b48cf90ed0cae1e52064d03f20a21e5447886570ad64152054d0a50be60bb4027409782e6015e01b84e10016090412586390c6e18cc1078eb71d963c0c73a827500b60424c1984df1e09014e12586371e16002c0888053006e002c12086390c6e43d48558275009a163a029c6370c6646aa01bc09700ae18dc01b824b1dfa180c34286830c6618e40058053231a083c851802d015a209c90f8327231e03241258efd000605cc8c485f311e2013c3c28134812f015c31b803704963bf430186850d0618cc31c800b00a6463410790a3005a02b4413921f064e463c064838f2666464c32b89090995015e31a8637019202a42f985f10442015c01b824b1dfe3c1c30185ff0eea3c2404b93a10ecd02a600586330c6e092c01b80571e0618e475b86351e0e032430186850d06014c02786ff1e0a07fc78480a90eea3bfa054c24b1e0e1964001820f09c6136c73a879510664a6431793611d19015e06480370c6e18cc3418685059e015c8cc85f30152224447840a98d0603242f9836880af)) (q (ReplayFast.packedGroup 6 0x53cc1f581e50c1e03ac0178207251602d406285d7031a08341dd83b9005a143c1cc8ec904321a3c15240498f0e52fc09640378a1e01fa017c3eb03ca081c30794f301b200bc04c803382ae0b7403b402fa9e64a2c1f585d7031a00b406281e5005e3b243a496a92ec100be3078398805b0d5c46681968027174c04689010b2e18fa005c0130016025401986850006004c31c86370c6618d4107802d235647fc86480392926209c90f802f1fca138427181c5239647ec1219153299a443a017d1ab041e454c01781c52396090c88786590f2900be10784df09b247ec063910f04864ca479a803500c2478a016c0330026002c31c86370c6618d434186850bfe083c016802f006e012400b80d122760c5c413805d0486487c97390dd042601e48ae4049806e00bc3418013006624cc27f84f10c6618d43d985ff0d0a18dc31c800b005a012408a81351d8a0c2420b8109163210842df4049806e00bc3418013006624cc27f84f10c6618d43d985ff0d0a18dc31c800b005a083c121804905320134858868d082e042441a97f12b71013602d823b015e209c90f81ef04260ccc8e982212c9501263d9908322260c2420b81090b7e241c58c4037805e1a0c0098033126613c42ff86850c6a18cc31b8639001600b4107804d0092171c25880b9104e487c46f803709c6013c12180231eae03dc7c4404f8d0a004c2ff86830c6a18cc31b8639001600cc016893309e200bc02680490b8e12c410780b9104e487c01b804f04ea045418480ac809f42c47a882ab009d02e6149823b05563e8c7a8804f80463b12024c685002617fc34186350c6618dc31c800b006600b449984f1005e013410786ff009220cc94c823b1f46138c865404d8c7218dc00b8fb7062e008c365823d1ec501260178683002600cc49984f10bfe1a1431a86330c6e18e4005802d0dfe00dc27180492196008c365823d1f1100de00986390d0a083c7e98fa3055608ec740882704864b9c7d68063042601e47f4402f8d06004c01989330bfe1a1431a86330c6e18e4005802d0c3e083c8d8913321560c2413a81c9005e209c37f921f235e00dc2718fcc806f4654899820f0f6613fc110843905061e5487a8243027500be01980130c6e18d48d8863921560c24899800b0c661a0c056402d841e138426f803704864ca40268f0b226642ac7e691af020e00b414e802e809b136426f8003009a013c37f8f39006a479c030c5651265013e7768035228e4a540af9044809b136402784ff00ee15943c48783009900de10782b500c202e401b908321ba444c888830904ea1bfc61b8907039500de07081130ca6031c01b81f111f20cdc7f44113a2ae480c7f3877703de481419a88f920dd038641988352532238c068823b01ee432a068c0172fb6456a05cd0f522663f348d780f711ce031a03cc5ff0c064eb49d48202809347341558f38806f194c06394c31f2d00ce34286830006004c00586390c6e18cc8b3917f224a4284107823b104e237c01982431df60aac01a916d22ee137c26c93292306159437f804e806743a407b918309be138c0d34013802617cc34283010d0a18d431986370c72002c00980370092090c30f820f0066005c89f91432252434c01c9493104e487c9738079226a13840c540798bfe180c03193ad0406084c199854f0eda4512019c6850d0618d431986370c72002c0198013006e012412184ff0be21f7c001861f041e04640898079233a42948cc90ed061209d420b86590392080441386ff243e1e5405c40798d0618d43198639001600cc00987df09fe00dc34286370092000c2f882430232044c107807901a2477487e90b523be0a6c0704113822646da08cc4e109be136440c82b9017e15c4b0e87d2822742b48dd841704ea0c2410086ff23721f243bb91bc81a31a1434186350c6618dc31c800b0066004c01b8049048613fc3ef820f00f2034408990b9216e1bfc0f0411380c617fc301823b104e487c97382e9275a084c1018333274e4792068d10120f643fc18482750dfe02b620b820080f31f2427186f7017e09a403c80ad2ff644043bb9102815b3f743bb8fda80f342e43bb90ba8093090c107804922e242648b0911921be08ec41388df01ee45cc26f84e322d202bc7de404989fe0be4110811e806f004c2f886850006002c31b85ff006e01e47798eef053e3bc4024815d1d3d01e60b980ad0cfe012694f97cc806f004c27f80330fbe1a1400586370d0600dc024873302ee0bd410440498d0a1a0c31b800b0066004c01b86a10be21f7c001936f2742064c1c281130b3206ac0cf8383173100de3ef830104ae13fc93f80bf03b1004e177800f001618e431986350d061a1428b8013248e133411240138d060bbc34285170bb21a0c17786850a2e129c0078037009e00cc00586370c6618d426b80490fe624cc0d983ad2f96200c31b93030025012625384d7000615240218405022500de01b92790d061a1402485d90a2d012634186850a2e00cc33380490ace167a024c033006e101423c87d2806f1a0c198403381a200dc31a86330066002c2f9804907c25dec03c40498be600dc31980330d0a000c00586390c6a01240c88078809313fc2f986350c6600cc3428637009101e634985c080931524108822127ae4c0c0a240378066002c31b86330c6a1a0c3f885f30232) (q (ReplayFast.packedGroup 6 0x1a22036c6910016495a026c3db006255244859211009a01cc3dc80cc809b00c41ed95491216484437d87bd0dae1b6c0368073019a046c3b5945f009a4a045834073801e13dc0c2800e80db1b6cabf806c80e30e0c190406d819a431cb7a927f027e0e72018c071165a55fc066806d163a003c0188b3b2dea04fc2a68b570c1e2b2c1c187350aee16340398b5880e301b458e836d05e200c459d860f159604ac007854d25522d5a036c00f00622cec1ee806d298e2d62036c0311676003c8638b2d07ba15345ab860f159617441ed934d2dea01b403885d30a9e06b40a7872f0a4204ccb79854704c2152a018c089163a00c4204808e806300c45ab800f05d60b1a018c4130132140c0448b1d00622d640438b2d0812036a04cc089163a55fc047c087165902260d094bf1595021e0188b59001e068456587870bae033428e8597010e0ec41888e9c810f175c251819b04e259749e140318342003c56587c527420f9c03b936f0b0a2c7457c808700620b1a043c4110826003c1fa8b0d2ad205ac0438427058d021e03b82d7001e5fc45ab827d0c920e942678aca806310a43188b56805b1d3c576402580f22bd401680cd001e00c458181a10c0a0092018c07915ea00c401680cd2afe2bcc0d08025001e52fc2d28af115de09bc28c8b010fc201da018c02d0062033203cc00f005a01c633180cc80634dfc007402d805a2bd403c8af107ba153c0078071080a1f7c966934d0d3e00c2041c62d00161a42038cb0300e201dc0168af5080601e4578920d218e2b5c1bb8af280e313f4007402d874200b4a5f8af0805b00b4580800f074201c403d823515e500b61e4802c80f70fcc0e6407187420f2442f891f2a3e2c0c2148b01005b01e457a837d001e1cd4038807b160616349d087c5082204fc03b819b27fa020c5798143010e23f4482890d10025524b0d8af915de02dc0164087801e1e3c27b818e81070fcc3ab86b32e4a187203dc07907422bd2038c73500f22bd41be83f700e101e600780790a9a2c0203cc3830b1a01e4007807b160611741a487d5004901ee1ea83830b1a03b4aa0839680f3003c3978735055a2c02039c7d5069101865ab8ad301562c02009c0670025016e8bc9167054645b202cd13b054644ca01bd29b017900be30b8196803b446489e82a71dc5006e00d9279003a003a00dd27f006e006ca5f8059085e01cc072800f005e251402d8943246a21b4487405b89e60162017c01b01ca00ba02cc01b01ca016201bc05b001e00dc00ec60f033e007201bc03700b6003c0d58830806f016c00792c900b6003c4bd808700f200dc18094bf126a016c3f689450e6a55fc281859f0e9e47b411491ea806f00dca5f893500c2016c03d87ed128a1cd404480831e76021411497310a05022602d8061126603cc204944f0a06051c44a81f927cd01ee02d800f010e25ea01bd4bf00b6003c4bd808700b624d44a280370e6a0214281857702a603b203cc05b005d018602d800f002e4b2202dd27901ca006a02cc0f9001d013e9c7800b2895013609c86d1000901262e9859d0a72149c29b832c80570c4c0074017802e13c4a5f802a806f0f241ea8944805b03c4192402b809200ac00b85d7114e183c026805d005a1f14214936f08221b441cd801900b249fc3da8036805b00ac307802d24fe1ed2016c02b002e013c02d85d72ca2061c026860f073600b2027c02b002e017402685d70c1e4d5c18581e52e7658d41c9814f0b2e013a02ec5d70345016e02d80170bae17d49e181371d3a0edc1d885d706164f0c04f820c80b7005c9e18e9d0762016c2eb830b24c20124026860f0be6583c02e84e10179017627b801680b714bc138404f809e44640b98edc809f05c40ba8ee2809b013403388cd2d924f0a026c197033201941d896cc809313fc00b40378e92074488e402d805a05c40b38e88805b3b740b29000802f00dc362802d005600dc00b85dd268205f200bd60d24fe08140a4819501d20dc430781fb297e1c941c980170dda22f4ac7892e802f005c06086d90ab6094cac78936806f00b4017c1ab001d00b6015860f24fe52fc474890f112a0aec1b780170bba229a015c60f07d600ac94b800f034a06ac06280b5005a00bc307936f27420adc2b1402f810a0a3c044402d8c1e25fa015d4f307d60794015860f006e09b4017928b016a03142eb818d041a104401683991dba05cc03f91190b361dac08d9122806f00ac017807b25160fac2eb818d29e6183c01681e50732036476e402b805e4a2c05a80c507d6175c0c6820d0822183c06580eb005606ac6088bf9183200dc60b810109fa305201bc3eb03ca183c6038c1901d62fe4a708c1507320364073402ba9e60fac0f28add251602d406285d7031a08342088aed00920334047802b032d00be94580b5018a0fac2eb818d041a1044065860f01d60794a798099005e2b745718adf15b22bb4165807729c22bac2e685bb006d01263c38037a97e2b6a017c3eb03ca183c04c928b016a03142eb818d041a104407594f3006e00bc59482c3160d00de3c08b44805f53cc1f581e50c1e026413680eb005e162c0a0864f03d20124584402fa9e60fac0f2860f013209b494585d7031a00b405a80c501d6023c0cb9559009a0b740178077006e0e6476487510cba3be2026c09902ae2c2401b85b4805f) (ReplayFast.packedGroup 6 0x77c78e8f11016a001408ac65d02d100160788005020e15440f540cb85b6088a063c0e31e69001e003816b0876070c0638d57004613649b080ba8047036c01140c781b60c5471f80c7004701d4011811e818f0c5413d4007818a032c0038e3f1c3618dc0df40078196136408a80a1027e4a6c27084df2652001c10a8125018d045605c80cb0122468a063d0bf1fc247bc88391f1205a031c910862e8197032c7818d57022a3cc409fc4d92569045608a877f1e39049626c853e822b04542b68539017504566ab8671098a4ca47698d57253614e475f82151d2a03c429b852709ce3cc42e18e7b0c5e139441383291e5d032e065811501e2149c08fc4d90c450456065827f1c6a136429f80c3204d032e338817b01c646aa034c30100d2043406580e323660a8c8e9410d827a46f2034c0e101960c04020810d016a024c04697df041e019c0348fdd20c6440cad68005022a09141a290bb0e0609d4a1a82990ef50456180815b22e904360708041016a4b7c071853906f50386065830101c20432081c23f05460bdc78440e181c6474c07182f71e79032e18091d901c647da058d1b323a60aac79e40af9dd644c415591388123197c00540858512014c0008084811302440448816815703c42938622810b051437f8084812f196c005408981120b3c05540899dc20af47724087810e02248ed83152341019603291c7232a0c5478c408582fa099414f818080cb019415182f71e15016e1ca805a80cb3cb415591a680a7025c8d080531e49013e1fb8938805f06845a2401d957a068456f400181c6000438e804f0039008e092809e803b007438e8001000613642708197014202c403a812527a5007638e80b500020114058801d00464fe4a73401d8e3a02d407080010a861524011802e80034a6c31e93b5015e1c7400e80b500010076075841d0f361b42000c71d0c7a00043d786110fd6508409f874d22a21a6403280ae800349fc001929b22a250a49da874d01e24d8c38e80850f5a1ec431e810304b6047c065851f0d32000434397cd017e44f477182f722690006001929b22a250a49da874d01e24d8c38e8085000203cc3d687b10c7a040c08f80cb003a4ca433581fd0116043679191d905ee46f2065d5bb00161984950801c810b18f406587ad02060212065c13f010902be8a8874d0d4101969579636803b002400686990d42027c48093d306a6138c33786710d420d9c17c8697032601940b1816505360072032d029053602ba027c00b0f5e1eb432f80e101c6013c2a1402381c6013c29080230da203cc07580ca8047038c0278045004601942718001021a03ac1ef811527ae152208ac63b221a073c3cd410d8a42038c027804529ce008c00080cb01da04342a4910d039e0bf2086c0450c2e4e82065c0450fd61eb42a4803d01e9013e290851d0002038c3199257009e032cadd800b023e1ebca7380f301d61eb43d88549022a01940ae803d0219045608a819505f22114155815920b1045608a822b24fe064c17c8289023a01dc1658b450db60c8a0aec24900460a1a0a9c15302d902c607080e32b564102042c2f9023d00060d180e101c6000c00080b1010a02d403e834a816300040d180e32bb6454405a86990d42005c348834b24fe572c10b819f031e2dda04fc4e1253e4f4a042c691008a021405a834b09c2113a042c2f902ba0c14058929f1d4100060d1869101c2038c001809f1e3600040ae8e93010a3a9a04fc15902e6059404f9025010b4544022807509c202120d1c0b50125067682c90510546417a0cac259032a15442a99054832b0674827419383b6067c0d58b9083235ef40d081ab15a906361658ad881971c64065800a831703c431f41878202102440787ea830b06ac0cf874f177906061558f1e82fb05f48dc408b8116046a0bec265006a3c4a0a9c15322de0a7c8b1415388960a8c0a9416da2d6457c182916882d7197c0b4c0b90015057e810901d054640920a9d161057a457a0a5c0bf05110526005806d0435051e28e8136807753ac0898669007504fe07881808123077c40b87030dfe470c1678f2880030244000413ba7de000202ec05d0001004e009800080930124000413986be000209bd4650001040e0818000826b0a0400040a181420002099c2a9000104be2a68000825b1814000412b83520002091c6b9000104662158000822b161400041138afa0002083c8c500010406172800081fb289c00040f9855a000207bd37f000103cea80800081e3174c00040ed8fae0002075c7e5000103a63ef800081cf13dc00040e58bea0002071c5f3000103862f8800081b717bc00040d18bae0002065c12f0f5d03162788000818705a40b28f1c8183038c00040bd8b3a000205cc4fd000102de000859d000502d627f8000815f40148058551200502b63ae80ad2da23aba056c16d02c23fc204fc17320bd016e391805a810b4a7c9ec4045894202f201cd5e90565007e01c948a803703ac000400b8d22002c344400f8e6a478496c4007a6060024a2c40018002003c00380448003006c0cf80008037183c056801b010a03f4499809f0df6007c3cf897d072a030c9d089011a36167c03e97171de502b627c809e815709fc89b409f833e03e40004099837a0b241708ca0811f0b2c560408984fe00d48d3408785423c92039c06d06c2)))) (q (q (ReplayFast.packedGroup 6 0x41405a8077006606340ab4049816a012403b403d81e24a7c0834035816a1474098807d0602063c05781491e35009e32c806303e5002e02580b5004e002c01a803d0172014c26f806b00a20544817900d206e3d1c380810f00ed014e0a88103204500f601e8709015e0032025c0b5001600d402580930496056c0d8404b801602d401e80a4804f02d4016800b8096014c00580b9006a015c033809100da1a4433080b1041e056478c80271db5015e025814d000619c420d80648017012c05c80030016015c064806480cf056479640578096014e29c814c804f0cfc2ab80268097014c04380ad00960c0404380b9016a3c948ed82f700fa46fc03b95df000a1bf402b4053817202d4039844b00a602b42a094eb01f20be4033806d23d901ce01a807302d6058478c4073817202448df4035818a039c01a906b016a02a482e82a305ee415c0168eae806b01d424e849720ae01cc832829f006a4172039c49d017206bc048800b012e031c036904d012a41742ff866120de41cc822841700e6410c14d88a1066e07da03ac0b91d5e039c048905d029a0aac111905680d303c443b4035816a419401a80930e1211fc01e90571fe20c14835824b02de413201acdb520ca3abc01a827f20ae41ac06580ac80cf155c2a89064809331c416a8d12808b0104b8b4043818a016c0228049012e0fac042804280b702d405340498c2a02d4022806d012e4b0c0a5404789920b6c9b1403f89c2065c03a809e805f1a8c05a8f1b00fa022403b4015a6c61344024400d80b6011c033800d01c6002402c80b9016a10240cc927f017e128c0458065002a00fc9b280690e9e061401780c2811704e40cd405b80b6011c05a808d27421dac0458068811b003407180b508a2019202dc047001a038ca5f805a808f003400480e3012a0e3c05b80db008d019e05a8262801b02d41318111008a016405a82f90346057c0a8819d00ce52cc0468291001a043cb5882f902be01140a8819d00ce52cc148818326c604240a98245071a0e3c963809d018602042a4813701e618ec3a24111808a02d401e8014821b148409b410982ea059c0af4103a03e0a8c81740ff81c60d6202cc26b01c6453413580e300b103e628180f9087103d639a88b525f611ea077c2df05a60092019c20f020a00ca070c60f1746067c93c8b2481b3039c00540cf81da031e03680970f9502ee025934d0b0e0832059c51d029102ae032806d1e79010e99680b3051202e405a807701a24d240218111021202ac26e8623024203d2059c80b04460622053c133007a185c052d7df032d018603080b3014e02945e740b380c2029c6334015afbe02340cb8015287902be098818a81030a2c04040ab9cea39e414f8e76813b04f40869193060a4712040c88b004901fe0a380b529d6185c0224047a69a100c04e402d80821b7a011c04700964d8a00ec09300d620649948230803302dc011401785ea4ca4aaa96d48013002405e80b5012603fc09280bd09d6006405e8009016a024c00b836702761a4407180b72dea008c0324017802e04c405e807d005a02d40498081017a04c403e8009016a024c05b802301fe033c07080c701dd006600b802d001202f405a8093026201f40cf81ab00322dbc00e80b301020e2413b80cf063e02ba00cc0e3002e02f403e80b5012652fc1cd80191df5007600b81ab033e02f403e802d016a024c0988b6f01020e2413b9379019d005e05d8131016a033405e8017015605c40ac807f003a04bc575857701722b6c1a5893907f6431c56e40ab826202d401680bd012603c4055852b01b2020435380bd016a024c0988103063e033c1c497c0820702d405e809301be3caa040d6f501010366055852b005a002405e80b5012604c40788671020606640cb83bd0812139c3b580e0815700b400480bd016a024c098811f0156040c040c19908120e6406c8080820719c405e810311f20496071806481df03bc77741039aba008c08140ab801202f405a8093026202ac0a88167024a0c7c756937901c602c2092c0cf1d4d047e01680bd016a024c09896f501fe02e41a580ab02ce033a07fc0bd01bf02e434840cf9e563bd4063c3530ed502ee01680bd016a024c0988aed00fe09dc00b8ad503422d140978b6d0ba202e434880bb0ed63caa055c0bd016a024c0988e93063e3a62016c017016a02ac09880cd01860684016874f1689030e3a78ad4805b02d40558131019a02f43a7812f019a00b4093809316da174405c80bb84ee0d041c58071164d02ae05e8131016a02ec13b80ab017a02d404980e301721a4479640bb81761d3c0cf801716f102ee2c5819f16e502ae03e80cd00fe00b2040c76b1df1012607893630e5a170c023970c8013038c05e80090a4e03c435340098a72149c29b80bd01e2012494d800901560a32024c0b70989002629c8527017a03c4024801901764cb431180b9016a02f429c809301be04c426e8081001a00249e94081816a02f425584dd0d22024c29c8081019e03fc1a540bb8a4e02f407880ab876217e4311401d80fe01f400e4081a02205940a88ef527124122003d3090101001600380050156077c07191f505ee472a055c0ab000e051407181c4815718dc0558005045a030c0b99026815702dc29c8637091a003400480bb0eaa02ac098814f069a17e2002c007018e) (q (ReplayFast.packedGroup 6 0x1dc0038131019a02f40c7804f0012009c16b82cb004a008459b85e5162d008607f8006803702d405c8077000e04c406680bd031e013c004802700360b5c165802507da01ac05a80b9018a2cdc58b825f03f2101cbc280390fee025c006401b817202d403b80070262033405e818f009e009c0d0801b017203b4067914c8037006c01280b5166e21b456a401b816a16341c383cb03421cac02e8ad4800f02d405c80c5007603342c68027070e01dc2098031000e09a416b83cb0d5e06848a3872b227e1b440768053166d001e05a80b900ee008401d80cd000e039c18d4007817202d40128021018a00ec066858d00ee00c4003802923b64754355803d01da068400d8ad2805302e405a801f00ed001e05a80b900ee001c00fc0e7031d001e05a8025004200ec066858d070e104c8b78e33000e0e641cd92310065001e05c80b5018a00ec066858d00ee00848ed8001070e45bc16582dd004a009c00f8285047209147bd90fb1e3600a402a8006803f031400090b3003e465c2488f1b04a205640b2905f28164092027c387009d008605c80d9016a00ec066858d0c1617fc304805f0cbe196c036806f0042039c06f4021817202d403380c500ee0084123808512360202037c0b9016a16341c3807722e645c437f911880db03c407280c500a1017e05c80b500be18242ff860b018a00ec066858d004e01dc01880e7031e476c8ea86ab007a03b40bf8b34807b02d405c80c5006201dc01d80cd0b1a4754357802523b60e1c20987eb07da5a14397878f11f64844a8f803c80bf02e405a80c5007603342c6807701ce063c00091da807b02e405a803d08260684029c18715a900f605a803b019a163401383870826049c3b581a122ea2a9c562403b816a02e401d851d004e031403b8031007a2cd43558052807b104c01d80e7016a02e428e8077031e0c040a491db00da1faa01dc0b5017214740628387082601dc3cb80e7011601d41ca807306a600f2013c0b50826009c281803b02621474029c0f701ce02d405c80c500ee063c18080010292475200dc0b9016a006c04c403b8d46014c01d9675017202d43de8413004e140c3f580f6807702e405a80c500a61ef401880770d56104c013850300761fac09881a102022b4a01dc0b9016a0314029803100ee1abc01286a307da5a1405a833308260e54013850300be1cf439d813109a60bfcba98319021a00ec0aa405f817202d403b8413004e140c1998395070e04c428e808b057e01bc0d0808f00bd01be05a81a11585017e05a838707920684178854506862b02029c0b9016a031401880770d5e00943518413004e140c199838700a60e5402f827301da0684098851d15aa0afc045405f817202d4062803100ee1aac20980270a062db40d0812d15a5014e05c80b5018a00c403b86ab0d4659d4a5f81a115a5009e05c80b507e60e1c03b87570282009c165823700a601bc42f885b10e623ec20c86b3078e1cbc046805e80df02d405c83f300ee009c16580530eae03140a082370b1a0e1c01884c703820e7c0dc82f303da192c437887304ba1fec35980890f19017e05c80b500ee009c16588610ffa039c1b54053816a02e4062838700ee0d1c0184027816a02e406281410eae0fcc1c380770062009c11b8347016a02e401381410eae16341f9838700ee014c20c886f10e6216c45187fb098e070402f86b30aba1e34179868d0cea1aea029c0b9016a009c03b80530eae16341f9838708260e7c1e383cb079a131c012885d10c2218c42d88990ffa22ac40e88fb0d661e341d1806f0e5e01ec046c6a32d0a0234a5f8b2480f702d405c80770cea05042c6875700be03140188707096e01ec43d888111be23942fd873880f707d406e8178804f105405a80b90eae03142c683f3070e01dc01880270b5616bc2d885b3094a12ec45288ad1146243443288fb13c201ec26386b30f1a0e8c1798675036e18aa013c0b5017201dc062809305ae009402981410eae16341c384130062009c380878d11f623f40d088a3113224340484093816a02e403b82dd018a05043ab858d07e60e1c01886a90d4a1c0c3c688fb10b6228c26381c100be06e41798659043a1a32013c0b5017201dc06282d7004a014c0a087570b1a104c01880270382068442e886311322434455809193c201bc25c85a12e5901be05a80c50146082c0c88ad300d710440954027816a02e403b82dd02821d5c2c683f3070e01ac263886310b622ac47d805f004e01ba035c0b5017206d406281410eae16341c3807700620eac17982f100d6017c45288a3121a22bc47d89e10d661e341d180898cea18aa035c0b501721d5c2c6838700ee261c38a870480a705042c683f3070e089cbbc89390bd253d4029864f0b5e146c1d5839f037219cc33a808912420b2c38087032a7222c410e400d80d6003202ec0b9016a0314134805d01a200c403b86af05ae0e1c3cb842907de498409183a72ca6028c361809b096604c42e18b170aea087c8a2408d816a1d2a045c0b9031e0c040a4916e81130fec07d408781e25ec201ec03d022501fe05c80b2807704c401d407581e20a5a039c13110e901b607880d680d704c403f40678172079a032c00903b9018e05c8b7680af04c40a34033817200ca00ac0b50a4e14e400a40538846547a028c0e70001012e4438b268067) (ReplayFast.packedGroup 5 0x64013803911421d3c436800f1dd90046a5f83ef074e1c8c1ca8ef301c629e2007c035001e004462c402d805e003c016403581720122000c001017200d201ec0b9008500ee05a8044807302e4055401d816a0072009c0b5002500ce08e8000806302e4041402f8172045c000402d8172075c000402b816a5f7a014c07d0001009e05a8502804b02d430b402181723e1200fc19f0001006e0d58000802f02e45dc401185b20002007c2e10001001e05c87ea800b0004771810b1eb500060738007025e02d405c80f1000203340018007018a01dc0c78005001e431c9a696f5080623bc4808771241a00442de8009010d003e05c80b5018a001c007803100ee005c02685cd01ea2b0a00bc0b5001e001c070838312720ff493f8b14800b183c0034001826202d405c80770002039418085b70292063c8ed4001816a03140008017015e001200bc0b50172000c03b8301031e03c403f80af014201a494f84db005d001e05c80b5002e140c0628007006201dc07880f70a3a04c407380010c7e00143558233003e05dc045957f0729005e00d8007002e08cc00fc0c511a60144b3a401b817202d4003800f00ee05dc93f8b0907fa007c49c4017816a001c062800f0062173400b80f510fa2b1a00bc0b9016a003c2f480c5000e00c403b83db2a8649fc584400f817202d40628031002e003c01080eb16da173403b86ab004a2c9c39a83830036007c3d14025816a02e4062803100ee005c007802101d62db4355802b218e2b5419c89130ffa009457686790e16219c11780ef162e1b5c200942f04be59543d786e8804b5a840074021816a005c0078021025e2db2010c0b9016a005c03b80c50062008459b802515aa0ce448887fb01e20de407280e701ee160c0c7811b0f19009605a8017018a00c42e6800f2a6a00ac0948459164d008607380b9016a005c03b80c500621734007818f00e2012a00bc0b50172003c30a862901d2031403b801700f216fc36880d30232008458a806105823d72010c0b9016a0314069803100ee54947c38913067a1ff416080e706e9005e07e800f816a001c5a2800f01fe03ca007c01b017202d4003823300ee0314018800f158e0ce448887fb0b9a1aac073818f00e208bc58c86d7002e1e343a39636802f02e405a80c506ce1ccc205968b002e03540418001001a00b4002400f817202d400380c5003600c403b82330d5652fc58c8177003e003a00dc0e70601001e05c80b5004e01dc00380bd0262000c0c780cd009e006c010802516da2cd4205808309d601640d0801515a5009605a80b90042001c05e8077018a00c435589e124260daa010c0b9016a))) (q (ReplayFast.packedGroup 3 0xcc201800301764d342708288800f038c000934d0182137409a400581ce068c00096f500260e3c9a6802b0082009402b84032ef600741d9800d022a090c1ae4001800e000409680270b1a002c00280e700b5002e2088799017a005401884eb001900169b784d50f32039c275803d008e008c15780330009000607380070822007c180802900620004005801b002e063c07f8f1a80171044018803b2c8a0034a1883632c6d000600f8000800f007c07380070016009c000c0010036005a005c00701ce007c00d8017177a063c93f802d17221b6c92896b4800f039c00180290602016c00880070016040407b801b002a) (q (ReplayFast.packedGroup 2 0x3c40008403000616f428e87708007000c002800101e2001c40680090d421a64060814301ce031401f800b004200da003c001218e0004003838f00ca039c005c005000600041c780090d320d3ca9a830100520084b708f1b003e063c03140078006001400086a101c60252001c0e70002001c180800503a6) (ReplayFast.packedGroup 0 0x24d3407880c11026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37449 : (runProg 6 (evenMask 217) (s37449,get4 s37449 0) p37449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z7227 u88 88),(R u1 Z3 1)⟩,⟨Z979,Z4406,(R Z7848 u64 64),Z979⟩,⟨(R u93 Z1581 93),Z5340,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3637,Z7498,Z164⟩,⟨Z1131,Z4586,Z1131,Z1131⟩,⟨(R u104 Z1849 104),Z5531,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2664,(R Z6747 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z355 16),Z3861,Z7615,(R u16 Z355 16)⟩,⟨Z1307,Z4811,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5723,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2847,Z6842,Z2847,Z2847⟩⟩,⟨⟨Z671,Z4152,Z7727,Z671⟩,⟨(R u60 Z1428 60),Z5091,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2241 u111 111),Z6156,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3067 60),Z7027,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7258,(R u65 Z31 65)⟩,⟨Z998,Z4452,Z998,Z998⟩,⟨(R Z1654 u88 88),Z5381,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3679,(R Z7521 u64 64),(R Z244 u77 77)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨Z1868,Z5582,Z1868,Z1868⟩,⟨Z2731,Z6769,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z7640 u88 88),(R u65 Z441 65)⟩,⟨Z1349,Z4833,Z1349,Z1349⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5778,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2888 u88 88),Z6866,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4187,(R Z7753 u64 64),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1470 29),Z5123,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6228,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3175,Z7092,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7323,(R u65 Z65 65)⟩,⟨Z1024,Z4511,Z1024,Z1024⟩,⟨(R Z1736 u42 42),Z5437,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3763,Z7554,Z288⟩,⟨Z1205,Z4754,Z1205,Z1205⟩,⟨(R u104 Z1954 104),Z5645,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2775,Z6802,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z522 12),Z4006,(R Z7669 u88 88),(R u12 Z522 12)⟩,⟨Z1381,Z4855,Z1381,Z1381⟩,⟨(R u106 Z2182 106),Z5960,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2991 106),Z6901,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4308,Z7782,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1495 93),Z5152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6376,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3233 u64 64),(R Z7127 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3577,Z7380,(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5471,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6719 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3820,Z7582,(R (R Z324 u15 15) u39 39)⟩,⟨Z1221,Z4789,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5679,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2815,(R Z6820 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z574 12),Z4044,Z7690,(R u12 Z574 12)⟩,⟨Z1410,Z4893,Z1410,Z1410⟩,⟨Z2214,Z6048,Z2214,Z2214⟩,⟨Z3042,(R Z6980 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z932,Z4352,Z7825,Z932⟩,⟨(R u93 Z1529 93),Z5188,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6444,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3304,Z7158,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7235 u88 88),(R u65 Z19 65)⟩,⟨Z985,Z4418,Z985,Z985⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5353,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3644,(R Z7503 u88 88),Z186⟩,⟨(R Z1143 u88 88),Z4603,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,Z5537,Z1853,Z1853⟩,⟨(R Z2675 u124 124),(R Z6752 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3868,(R Z7622 u64 64),(R u16 Z361 16)⟩,⟨Z1322,Z4815,Z1322,Z1322⟩,⟨(R u104 Z2070 104),Z5741,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6846,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4166,Z7734,(R (R Z718 u77 77) u80 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5097,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 Z2250 60),Z6172,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7033 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7274,(R u1 Z36 1)⟩,⟨Z1002,Z4470,Z1002,Z1002⟩,⟨(R (R Z1658 u80 80) u88 88),Z5404,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3721,Z7528,Z263⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5599,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2746,Z6774,Z2746,Z2746⟩⟩,⟨⟨Z459,Z3978,(R Z7645 u88 88),Z459⟩,⟨Z1355,Z4838,Z1355,Z1355⟩,⟨(R u106 Z2165 106),Z5806,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2933 113),Z6870,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z793 16),Z4266,Z7761,(R u16 Z793 16)⟩,⟨(R u29 Z1475 29),Z5132,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2302 45),Z6252,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),Z7100,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,Z7347,(R u65 Z69 65)⟩,⟨Z1031,Z4518,Z1031,Z1031⟩,⟨Z1761,Z5444,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3774,(R Z7560 u64 64),Z292⟩,⟨Z1209,Z4758,Z1209,Z1209⟩,⟨(R u104 Z1963 104),Z5654,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2780,Z6807,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z556 79),Z4012,(R Z7673 u88 88),(R u79 Z556 79)⟩,⟨Z1385,Z4863,Z1385,Z1385⟩,⟨(R u106 Z2186 106),Z5980,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3000 60),(R Z6947 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z905,Z4318,Z7789,Z905⟩,⟨(R u29 Z1501 29),Z5159,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3242,Z7133,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7386,(R u65 Z117 65)⟩,⟨Z1095,Z4551,Z1095,Z1095⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6728,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7587 u64 64),(R u79 Z331 79)⟩,⟨Z1225,Z4795,Z1225,Z1225⟩,⟨(R u103 Z2019 103),Z5698,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),(R Z6826 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4126,Z7698,(R u16 (R u12 Z578 12) 16)⟩,⟨Z1414,Z4899,Z1414,Z1414⟩,⟨Z2219,Z6068,Z2219,Z2219⟩,⟨(R Z3047 u124 124),Z6985,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z941,Z4363,Z7830,Z941⟩,⟨(R u93 Z1533 93),Z5316,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R Z6452 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3311 u124 124),(R Z7172 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7242,(R u65 Z23 65)⟩,⟨Z990,Z4427,Z990,Z990⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5364,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3654,(R Z7508 u88 88),(R Z191 u76 76)⟩,⟨(R Z1147 u88 88),Z4608,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1857 104),Z5547,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2679 u124 124),Z6757,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3876,(R Z7629 u64 64),(R u16 Z370 16)⟩,⟨Z1329,Z4821,Z1329,Z1329⟩,⟨(R u104 Z2074 104),Z5746,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2869 104),Z6851,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z722 u77 77),Z4172,Z7738,(R Z722 u77 77)⟩,⟨Z1450,Z5104,Z1450,Z1450⟩,⟨(R u12 Z2260 12),Z6192,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7058,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7284,(R u1 Z41 1)⟩,⟨Z1006,Z4476,Z1006,Z1006⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6600 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3735,(R Z7538 u64 64),Z275⟩,⟨(R Z1195 u88 88),Z4708,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨Z2754,Z6793,Z2754,Z2754⟩⟩,⟨⟨(R u106 Z492 106),Z3990,(R Z7650 u88 88),(R u106 Z492 106)⟩,⟨Z1359,Z4844,Z1359,Z1359⟩,⟨(R u106 Z2173 106),Z5816,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z2947 60),Z6875,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4276,(R Z7767 u64 64),(R u16 Z797 16)⟩,⟨(R u93 Z1484 93),Z5138,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),Z6284,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3199,(R Z7111 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7355,(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4531,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1787 u39 39),Z5455,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6692,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,Z3800,(R Z7567 u88 88),Z296⟩,⟨Z1213,Z4764,Z1213,Z1213⟩,⟨Z1968,Z5662,Z1968,Z1968⟩,⟨Z2784,Z6812,Z2784,Z2784⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4030,(R Z7680 u88 88),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1395,Z4870,Z1395,Z1395⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R u60 Z3006 60),(R Z6958 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z921,Z4328,(R Z7795 u64 64),Z921⟩,⟨(R u29 Z1505 29),Z5164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3261 u111 111),Z7140,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7395,(R u65 Z127 65)⟩,⟨Z1105,Z4566,Z1105,Z1105⟩,⟨Z1832,Z5505,Z1832,Z1832⟩,⟨Z2628,Z6735,Z2628,Z2628⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7593,(R u79 Z340 79)⟩,⟨(R u29 Z1255 29),Z4800,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5711,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2828,Z6830,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4135,Z7713,(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1419 12),Z5078,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨Z3051,Z6994,Z3051,Z3051⟩⟩,⟨⟨Z958,Z4374,Z7834,Z958⟩,⟨Z1553,Z5323,Z1553,Z1553⟩,⟨(R u104 Z2475 104),(R Z6472 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R Z3315 u124 124),(R Z7187 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,Z7246,(R u65 Z27 65)⟩,⟨Z994,Z4447,Z994,Z994⟩,⟨(R Z1628 u64 64),Z5372,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7515,(R u65 Z221 65)⟩,⟨Z1154,Z4619,Z1154,Z1154⟩,⟨(R u104 Z1861 104),Z5573,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2708 113),Z6762,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R Z7636 u88 88),(R u104 Z392 104)⟩,⟨Z1343,Z4827,Z1343,Z1343⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2877,(R Z6855 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4182,Z7749,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5116,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u106 Z2270 106),Z6212,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R Z7291 u64 64),(R u1 Z45 1)⟩,⟨Z1017,Z4495,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6644,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3759,Z7549,Z283⟩,⟨(R Z1199 u88 88),Z4719,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1948 u40 40),Z5623,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2769,Z6797,Z2769,Z2769⟩⟩,⟨⟨(R u106 Z504 106),Z3996,(R Z7658 u88 88),(R u106 Z504 106)⟩,⟨Z1370,Z4849,Z1370,Z1370⟩,⟨(R u106 Z2177 106),Z5864,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2971 u42 42),(R Z6880 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4296,Z7778,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5144,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z6356 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z7118,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7363,(R u1 Z99 1)⟩,⟨Z1042,Z4536,Z1042,Z1042⟩,⟨(R u103 Z1796 103),Z5463,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3811,(R Z7575 u88 88),Z300⟩,⟨Z1217,Z4785,Z1217,Z1217⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5670,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2791,Z6816,Z2791,Z2791⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4035,(R Z7685 u88 88),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1406,Z4875,Z1406,Z1406⟩,⟨Z2210,Z6016,Z2210,Z2210⟩,⟨Z3011,(R Z6971 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z927,Z4336,Z7821,Z927⟩,⟨(R u29 Z1509 29),Z5182,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6428,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3294,Z7154,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7491,Z141⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R Z1840 u40 40),Z5522,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u60 Z2646 60),Z6741,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3854,(R Z7604 u64 64),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1287 93),Z4804,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5716,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2835,Z6837,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z589 12),Z4146,(R Z7722 u64 64),(R u12 Z589 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5087,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R Z2236 u111 111),Z6132,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z3060 60),Z7003,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z967,Z4384,Z7844,Z967⟩,⟨(R u29 Z1564 29),Z5329,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z6488 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z7210,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7229 u88 88),(R u1 Z4 1)⟩,⟨Z980,Z4407,(R Z7850 u64 64),Z980⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5341,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3639,(R Z7500 u64 64),Z177⟩,⟨Z1139,Z4588,Z1139,Z1139⟩,⟨(R u104 Z1850 104),Z5532,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2667,Z6748,Z2667,Z2667⟩⟩,⟨⟨Z356,Z3862,Z7616,Z356⟩,⟨Z1315,Z4812,Z1315,Z1315⟩,⟨(R u104 Z2067 104),Z5724,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2853,Z6843,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z682 16),Z4154,(R Z7729 u64 64),(R u16 Z682 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5092,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨(R u60 Z3068 60),Z7028,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7264 u64 64),(R u65 Z32 65)⟩,⟨Z999,Z4454,Z999,Z999⟩,⟨(R Z1655 u80 80),Z5385,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3716,Z7522,Z247⟩,⟨Z1169,Z4691,Z1169,Z1169⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨Z2734,Z6770,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7641 u88 88),(R u65 Z446 65)⟩,⟨Z1350,Z4834,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z5781,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6867,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4254,Z7754,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1471 29),Z5125,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R Z6232 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),(R Z7094 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R Z7331 u64 64),(R u65 Z66 65)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨(R Z1737 u42 42),Z5438,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3765,(R Z7556 u64 64),Z289⟩,⟨Z1206,Z4755,Z1206,Z1206⟩,⟨Z1957,Z5646,Z1957,Z1957⟩,⟨Z2776,Z6803,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z550 79),Z4007,(R Z7670 u88 88),(R u79 Z550 79)⟩,⟨Z1382,Z4857,Z1382,Z1382⟩,⟨(R u106 Z2183 106),Z5964,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2992 106),(R Z6905 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z883,Z4310,Z7783,Z883⟩,⟨(R u93 Z1497 93),Z5153,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6380,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3234 u64 64),Z7128,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7381,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6720,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3821,Z7583,(R (R Z325 u15 15) u39 39)⟩,⟨Z1222,Z4790,Z1222,Z1222⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5693,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2817,(R Z6822 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z575 12),Z4046,Z7691,(R u12 Z575 12)⟩,⟨Z1411,Z4894,Z1411,Z1411⟩,⟨Z2215,Z6052,Z2215,Z2215⟩,⟨Z3043,(R (R Z6981 u64 64) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z933,Z4354,(R Z7826 u64 64),Z933⟩,⟨(R u93 Z1530 93),Z5192,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),(R Z6448 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3305,Z7165,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z7236 u88 88),(R u65 Z20 65)⟩,⟨Z986,Z4419,Z986,Z986⟩,⟨(R u93 Z1592 93),Z5357,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6525,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3645,(R Z7505 u88 88),(R Z188 u76 76)⟩,⟨(R Z1144 u88 88),Z4604,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,Z5538,Z1854,Z1854⟩,⟨(R Z2676 u124 124),Z6753,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u16 Z364 16),Z3873,Z7623,(R u16 Z364 16)⟩,⟨Z1323,Z4816,Z1323,Z1323⟩,⟨(R u104 Z2071 104),Z5742,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6847 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4167,Z7735,(R (R Z719 u77 77) u80 80)⟩,⟨Z1440,Z5098,Z1440,Z1440⟩,⟨(R u12 Z2251 12),Z6180,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7043,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7277 u64 64),(R u1 Z37 1)⟩,⟨Z1003,Z4471,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5408,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3722,(R Z7530 u64 64),Z267⟩,⟨Z1190,Z4703,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5602,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,Z6775,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z471 12),Z3979,(R Z7646 u88 88),(R u12 Z471 12)⟩,⟨Z1356,Z4839,Z1356,Z1356⟩,⟨(R u106 Z2166 106),Z5807,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2934 113),Z6872,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4270,(R Z7762 u64 64),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6268,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z7105,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7351,(R u65 Z70 65)⟩,⟨Z1035,Z4519,Z1035,Z1035⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3793,(R Z7563 u64 64),Z293⟩,⟨Z1210,Z4759,Z1210,Z1210⟩,⟨(R u104 Z1964 104),Z5657,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2781,Z6808,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z557 79),Z4015,(R Z7676 u88 88),(R u79 Z557 79)⟩,⟨Z1389,Z4864,Z1389,Z1389⟩,⟨(R u106 Z2187 106),(R Z5984 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3002 60),Z6948,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z906,Z4322,(R Z7790 u64 64),Z906⟩,⟨(R u29 Z1502 29),Z5160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6396,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u111 111),Z7134,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7387 u64 64),(R u65 Z118 65)⟩,⟨Z1096,Z4552,Z1096,Z1096⟩,⟨Z1826,Z5499,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6731,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,Z7588,(R u79 Z334 79)⟩,⟨Z1226,Z4797,Z1226,Z1226⟩,⟨(R u103 Z2022 103),Z5700,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,(R Z6827 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z579 12),Z4130,Z7699,(R u12 Z579 12)⟩,⟨Z1415,Z4900,Z1415,Z1415⟩,⟨Z2223,Z6076,Z2223,Z2223⟩,⟨(R Z3048 u124 124),Z6987,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z953,Z4364,(R Z7831 u64 64),Z953⟩,⟨(R u93 Z1534 93),Z5317,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z6456 u88 88),Z2435,Z2435⟩,⟨(R Z3312 u124 124),Z7177,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7243,(R u65 Z24 65)⟩,⟨Z991,Z4431,Z991,Z991⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6541,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3656,(R Z7509 u88 88),(R Z192 u76 76)⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨Z1858,Z5549,Z1858,Z1858⟩,⟨(R Z2680 u124 124),Z6758,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z380,Z3877,(R Z7631 u64 64),Z380⟩,⟨Z1330,Z4822,Z1330,Z1330⟩,⟨(R u104 Z2075 104),Z5749,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2871,Z6852,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z767 79),Z4174,Z7739,(R u79 Z767 79)⟩,⟨(R Z1460 u76 76),Z5109,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6196,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7059,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7285,(R u1 Z42 1)⟩,⟨Z1007,Z4479,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6632,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3737,Z7546,Z276⟩,⟨(R Z1196 u88 88),Z4714,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1945 u40 40),Z5607,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,(R Z6794 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z495 106),Z3991,(R (R Z7651 u64 64) u88 88),(R u106 Z495 106)⟩,⟨Z1360,Z4845,Z1360,Z1360⟩,⟨(R u106 Z2174 106),Z5853,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z2950 60),Z6876,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4278,(R Z7768 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5139,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),Z6288,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3205,(R Z7113 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7357,(R u1 Z90 1)⟩,⟨Z1039,Z4532,Z1039,Z1039⟩,⟨(R Z1788 u39 39),Z5458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6696,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z297,Z3801,(R Z7571 u88 88),Z297⟩,⟨Z1214,Z4766,Z1214,Z1214⟩,⟨Z1969,Z5666,Z1969,Z1969⟩,⟨Z2785,Z6813,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z567 12),Z4031,(R (R Z7681 u64 64) u88 88),(R u12 Z567 12)⟩,⟨Z1396,Z4871,Z1396,Z1396⟩,⟨Z2198,Z6004,Z2198,Z2198⟩,⟨(R u60 Z3007 60),(R Z6959 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z923,Z4332,(R Z7796 u64 64),Z923⟩,⟨(R u29 Z1506 29),Z5178,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6412,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3263 u111 111),(R Z7144 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z7397 u64 64),(R u65 Z128 65)⟩,⟨Z1107,Z4568,Z1107,Z1107⟩,⟨Z1833,Z5510,Z1833,Z1833⟩,⟨(R u60 Z2633 60),Z6737,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3831,Z7595,(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1267 29),Z4801,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5712,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2830 103),Z6832,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4138,Z7714,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u60 Z1420 60),Z5082,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R Z6100 u64 64),Z2230,Z2230⟩,⟨(R u60 Z3054 60),Z6995,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z959,Z4378,Z7835,Z959⟩,⟨(R u29 Z1554 29),Z5325,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2478 104),(R Z6476 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R Z3316 u124 124),Z7202,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7247 u64 64),(R u65 Z28 65)⟩,⟨Z995,Z4448,Z995,Z995⟩,⟨Z1639,Z5376,Z1639,Z1639⟩,⟨(R u113 Z2520 113),Z6552,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,Z7516,(R u65 Z227 65)⟩,⟨Z1155,Z4675,Z1155,Z1155⟩,⟨(R u104 Z1862 104),Z5577,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2713 113),(R Z6763 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3881,(R Z7637 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,Z4828,Z1344,Z1344⟩,⟨(R u45 Z2095 45),Z5774,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u104 Z2878 104),Z6863,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4183,Z7750,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5117,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2273,Z6216,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7084,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R Z7292 u64 64),(R u65 Z62 65)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6648,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3760,Z7550,Z284⟩,⟨Z1202,Z4731,Z1202,Z1202⟩,⟨Z1949,Z5624,Z1949,Z1949⟩,⟨Z2771,Z6799,Z2771,Z2771⟩⟩,⟨⟨(R u106 Z505 106),Z3998,(R (R Z7659 u64 64) u88 88),(R u106 Z505 106)⟩,⟨Z1375,Z4850,Z1375,Z1375⟩,⟨(R u106 Z2178 106),Z5865,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2978 106),(R Z6882 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4298,Z7779,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),Z5146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6360,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7119,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7367,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4538,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3813,(R Z7576 u88 88),(R Z321 u15 15)⟩,⟨Z1218,Z4786,Z1218,Z1218⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5671,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2796,(R Z6817 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4036,(R (R Z7686 u64 64) u88 88),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1407,Z4889,Z1407,Z1407⟩,⟨Z2211,Z6020,Z2211,Z2211⟩,⟨Z3018,(R Z6975 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z929,Z4347,(R Z7822 u64 64),Z929⟩,⟨(R u29 Z1510 29),Z5183,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6432,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3298,Z7155,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3632,Z7494,(R u12 Z158 12)⟩,⟨Z1117,Z4576,Z1117,Z1117⟩,⟨(R Z1841 u40 40),Z5526,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u60 Z2648 60),Z6743,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3858,Z7612,(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1292 93),Z4807,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5719,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2840,(R Z6838 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,Z7724,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1425 12),Z5088,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2237 u111 111),Z6136,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z3061 60),Z7016,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z969,Z4402,(R Z7845 u64 64),Z969⟩,⟨(R u29 Z1566 29),Z5330,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2499 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3333,Z7212,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R Z7231 u88 88),(R u1 Z8 1)⟩,⟨Z983,Z4408,(R Z7851 u64 64),Z983⟩,⟨(R u93 Z1583 93),Z5342,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3641,(R Z7501 u88 88),Z179⟩,⟨Z1140,Z4599,Z1140,Z1140⟩,⟨(R u104 Z1851 104),Z5533,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2670,Z6750,Z2670,Z2670⟩⟩,⟨⟨(R u16 Z358 16),Z3864,(R Z7617 u64 64),(R u16 Z358 16)⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨(R u104 Z2068 104),Z5738,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6844,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z696,Z4155,(R Z7731 u64 64),Z696⟩,⟨(R u12 Z1430 12),Z5093,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 Z2248 60),Z6164,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),Z7029,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7272,(R u65 Z34 65)⟩,⟨Z1000,Z4467,Z1000,Z1000⟩,⟨(R (R Z1656 u80 80) u88 88),Z5388,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6576,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3718,Z7524,Z261⟩,⟨Z1170,Z4694,Z1170,Z1170⟩,⟨(R u45 Z1879 45),Z5587,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2737,Z6772,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R (R Z7642 u64 64) u88 88),(R u65 Z447 65)⟩,⟨Z1353,Z4836,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5782,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z6868 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z791 16),Z4258,Z7757,(R u16 Z791 16)⟩,⟨(R u29 Z1473 29),Z5127,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6244,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),Z7096,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R (R Z7342 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z1029,Z4515,Z1029,Z1029⟩,⟨(R u106 Z1753 106),Z5439,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2558 113),Z6668,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3767,Z7558,Z290⟩,⟨Z1207,Z4756,Z1207,Z1207⟩,⟨(R u104 Z1961 104),Z5648,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2777,(R Z6805 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u79 Z551 79),Z4008,(R Z7671 u88 88),(R u79 Z551 79)⟩,⟨Z1383,Z4858,Z1383,Z1383⟩,⟨(R u106 Z2184 106),Z5968,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2994 u124 124),Z6914,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z894,Z4314,Z7785,Z894⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5155,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,Z6384,Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z7130,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7382 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z5476,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6724,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7585,(R u79 Z328 79)⟩,⟨Z1223,Z4793,Z1223,Z1223⟩,⟨(R u103 Z2015 103),Z5694,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2818,(R Z6823 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4047,Z7693,(R u16 (R u12 Z576 12) 16)⟩,⟨Z1412,Z4896,Z1412,Z1412⟩,⟨Z2217,(R Z6056 u88 88),Z2217,Z2217⟩,⟨Z3044,Z6982,Z3044,Z3044⟩⟩,⟨⟨Z934,Z4356,Z7828,Z934⟩,⟨(R u93 Z1531 93),Z5313,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z6449 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3306,(R Z7166 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R (R Z7237 u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5358,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2513 113),Z6528,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3649,(R Z7506 u88 88),(R Z189 u76 76)⟩,⟨(R Z1145 u88 88),Z4606,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1855 104),Z5541,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2677,Z6754,Z2677,Z2677⟩⟩,⟨⟨Z365,Z3874,Z7625,Z365⟩,⟨Z1327,Z4817,Z1327,Z1327⟩,⟨(R u104 Z2072 104),Z5743,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2867,Z6849,Z2867,Z2867⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4170,Z7736,(R (R Z720 u77 77) u80 80)⟩,⟨Z1441,Z5100,Z1441,Z1441⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6184,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7050,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7278,(R u1 Z38 1)⟩,⟨Z1004,Z4472,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5411,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z268,Z3724,Z7532,Z268⟩,⟨Z1192,Z4704,Z1192,Z1192⟩,⟨(R u109 Z1917 109),Z5603,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z473 12),Z3980,(R Z7647 u88 88),(R u12 Z473 12)⟩,⟨Z1357,Z4840,Z1357,Z1357⟩,⟨(R u106 Z2170 106),Z5809,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2942,(R Z6873 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4273,Z7763,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1478 29),Z5134,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2305 45),Z6272,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,(R Z7106 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R Z7352 u64 64),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z4520,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1773,Z5449,Z1773,Z1773⟩,⟨(R u49 Z2578 49),Z6684,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z3794,(R Z7565 u64 64),Z294⟩,⟨Z1211,Z4762,Z1211,Z1211⟩,⟨(R u104 Z1965 104),Z5658,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2782,Z6809,Z2782,Z2782⟩⟩,⟨⟨Z558,Z4016,(R (R Z7677 u64 64) u88 88),Z558⟩,⟨Z1392,Z4866,Z1392,Z1392⟩,⟨(R u106 Z2188 106),Z5988,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3003 60),Z6952,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z907,Z4326,(R Z7793 u64 64),Z907⟩,⟨(R u29 Z1503 29),Z5161,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R Z6400 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,(R Z7136 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7390,(R u65 Z125 65)⟩,⟨Z1099,Z4555,Z1099,Z1099⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z6732,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3828,Z7590,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1227,Z4798,Z1227,Z1227⟩,⟨(R (R u103 Z2029 103) u111 111),Z5701,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2823 103),(R (R Z6828 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4132,(R Z7704 u64 64),(R u12 Z580 12)⟩,⟨(R u12 Z1416 12),Z4903,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2224,Z6080,Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R Z6991 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z954,Z4366,(R Z7832 u64 64),Z954⟩,⟨(R u93 Z1535 93),Z5318,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6460 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3313 u124 124),Z7181,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,Z7244,(R u65 Z25 65)⟩,⟨Z992,Z4432,Z992,Z992⟩,⟨(R u16 Z1620 16),Z5369,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2517 113),Z6543,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3658,(R Z7510 u88 88),(R Z193 u76 76)⟩,⟨Z1149,Z4615,Z1149,Z1149⟩,⟨Z1859,Z5554,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6759,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3878,(R Z7633 u88 88),(R u104 Z383 104)⟩,⟨Z1333,Z4824,Z1333,Z1333⟩,⟨(R u104 Z2076 104),Z5752,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2872 104),Z6853,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4175,(R Z7740 u64 64),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5110,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6200,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7063,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7286 u64 64),(R u1 Z43 1)⟩,⟨Z1008,Z4492,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6636,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3756,Z7547,Z281⟩,⟨(R Z1197 u88 88),Z4715,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1946 u40 40),Z5612,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2762,Z6795,Z2762,Z2762⟩⟩,⟨⟨Z502,Z3994,(R Z7653 u88 88),Z502⟩,⟨Z1368,Z4847,Z1368,Z1368⟩,⟨(R u106 Z2175 106),Z5855,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2959 60),(R Z6877 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4280,Z7776,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z6292 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3206,(R Z7115 u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7360,(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z4534,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6700 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3803,(R Z7572 u88 88),Z298⟩,⟨Z1215,Z4767,Z1215,Z1215⟩,⟨Z1970,Z5667,Z1970,Z1970⟩,⟨Z2786,Z6814,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z568 12),Z4032,(R Z7683 u88 88),(R u12 Z568 12)⟩,⟨Z1400,Z4872,Z1400,Z1400⟩,⟨Z2199,Z6008,Z2199,Z2199⟩,⟨(R u60 Z3008 60),Z6966,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z924,Z4334,Z7818,Z924⟩,⟨(R u29 Z1507 29),Z5179,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3292,Z7152,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z7489 u88 88),(R u65 Z129 65)⟩,⟨Z1108,Z4570,Z1108,Z1108⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R u60 Z2639 60),Z6738,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3842,(R Z7596 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z4802,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5713,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u103 Z2832 103),Z6833,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4142,Z7716,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u12 Z1421 12),Z5083,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R u60 Z3055 60),Z6998,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z960,Z4379,(R Z7836 u64 64),Z960⟩,⟨(R u29 Z1555 29),Z5326,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6480 u88 88),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3317,(R Z7203 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,Z7250,(R u65 Z29 65)⟩,⟨Z996,Z4450,Z996,Z996⟩,⟨Z1645,Z5377,Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z6556,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7517,(R u65 Z232 65)⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨(R u104 Z1863 104),Z5579,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2714 113),Z6766,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7638 u88 88),(R u65 Z434 65)⟩,⟨Z1347,Z4829,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5775,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u104 Z2880 104),Z6864,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4184,Z7751,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1468 29),Z5118,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2279 106),Z6220,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7085,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R Z7308 u88 88),(R u65 Z63 65)⟩,⟨Z1019,Z4498,Z1019,Z1019⟩,⟨Z1725,Z5433,Z1725,Z1725⟩,⟨(R u113 Z2554 113),(R Z6652 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3761,(R Z7551 u64 64),Z285⟩,⟨Z1203,Z4752,Z1203,Z1203⟩,⟨(R Z1950 u40 40),Z5638,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨(R Z506 u76 76),Z4002,(R Z7667 u88 88),(R Z506 u76 76)⟩,⟨Z1378,Z4853,Z1378,Z1378⟩,⟨(R u106 Z2179 106),Z5868,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2989 106),(R Z6883 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4300,Z7780,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),Z5147,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6364,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7121,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R Z7369 u64 64),(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z4539,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,Z5468,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6714,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3816,(R (R Z7577 u64 64) u88 88),(R (R Z322 u15 15) u39 39)⟩,⟨Z1219,Z4787,Z1219,Z1219⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5675,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2810 u39 39),(R Z6818 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4042,(R (R Z7687 u64 64) u88 88),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1408,Z4890,Z1408,Z1408⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨Z3037,(R Z6977 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z930,Z4350,Z7823,Z930⟩,⟨(R u93 Z1527 93),Z5185,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6436,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3299,Z7156,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3633,Z7495,(R u12 Z159 12)⟩,⟨Z1119,Z4583,Z1119,Z1119⟩,⟨(R u104 Z1845 104),Z5527,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2651,Z6744,Z2651,Z2651⟩⟩,⟨⟨Z353,Z3859,Z7613,Z353⟩,⟨(R u93 Z1293 93),Z4808,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5720,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2841,Z6839,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4148,Z7725,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1426 60),Z5089,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2238 u111 111),Z6144,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3062 60),Z7017,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z971,Z4403,Z7846,Z971⟩,⟨(R u29 Z1568 29),Z5335,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7214 u64 64),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7233 u88 88),(R u1 Z18 1)⟩,⟨Z984,Z4415,Z984,Z984⟩,⟨(R u93 Z1590 93),Z5352,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3642,(R Z7502 u88 88),Z183⟩,⟨(R Z1142 u88 88),Z4602,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨Z2673,Z6751,Z2673,Z2673⟩⟩,⟨⟨Z359,Z3866,Z7618,Z359⟩,⟨Z1321,Z4814,Z1321,Z1321⟩,⟨(R u104 Z2069 104),Z5739,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6845,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z714,Z4156,(R Z7732 u64 64),Z714⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5096,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u12 Z2249 12),(R Z6168 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7030 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7273,Z35⟩,⟨Z1001,Z4468,Z1001,Z1001⟩,⟨(R (R Z1657 u80 80) u88 88),Z5403,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3719,Z7527,Z262⟩,⟨Z1172,Z4696,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5593,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,Z6773,Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z3977,(R Z7643 u88 88),(R Z455 u77 77)⟩,⟨Z1354,Z4837,Z1354,Z1354⟩,⟨(R u106 Z2164 106),Z5788,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z792 16),Z4262,(R Z7758 u64 64),(R u16 Z792 16)⟩,⟨(R u29 Z1474 29),Z5128,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),(R Z6248 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3181 u64 64),Z7097,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7346,(R u65 Z68 65)⟩,⟨Z1030,Z4516,Z1030,Z1030⟩,⟨(R u106 Z1758 106),Z5441,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2575,(R Z6672 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z291,Z3773,Z7559,Z291⟩,⟨Z1208,Z4757,Z1208,Z1208⟩,⟨(R u104 Z1962 104),Z5653,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2778,(R Z6806 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z555 79),Z4011,(R (R Z7672 u64 64) u88 88),(R u79 Z555 79)⟩,⟨Z1384,Z4859,Z1384,Z1384⟩,⟨(R u106 Z2185 106),Z5976,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z904,Z4315,(R Z7786 u64 64),Z904⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6388,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,Z7132,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7383,(R u65 Z116 65)⟩,⟨Z1091,Z4550,Z1091,Z1091⟩,⟨Z1821,Z5479,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3825,Z7586,(R u103 Z330 103)⟩,⟨Z1224,Z4794,Z1224,Z1224⟩,⟨(R u103 Z2016 103),Z5697,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,(R Z6824 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4048,(R Z7696 u64 64),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1413,Z4897,Z1413,Z1413⟩,⟨Z2218,Z6060,Z2218,Z2218⟩,⟨(R Z3046 u124 124),Z6983,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z936,Z4362,(R Z7829 u64 64),Z936⟩,⟨(R u93 Z1532 93),Z5314,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z6451 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3310,(R Z7169 u64 64),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7241,(R u65 Z22 65)⟩,⟨Z989,Z4426,Z989,Z989⟩,⟨(R u93 Z1594 93),Z5363,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z6532 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3651,(R Z7507 u88 88),Z190⟩,⟨Z1146,Z4607,Z1146,Z1146⟩,⟨(R u104 Z1856 104),Z5546,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2678 u124 124),Z6755,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z3875,(R Z7626 u64 64),(R u16 Z367 16)⟩,⟨Z1328,Z4820,Z1328,Z1328⟩,⟨(R u104 Z2073 104),Z5745,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2868,Z6850,Z2868,Z2868⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4171,Z7737,(R (R Z721 u77 77) u80 80)⟩,⟨Z1444,Z5101,Z1444,Z1444⟩,⟨(R u60 Z2259 60),(R Z6188 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7055,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z7282 u64 64),(R u1 Z39 1)⟩,⟨Z1005,Z4475,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5413,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3733,Z7536,Z270⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2750,(R Z6778 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z491,Z3986,(R Z7649 u88 88),Z491⟩,⟨Z1358,Z4843,Z1358,Z1358⟩,⟨(R u106 Z2171 106),Z5810,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2946,Z6874,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4274,(R Z7765 u64 64),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1483 29),Z5137,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6280,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3198,(R Z7107 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7353,Z88⟩,⟨(R Z1037 u88 88),Z4530,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1786 u39 39),Z5454,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6688 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,Z3799,(R Z7566 u64 64),Z295⟩,⟨Z1212,Z4763,Z1212,Z1212⟩,⟨(R u104 Z1966 104),Z5659,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2783,Z6811,Z2783,Z2783⟩⟩,⟨⟨(R Z562 u76 76),Z4027,(R Z7679 u88 88),(R Z562 u76 76)⟩,⟨Z1394,Z4867,Z1394,Z1394⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u60 Z3005 60),Z6956,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z920,Z4327,Z7794,Z920⟩,⟨(R u29 Z1504 29),Z5163,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R Z6404 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3260 u111 111),Z7138,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7394 u64 64),(R u65 Z126 65)⟩,⟨Z1102,Z4556,Z1102,Z1102⟩,⟨Z1828,Z5502,Z1828,Z1828⟩,⟨Z2626,Z6734,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),Z3829,Z7592,(R u103 Z336 103)⟩,⟨Z1254,Z4799,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5708,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2827 103),Z6829,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z581 12),Z4134,Z7712,(R u12 Z581 12)⟩,⟨(R u60 Z1417 60),Z5077,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨(R Z3050 u124 124),Z6992,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z957,Z4367,Z7833,Z957⟩,⟨(R u93 Z1536 93),Z5322,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u104 Z2472 104),(R Z6468 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3314,Z7183,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,Z7245,(R u65 Z26 65)⟩,⟨Z993,Z4435,Z993,Z993⟩,⟨(R u16 Z1623 16),Z5371,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),Z6544,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R (R Z7511 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1153,Z4616,Z1153,Z1153⟩,⟨Z1860,Z5572,Z1860,Z1860⟩,⟨Z2705,Z6760,Z2705,Z2705⟩⟩,⟨⟨(R u104 Z386 104),Z3879,(R Z7634 u88 88),(R u104 Z386 104)⟩,⟨Z1335,Z4825,Z1335,Z1335⟩,⟨(R u104 Z2082 104),Z5755,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2874 104),Z6854,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4176,Z7748,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5111,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u106 Z2269 106),Z6208,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R Z7289 u64 64),(R u1 Z44 1)⟩,⟨Z1009,Z4494,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5427,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6640,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3758,Z7548,Z282⟩,⟨(R Z1198 u88 88),Z4716,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1947 u40 40),Z5621,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2764,Z6796,Z2764,Z2764⟩⟩,⟨⟨(R u106 Z503 106),Z3995,(R Z7654 u88 88),(R u106 Z503 106)⟩,⟨Z1369,Z4848,Z1369,Z1369⟩,⟨(R u106 Z2176 106),Z5856,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2961 60),Z6878,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4294,Z7777,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),Z5143,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,(R (R Z7117 u64 64) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7361 u64 64),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),Z4535,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1791 u39 39),Z5460,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6704,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z299,Z3806,(R Z7573 u88 88),Z299⟩,⟨Z1216,Z4784,Z1216,Z1216⟩,⟨Z1975,Z5668,Z1975,Z1975⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z569 12),Z4034,(R (R Z7684 u64 64) u88 88),(R u12 Z569 12)⟩,⟨Z1402,Z4874,Z1402,Z1402⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u60 Z3009 60),(R Z6970 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z926,Z4335,Z7819,Z926⟩,⟨(R u29 Z1508 29),Z5181,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6424,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3293,Z7153,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7490,(R u65 Z130 65)⟩,⟨Z1111,Z4571,Z1111,Z1111⟩,⟨Z1838,Z5521,Z1838,Z1838⟩,⟨(R u60 Z2645 60),Z6739,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7598,(R u79 Z343 79)⟩,⟨(R u93 Z1286 93),Z4803,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5715,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2833 103),Z6834,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z585 12),Z4143,(R Z7717 u64 64),(R u12 Z585 12)⟩,⟨(R u60 Z1422 60),Z5084,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨(R u60 Z3056 60),Z7002,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z962,Z4380,(R Z7842 u64 64),Z962⟩,⟨(R u29 Z1557 29),Z5328,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6484 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z7209,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7256 u64 64),(R u65 Z30 65)⟩,⟨Z997,Z4451,Z997,Z997⟩,⟨(R (R Z1653 u80 80) u88 88),Z5378,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,Z6560,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3677,Z7518,(R u65 Z233 65)⟩,⟨Z1161,Z4679,Z1161,Z1161⟩,⟨Z1864,Z5580,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6768,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R Z7639 u88 88),(R u65 Z440 65)⟩,⟨Z1348,Z4832,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5777,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u104 Z2883 104),Z6865,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4186,Z7752,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1469 29),Z5122,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6224,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3158,Z7088,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z7322,(R u65 Z64 65)⟩,⟨Z1023,Z4507,Z1023,Z1023⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3762,Z7552,Z287⟩,⟨Z1204,Z4753,Z1204,Z1204⟩,⟨(R u104 Z1951 104),Z5643,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2774,Z6801,Z2774,Z2774⟩⟩,⟨⟨Z512,Z4003,(R Z7668 u88 88),Z512⟩,⟨Z1380,Z4854,Z1380,Z1380⟩,⟨(R u106 Z2180 106),Z5956,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2990,Z6896,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4306,(R Z7781 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5151,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),Z7124,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7377,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4540,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5469,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),Z6715,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3818,Z7581,(R Z323 u39 39)⟩,⟨Z1220,Z4788,Z1220,Z1220⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5678,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2813 u39 39),(R Z6819 u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u12 Z573 12),Z4043,Z7688,(R u12 Z573 12)⟩,⟨Z1409,Z4892,Z1409,Z1409⟩,⟨Z2213,(R Z6028 u64 64),Z2213,Z2213⟩,⟨Z3038,(R Z6979 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z931,Z4351,Z7824,Z931⟩,⟨(R u93 Z1528 93),Z5186,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6440,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,(R Z7157 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3635,Z7496,(R u12 Z161 12)⟩,⟨Z1128,Z4584,Z1128,Z1128⟩,⟨Z1848,Z5528,Z1848,Z1848⟩,⟨Z2661,Z6745,Z2661,Z2661⟩⟩,⟨⟨Z354,Z3860,Z7614,Z354⟩,⟨Z1304,Z4809,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5721,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2844,Z6841,Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4151,(R Z7726 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1427 12),Z5090,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2240 u111 111),Z6148,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3066 60),Z7019,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z972,Z4404,(R Z7847 u64 64),Z972⟩,⟨(R u93 Z1580 93),Z5336,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6500,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37449 ok37449)
