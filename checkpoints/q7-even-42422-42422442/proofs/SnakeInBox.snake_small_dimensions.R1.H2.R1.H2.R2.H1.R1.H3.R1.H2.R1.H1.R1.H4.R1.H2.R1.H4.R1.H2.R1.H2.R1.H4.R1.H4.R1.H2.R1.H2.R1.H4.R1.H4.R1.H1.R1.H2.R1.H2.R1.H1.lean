import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 6124985643284297842702) (lf 57349)) (node (lf 8191210140077751713934) (lf 1116988376039227438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933))) (node (node (lf 40133315338245) (lf 3260711) (lf 6125057705276382412822) (lf 40133315338245)) (node (lf 7046897701) (lf 963886874261880899) (lf 7046897701) (lf 7046897701)) (node (lf 117111478853765) (lf 109963242962996) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1044931880975925296) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3162467) (lf 8560226089090658467876) (lf 96217938927759)) (node (lf 97318524510351) (lf 7822239221555506102288) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 123158724870216) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 1130537662861443182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645553156100) (lf 864780749122306076) (lf 1099008059235991608) (lf 10182981059645553156100)) (node (lf 134702322458773) (lf 9150539909450900865052) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1062934733338279944) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 8560172030501967134728) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1335435) (lf 3260675) (lf 747675607227482126) (lf 1335435)) (node (lf 319523) (lf 1144013272338382900) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1062934734277804054) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3359031) (lf 7674638250666331865110) (lf 11476770955)) (node (lf 26941055131685) (lf 1117010363385823299) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 7896107283534492270646) (lf 4899528773) (lf 4899528773)) (node (lf 15369543845) (lf 127553751547960) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3162487) (lf 936839987327336486) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 7896161305839299887120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 139651667968076) (lf 16040730767) (lf 16040730767)) (node (lf 7986913395) (lf 7231763262812585050120) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327047) (lf 1144003926019784732) (lf 1108015258624950342) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135254360342678) (lf 792710503452598284) (lf 135254360342678) (lf 135254360342678)) (node (lf 9150697582724241866934) (lf 9003074032256896827400) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 8560226076996030562318) (lf 9463472261)) (node (lf 1026919682631049378) (lf 918839888039215168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 1044925283906158628) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3195205) (lf 747687702794911780) (lf 95117487743109)) (node (lf 130304007577771) (lf 16643981379) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 139650191573046) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 1130533261996294212) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14026940559) (lf 702640711203520528) (lf 882802288551723056) (lf 14026940559)) (node (lf 106114751766673) (lf 7895981168451274506268) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 139652339056726) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320661) (lf 6493992579054663139336) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7896026205551422750854) (lf 1144003926154002462) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 1549304248956256328) (lf 1071941932861472780) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905708437736) (lf 9076473701182937939980) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 7231871355800711905300) (lf 1543626759)) (node (lf 1035927981061849222) (lf 963880277192015907) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3178833) (lf 936838887815708708) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 7379472327789397770256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 9150593972437638709312) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1130531063778312272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 1008885487811190800) (lf 9003056039848619868208) (lf 10134659219)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1130485978969063432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513076) (lf 792708304966385672) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020038606868) (lf 1116987273641484332) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 136350046027806) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 882782497342423052) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155655) (lf 8523817057) (lf 7674521152677973508110) (lf 155655)) (node (lf 1581215) (lf 1144009971319988270) (lf 1581215) (lf 1581215)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3375405) (lf 738672806958759958) (lf 110510650499207)) (node (lf 7046832137) (lf 14227767363) (lf 7046832137) (lf 7046832137)) (node (lf 8412670172896167502018) (lf 8265105214304626065460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1071953478740197424) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3309929) (lf 9076734923155465437220) (lf 11745222795)) (node (lf 131403519221927) (lf 9371765723749927010320) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 138551887888456) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 5239505895649074839560) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283283) (lf 954852741669879836) (lf 1062957271447289924) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 123155772080156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839151127) (lf 1098963530357309448) (lf 5839151127) (lf 5839151127)) (node (lf 136905775440087) (lf 9076680864566774104072) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 792711603501269006) (lf 7158066364012550996100)) (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3359035) (lf 1107967979624529942) (lf 1155085)) (node (lf 26941055082509) (lf 15033720928) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 112162400469046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 130852286480440) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 1107976775717552166) (lf 10035244958226898321416)) (node (lf 35737416622125) (lf 123154966773776) (lf 35737416622125) (lf 35737416622125)) (node (lf 130855844003982) (lf 123159530176596) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 810737553727979550) (lf 9076870070726705397868) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167561) (lf 76969572261900) (lf 5839167561) (lf 5839167561)) (node (lf 991351) (lf 6493893502061884063756) (lf 991351) (lf 991351)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 1368103) (lf 1008911876090232867) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 9298023799943902789678) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 792724804284579878) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3342661) (lf 9002758795676143108132) (lf 112711552868493)) (node (lf 130304007577765) (lf 16913031292) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557309112516) (lf 9298059838636526469184) (lf 127557309112516) (lf 127557309112516)) (node (lf 136355080093924) (lf 1130538759554515012) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 1062946276330897456) (lf 114908697043081)) (node (lf 105564995960976) (lf 7084333436405832597532) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101206673) (lf 9298276029010826690656) (lf 15101206673) (lf 15101206673)) (node (lf 134706483601589) (lf 7674584199774221926408) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220745) (lf 878297596391964716) (lf 1220745) (lf 1220745)) (node (lf 66524816023605) (lf 7896161313535881281566) (lf 66524816023605) (lf 66524816023605)) (node (lf 778315) (lf 738668406630473742) (lf 778315) (lf 778315)) (node (lf 16712122600) (lf 738667309400621068) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 792714902975676436) (lf 4764917767)) (node (lf 2617548809) (lf 954875282128011340) (lf 2617548809) (lf 2617548809)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3539285) (lf 1107975676205924388) (lf 25840603766799)) (node (lf 61026184060967) (lf 9371720687753653223440) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 138551351017536) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 13087408144) (lf 936856480001851448) (lf 14161207443)) (node (lf 64324987412517) (lf 9371810766343270563868) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704818709) (lf 792718755695558664) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040562678857908) (lf 8560081958509419560968) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12684861581) (lf 1144008871808360492) (lf 12684861581) (lf 12684861581)) (node (lf 1564843) (lf 7084333445201925619756) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 1071933684510556172) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 8389599297) (lf 7231862345302922264590) (lf 1204357)) (node (lf 1843357) (lf 954870335466537012) (lf 1843357) (lf 1843357)) (node (lf 8389107741) (lf 7822338316140471222316) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1130500273559961622) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490004101) (lf 3506477) (lf 9076536757075279380502) (lf 13490004101)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 9298167918430513791028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1107982275759226928) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3309933) (lf 7231916401692590342182) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 7896107262643771342864) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 8265096220299510841420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 7231754255613330292744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925125) (lf 1008895937198424092) (lf 9002947964452679057476) (lf 12147925125)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839052823) (lf 698136016963354636) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421687) (lf 1071931485487415304) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 882783596854050830) (lf 2483101701)) (node (lf 3557072901) (lf 1008913531129298998) (lf 3557072901) (lf 3557072901)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 137999715598372) (lf 1827031) (lf 1827031))) (node (node (lf 42333143965709) (lf 3506491) (lf 936831191234428950) (lf 42333143965709)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 117659958689846) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 138005219033144) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 1044926379994955814) (lf 10035389090457605734408)) (node (lf 35737416622097) (lf 6641539521041959993372) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7231790284410349322248) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 954852741804097566) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161190) (lf 7896026205547059920926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120885321) (lf 1130511268005314572) (lf 8120885321) (lf 8120885321)) (node (lf 991349) (lf 6051198665889813790732) (lf 991349) (lf 991349)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 738671707447132180) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 12886237248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 7896125293534955274286) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 137999849816102) (lf 827459) (lf 827459))) (node (node (lf 112711552966797) (lf 3260743) (lf 7674638258362913259556) (lf 112711552966797)) (node (lf 130304812884133) (lf 1144052854756982908) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557309112456) (lf 8265096213702441074752) (lf 127557309112456) (lf 127557309112456)) (node (lf 136355080077512) (lf 138004279394374) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456905) (lf 900799095143686160) (lf 882802288686039088) (lf 11879456905)) (node (lf 3557187603) (lf 9371729701549977747484) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229187940496) (lf 139654620758136) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641205973) (lf 6494001586253917896712) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 221203) (lf 918828887084204067) (lf 221203) (lf 221203)) (node (lf 499763) (lf 9371900839435329765406) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 6494001588452941152268) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 1044916484390191124) (lf 11208302727)) (node (lf 7046832167) (lf 13691543628) (lf 7046832167) (lf 7046832167)) (node (lf 46734412161093) (lf 7822239241346715402292) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 96765278093360) (lf 1925315) (lf 1925315))) (node (node (lf 9961376916589078724614) (lf 3277145) (lf 8707745998485074772004) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 7895990169053459496976) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1071984265065775208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 1144003925214478352) (lf 114354578571320) (lf 29139004465171)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 882790748243132424) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 882780298319167496) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 95669054717996) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 85222083723284) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7674728317161321299980) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 8781388847497343172622) (lf 1204359)) (node (lf 1843393) (lf 12080144436) (lf 1843393) (lf 1843393)) (node (lf 16980123837) (lf 9150503889449974857772) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 1130511268676403222) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3506479) (lf 9076545764274534137878) (lf 1006739467)) (node (lf 15772000427) (lf 14362001443) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 139650057355316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 10402447416) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 3309935) (lf 9002803832771928522790) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 7822338300747308433424) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 9150593979034708475980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 6051171642093026263048) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 9076861041537218084932) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1130484879725854732) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 8707800026287440527368) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 882783596988366862) (lf 4630618117)) (node (lf 99517413499013) (lf 1116992774085738550) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 90168208441380) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743115) (lf 3440961) (lf 9076861016248450646038) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 1135030264486920288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130517868833275972) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956873) (lf 3383707) (lf 9002947947960004640806) (lf 9731956873)) (node (lf 4362477585) (lf 9297870667660967264284) (lf 4362477585) (lf 4362477585)) (node (lf 53331750363153) (lf 9150593984532266614870) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 9002677715489687502856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 10603749406) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8265006123018195828766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967241) (lf 1130517865075179532) (lf 8120967241) (lf 8120967241)) (node (lf 991337) (lf 6493929530858903093260) (lf 991337) (lf 991337)))) (node (node (node (lf 1006706695) (lf 3162391) (lf 9002749779680795328532) (lf 1006706695)) (node (lf 127005875298439) (lf 1144019869408149568) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 116559910174766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 137999849930790) (lf 942147) (lf 942147))) (node (node (lf 7527046286980976582794) (lf 3244363) (lf 9002803831672416895012) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 9150287701274697891856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 8265105220901695832128) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 138004682096710) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638247921714299016) (lf 954852740864573456) (lf 1044931877553094704) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 7822239228152575868956) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 698136016694919176) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 7674593206973476683784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 123155906297886) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1044920335231418382) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 792710503989641228) (lf 2056435) (lf 2056435)))) (node (node (node (lf 747680011046158471) (lf 3260709) (lf 1044916484390305812) (lf 747680011046158471)) (node (lf 3825606693) (lf 1135019264605519939) (lf 3825606693) (lf 3825606693)) (node (lf 97926681115943859833552900) (lf 105565196386356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 96767425691696) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3391835) (lf 1062939679261245476) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 7379508356586416799760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 9150539933640156676168) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 1099008061853302892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 135247849635896) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 9150503880653881835548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 936833943771676680) (lf 121510330671253) (lf 121510330671253)) (node (lf 113038991888536552793096246) (lf 1062924286098341896) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960982613777399822) (lf 1008901984982138926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056347) (lf 8264961094718503436332) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1130517865612050452) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678942) (lf 1107962482066505740) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 8523849849) (lf 666610813934665742) (lf 90117)) (node (lf 1302685) (lf 1135002774548742190) (lf 1302685) (lf 1302685)) (node (lf 4362575901) (lf 105564659515436) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1071941933398343700) (lf 6241755165) (lf 6241755165))) (node (node (lf 4899086345) (lf 3309863) (lf 6493992586751244533782) (lf 4899086345)) (node (lf 7046733833) (lf 963886881576763476) (lf 7046733833) (lf 7046733833)) (node (lf 125908377247941) (lf 112162266251316) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1130531061630828592) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671497359) (lf 3309923) (lf 8707800041680603316260) (lf 10671497359)) (node (lf 131403519221931) (lf 7896026197850478526480) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871749) (lf 9150593976835685220424) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 1108016360619688046) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312403) (lf 864776894858919964) (lf 1108015258624950328) (lf 10537312403)) (node (lf 846776247694688404) (lf 8265105201110486532124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098995421161226388) (lf 1130533257969762312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 8707745983091911983112) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7231871352502177021966) (lf 1597579)) (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3424567) (lf 8560081966206000955414) (lf 13624254603)) (node (lf 26941055131661) (lf 1135024762163740739) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 138004279394360) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3252619) (lf 1044926379994841126) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 116557896908816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 9298276018015710412876) (lf 16040845455) (lf 16040845455)) (node (lf 16577896691) (lf 639585918575034376) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 1144000075715338268) (lf 9003056057440805912656) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 9150368773764572102686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254830145686) (lf 792718755963994124) (lf 135254830145686) (lf 135254830145686)) (node (lf 9372058511608756486326) (lf 9076861008551869251592) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 9076861011850404134926) (lf 10000343173)) (node (lf 1026915284114751620) (lf 954868685058244672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 1062939682415673380) (lf 6510321745) (lf 6510321745))) (node (node (lf 112709673787525) (lf 3227973) (lf 7674593222366639472676) (lf 112709673787525)) (node (lf 130303739125925) (lf 16644595832) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 7822320312737077985344) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1071964473856475204) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 96761721323568) (lf 114910844559503)) (node (lf 105564995961004) (lf 8264916049926136627228) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027432081) (lf 136354475212896) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 738665109437841416) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237141) (lf 1144001175226966046) (lf 1237141) (lf 1237141)) (node (lf 66524816023607) (lf 9150485867354883948574) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 136905708437736) (lf 6125057699778824273932) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 7674593213570546450452) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226315) (lf 3211601) (lf 1044925280483213348) (lf 25839664226315)) (node (lf 1433647) (lf 7527046280379342618640) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1062963871671484496) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 9076861030542101807152) (lf 12013707411)) (node (lf 31339638579237) (lf 105563585773596) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 738675560167014408) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 7231916385199915925512) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10478164998020038606860) (lf 1135001675037114412) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 138549069316126) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1098963530759962638) (lf 1826971) (lf 1826971)) (node (lf 139104664527069) (lf 936825693676175372) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523817025) (lf 6125057700878335901710) (lf 77978150488493595035746308)) (node (lf 1843359) (lf 819754099167117364) (lf 1843359) (lf 1843359)) (node (lf 8389107765) (lf 7822320301741961707564) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 747682760361295894) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004103) (lf 3391789) (lf 7674584207470803320854) (lf 13490004103)) (node (lf 7046897673) (lf 14228676692) (lf 7046897673) (lf 7046897673)) (node (lf 7822338331541218279556) (lf 117659824472116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1130534360165761072) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3178861) (lf 9003074047650059616292) (lf 10671480967)) (node (lf 105015240155279) (lf 7379562399781945344016) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 139651399532616) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 6124949611188743929864) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312389) (lf 954848888547205148) (lf 1071964470836248644) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 9150593952646429409308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054855) (lf 1130537656016338952) (lf 6376054855) (lf 6376054855)) (node (lf 136905775440055) (lf 936823494653034504) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1089541) (lf 3350935) (lf 792711604440793102) (lf 1089541)) (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9371954890327439704108) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 792723704772952100) (lf 15101321431) (lf 15101321431))) (node (node (lf 15944059559947) (lf 3391803) (lf 882787995034877974) (lf 15944059559947)) (node (lf 59926672416805) (lf 15033172035) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 116560447045686) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 138004682096696) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 882796791127900198) (lf 10035389073414974177288)) (node (lf 26941189365777) (lf 136349106503696) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159822) (lf 9150593983432754987092) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880243) (lf 6124985639985762959368) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044239291965446) (lf 819744752982736926) (lf 9076897093423981297774) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 98966650126366) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885333) (lf 85221546852364) (lf 8120885333) (lf 8120885333)) (node (lf 8121147449) (lf 639588117598289932) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 6493992585651732906004) (lf 11074117765)) (node (lf 3691372583) (lf 1008911880586788928) (lf 3691372583) (lf 3691372583)) (node (lf 17114325175) (lf 9371810776238875213870) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1130500274633703462) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293049477) (lf 3162439) (lf 792723698129174564) (lf 95118293049477)) (node (lf 103915728511117) (lf 17046986878) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362699776136) (lf 7822338327135587500096) (lf 114362699776136) (lf 114362699776136)) (node (lf 128108541542600) (lf 114359611818054) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456909) (lf 864780748316999696) (lf 1071953475719856176) (lf 11879456909)) (node (lf 105564995944592) (lf 7895990175650529263644) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 9372063005305799114848) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028069) (lf 8560027915313891016712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10067542152) (lf 810742501865848876) (lf 10067542152) (lf 10067542152)) (node (lf 8120639541) (lf 8265096195010743402526) (lf 8120639541) (lf 8120639541)) (node (lf 1007711) (lf 738668412469018638) (lf 1007711) (lf 1007711)) (node (lf 16712106216) (lf 7674584201973245181964) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 7674638249566820237332) (lf 4765048839)) (node (lf 7046750245) (lf 963882476215304259) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3424599) (lf 882795691616272420) (lf 25840603750411)) (node (lf 61026184060943) (lf 6715398548333900709904) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 139650862661696) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 1130538760359821392) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161436819) (lf 1116982327450206224) (lf 1044942872669356088) (lf 14161436819)) (node (lf 31339638464533) (lf 7527172387765978988572) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 1130500272620437512) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 8707655911099364409352) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 810743601377476654) (lf 14832345229) (lf 14832345229)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 1098955282677432332) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 8389402689) (lf 738668408912248846) (lf 1335429)) (node (lf 15100780689) (lf 1008905283517022260) (lf 15100780689) (lf 15100780689)) (node (lf 12953559221) (lf 7896125292435443646508) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 85222217941014) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490069641) (lf 3359023) (lf 6494001593950499291158) (lf 13490069641)) (node (lf 7181033515) (lf 1144030864524427348) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 9371954894725486215220) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1130538758212337712) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3342701) (lf 7674638259462424887334) (lf 1187857)) (node (lf 131403384971431) (lf 8265042144118633463824) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 630578719320277000) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408773) (lf 1008892084880957468) (lf 9076734940747651481668) (lf 14295408773)) (node (lf 34638441930775) (lf 138548935098396) (lf 34638441930775) (lf 34638441930775)) (node (lf 7986667543) (lf 1130481581190922252) (lf 7986667543) (lf 7986667543)) (node (lf 135805995245751) (lf 1098953083654291464) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 936826793187803150) (lf 4630585349)) (node (lf 29140078338053) (lf 12215148598) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309039) (lf 8264952088618760306734) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 882795697320525860) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217707533) (lf 3350935) (lf 1044917583901933590) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 1135030259721961507) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 9150548930943806783542) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 107762541969476) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3506557) (lf 1062940778772873254) (lf 79724190736521)) (node (lf 4362477613) (lf 7084261378811794538524) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 138552693194836) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 666607516339306504) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546503) (lf 1008895937332641822) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161174) (lf 8264961087021922041886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256201) (lf 85221546967052) (lf 6510256201) (lf 6510256201)) (node (lf 8121131113) (lf 6493920523659648335884) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 7674584206371291693076) (lf 13221798021)) (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 8265060175009817395246) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 882796796832153638) (lf 942183) (lf 942183))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 8560081973902582349860) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1144052852273938499) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 116561118134336) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 129752774836294) (lf 1925227) (lf 1925227))) (node (node (lf 14026940553) (lf 900827137522073616) (lf 7674728336952530599984) (lf 14026940553)) (node (lf 7717953587) (lf 7822230220953321111580) (lf 7717953587) (lf 7717953587)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 747672308692598792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286299) (lf 918828892922937388) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 8265105202209998159902) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 85221681070094) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 747674507715854348) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 882786895523250196) (lf 10134610055)) (node (lf 3825524745) (lf 13690830915) (lf 3825524745) (lf 3825524745)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 138000520904752) (lf 1925283) (lf 1925283))) (node (node (lf 9961448974183116652550) (lf 3293529) (lf 9002893903664964468772) (lf 9961448974183116652550)) (node (lf 91276186993368266130636814) (lf 95667175669776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 7896161336625625464904) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 1143993478645571600) (lf 127550328717368) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 7896125283639350624284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1130511267736879112) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 74771488768008) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551816850382935736334) (lf 918829986596020270) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056371) (lf 7527082324569524437036) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 137998641856532) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 8560172032700990390284) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 9002749776382260445198) (lf 1335431)) (node (lf 15101075601) (lf 13087703092) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 9371864818334892130348) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 1130517865746268182) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 5033271307) (lf 3375413) (lf 792716001547780118) (lf 5033271307)) (node (lf 11745452171) (lf 14362632278) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 8265006136212335362102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 16844898360) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3482023) (lf 9076590809066900946982) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 7896125277042280857616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 9371954907919625748556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 6124958618387998687240) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 13087506460) (lf 1044949469739221062) (lf 1237015)) (node (lf 30239992635415) (lf 94568603549726) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830145746) (lf 738675560435449868) (lf 135254830145746) (lf 135254830145746)) (node (lf 135805189939383) (lf 9002947931467330224136) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 8560172033800502018062) (lf 2483200005)) (node (lf 125906229502117) (lf 1135007172595253302) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 100067235512366) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 137999715713060) (lf 17114587295) (lf 17114587295))) (node (node (lf 112709673787531) (lf 3473729) (lf 6494001601647080685604) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 1144037461594194016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 9371954895824997842998) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 1044942876092203076) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 3473791) (lf 9003074048749571244070) (lf 97316511015049)) (node (lf 106114751783085) (lf 9371657643955939688476) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632368042000) (lf 9298167937122211463254) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 112434528969722038816768052) (lf 6124994647185017716744) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 13087522846) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558581) (lf 105563719991326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 1044920335097200652) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 991289) (lf 675616913677795340) (lf 991289) (lf 991289)))) (node (node (node (lf 1543577607) (lf 3211543) (lf 9076536755975767752724) (lf 1543577607)) (node (lf 819750800901554310) (lf 1144019866924638272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575601) (lf 9150539919346505515054) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 936839992360697894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3375437) (lf 9076590807967389319204) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 86871082516496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 117660629778496) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 138005084799046) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 963849490866397200) (lf 1107982273275805744) (lf 1204243)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 698139315229851656) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 8560036922513145774088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 9150593953745941037086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 792710504929165324) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9002947938064399990804) (lf 1122313)) (node (lf 3288637449) (lf 1144026466477916236) (lf 3288637449) (lf 3288637449)) (node (lf 117111747322053) (lf 9298023803242437673012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 138000521019440) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3539291) (lf 1071946878650204196) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 7822230214356251344912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 9298113886230101524552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 1130537662727225452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182981046450943836164) (lf 783712101566103580) (lf 1044949469739221048) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 7896161312436369653788) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1130517864806744072) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971785714155574) (lf 1098953083654176776) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 86441664369572064459407374) (lf 1008913530592428078) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 100067101294636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 8560226075896518934540) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 6051207674188580175886) (lf 155653)) (node (lf 10671595665) (lf 1135002771931029550) (lf 10671595665) (lf 10671595665)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1130534358286712852) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205138888510980100) (lf 3326247) (lf 738672806019235862) (lf 9740205138888510980100)) (node (lf 3825606665) (lf 1008922875703066708) (lf 3825606665) (lf 3825606665)) (node (lf 117111747289221) (lf 116560312827956) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1062946279485440048) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745239183) (lf 3178857) (lf 8781587017975575740452) (lf 11745239183)) (node (lf 105015240155303) (lf 100065222246416) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 9371954905720602493000) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 1130538762373087342) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147925139) (lf 918823944650850332) (lf 936856480001867844) (lf 12147925139)) (node (lf 1098981675319574692) (lf 117658213859356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653250196) (lf 1071941932593037320) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672215) (lf 8781532959386884407304) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1335443) (lf 3293443) (lf 8560036925811680657422) (lf 1335443)) (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 9371909854331165917228) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3473719) (lf 9076590800270807924758) (lf 11476787339)) (node (lf 24741897609229) (lf 1144031961552699459) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 129752774836280) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3277175) (lf 1062940778772758566) (lf 44533509398541)) (node (lf 1450033) (lf 117657408552976) (lf 1450033) (lf 1450033)) (node (lf 130856783577290) (lf 117661971955796) (lf 130856783577290) (lf 130856783577290)) (node (lf 16443662547) (lf 7674485120582419595272) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 774708756708950046) (lf 9076861048134287851600) (lf 10256632915856606773254)) (node (lf 93696104730988573316399126) (lf 6715425577628246376478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 792710508485935116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 5534662810227242549260) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 6051207677487115059220) (lf 11074084997)) (node (lf 1026919682161262724) (lf 954870336271843392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114341567) (lf 105564793733166) (lf 17114341567) (lf 17114341567)) (node (lf 794705) (lf 1071946881670430756) (lf 794705) (lf 794705))) (node (node (lf 95118293082253) (lf 3260741) (lf 8560036937906308562980) (lf 95118293082253)) (node (lf 103915728511141) (lf 16912769148) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 109964048269376) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1130534361507938372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 936845484885475376) (lf 9731940489)) (node (lf 97318457409680) (lf 94568469331996) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101206729) (lf 138553498501216) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576213) (lf 7231862342004387381256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 1144021518340046878) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 112160789856286) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 1130538755796418572) (lf 761931) (lf 761931)) (node (lf 16712122612) (lf 6493992581253686394892) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 8560036929110215540756) (lf 4764852231)) (node (lf 3288653861) (lf 13422362691) (lf 3288653861) (lf 3288653861)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204103) (lf 3244369) (lf 1062939679261130788) (lf 17043571204103)) (node (lf 26941189349415) (lf 94567664025616) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 9371954901322555981888) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 1130533262801600592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 10939924496) (lf 9076897059339120836656) (lf 14161191059)) (node (lf 31339638579221) (lf 9150449837458353291292) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 747682759421771784) (lf 5704933397) (lf 5704933397)) (node (lf 9150688575524852891828) (lf 792708305905909768) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 85837127663780156267462668) (lf 1135001672419401772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 139648580960286) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 698140415546802196) (lf 1728715) (lf 1728715)) (node (lf 139104664527037) (lf 1044912086343680012) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 8523620417) (lf 6493992582353198022670) (lf 1106053)) (node (lf 1286289) (lf 864790095440904244) (lf 1286289) (lf 1286289)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907717) (lf 3440941) (lf 8560027923010472411158) (lf 9731907717)) (node (lf 10920940892388130586632) (lf 1117009263874179139) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 8412634141899923931268) (lf 123157382692916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1098975076504469552) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 3195245) (lf 9076861023945032040484) (lf 11745222791)) (node (lf 131404458762415) (lf 105562780467216) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 9298276015816687157320) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648378493627318318) (lf 6493884492663606050824) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12147990677) (lf 954870333855924252) (lf 1107993268392083524) (lf 12147990677)) (node (lf 1098981675319459988) (lf 9298167905236374257692) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376054807) (lf 1107970729612066824) (lf 6376054807) (lf 6376054807)) (node (lf 136905775308983) (lf 1044909887320539144) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7674638246268285353998) (lf 872488965)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 136350985551916) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1130500274499485732) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888523) (lf 3440955) (lf 8560172038198548529174) (lf 24740957888523)) (node (lf 59926672416781) (lf 15033983072) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 9371900852629469298742) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 138005084799032) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 8560172046994641551398) (lf 10035389090457605750796)) (node (lf 4362477615) (lf 138548129792016) (lf 4362477615) (lf 4362477615)) (node (lf 130856783577230) (lf 9298167936022699835476) (lf 130856783577230) (lf 130856783577230)) (node (lf 16309182643) (lf 6493920521460625080328) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 135801968320663) (lf 9150395795362336374814) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 137998104985612) (lf 6510272585) (lf 6510272585)) (node (lf 8121147497) (lf 7674485122781442850828) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 738671706507608084) (lf 13221601413)) (node (lf 3154436103) (lf 1008913531800387648) (lf 3154436103) (lf 3154436103)) (node (lf 12819226783) (lf 7896107279136445759534) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 91263223513115) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3211591) (lf 7231916400593078714404) (lf 112710479093893)) (node (lf 130304812916909) (lf 17046683715) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249731208) (lf 112163071557696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 138002668585030) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940557) (lf 900799095143424016) (lf 1098975073886732336) (lf 14026940557)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 9372081019704308629600) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028053) (lf 8707601867903835865096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 237595) (lf 819749701120606252) (lf 237595) (lf 237595)) (node (lf 8120705081) (lf 116558836432926) (lf 8120705081) (lf 8120705081)) (node (lf 680011) (lf 747682759824424974) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 8560027917512914272268) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 882786895388934164) (lf 9597689991)) (node (lf 3825606695) (lf 1008918477656555596) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 139649654702126) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 96760781733915) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3178841) (lf 7674728330355460833316) (lf 25840603750407)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 9298276011418640646208) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1062977065811017832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 1062957271447273528) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 7822320292945868685340) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 85221278416904) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511283) (lf 8781442887394336833544) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 1107962482066391052) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1597573) (lf 8120967233) (lf 7674584203072756809742) (lf 1597573)) (node (lf 1581201) (lf 1008913530995081268) (lf 1581201) (lf 1581201)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 137998776074262) (lf 16980353229) (lf 16980353229))) (node (node (lf 900799099506311300) (lf 3408175) (lf 747680006213517334) (lf 900799099506311300)) (node (lf 11745468587) (lf 1008923975214694486) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 136351522422836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 107762541953080) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3162479) (lf 8560081975002093977638) (lf 9346855575561)) (node (lf 131403384938639) (lf 109960827043856) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 117661435084876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 7674476113383164837896) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295670933) (lf 1008913529384468508) (lf 9003056050843736145988) (lf 14295670933)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 1107960283043250184) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1044913185855307790) (lf 1409392645)) (node (lf 55528894341157) (lf 12214362166) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 90164651393051) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3375425) (lf 1062931982679851030) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 1135030262339436640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 123157516910646) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 138001863196740) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956877) (lf 3539325) (lf 1107976775717666854) (lf 9731956877)) (node (lf 3288702993) (lf 8264852999531353325596) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 139652204838996) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 7674512142180183867400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 100066161770526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967253) (lf 137998105100300) (lf 8120967253) (lf 8120967253)) (node (lf 66528306077753) (lf 666609714423037964) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 8560027921910960783380) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1130511269750145062) (lf 843843) (lf 843843))) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 8707655926492527198244) (lf 7526974222789667537028)) (node (lf 130304812884109) (lf 7379400270195359711248) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 138004547862598) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 918823943845543952) (lf 8560172052492199690288) (lf 114910844559497)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 698134917183275016) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 7231871349203642138632) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 117658348077086) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130511268139532302) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 7231871351402665394188) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 7674728321559367811092) (lf 11208351879)) (node (lf 7046897703) (lf 13691805772) (lf 7046897703) (lf 7046897703)) (node (lf 97926681079912863791333380) (lf 100067638165556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 882802294390292528) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879765196810) (lf 3342681) (lf 936838887815823396) (lf 9961448981879765196810)) (node (lf 91277957943850287122169894) (lf 9150368766067990708240) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 8265096218100487585864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 734173611149213724) (lf 129749620408376) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 8265060165114212745244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 85221278531592) (lf 134704470319253) (lf 134704470319253)) (node (lf 113039213253971786519593046) (lf 936823494652919816) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10551960965571011592206) (lf 954858789453594670) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1400987) (lf 8264952087519248678956) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 85222083837972) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 936825693676290060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 9076536752677232869390) (lf 1597575)) (node (lf 1008911880251736208) (lf 1116991671687995444) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12685058205) (lf 8265096202707324796972) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3391797) (lf 7231916392896497319958) (lf 5033287691)) (node (lf 15772016811) (lf 14362001475) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 114359611818040) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3195253) (lf 882796790993584166) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 112159850332176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730827) (lf 136353133035596) (lf 16040730827) (lf 16040730827)) (node (lf 1144045712696983726) (lf 6493893499862860808200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650327059) (lf 1116978477548462108) (lf 1107999865461932102) (lf 30238650327059)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060220809366) (lf 747682759690207244) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372063017957968363734) (lf 9076734907762302648328) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 936826793187917838) (lf 4630683653)) (node (lf 125905692565637) (lf 1144014371850010678) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341855) (lf 9150404811357684154414) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 936838892849070116) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3547567) (lf 747687701855387684) (lf 95118293049483)) (node (lf 97318390292645) (lf 1144037463741677664) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416009) (lf 136351656640566) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1130531062973005892) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3506559) (lf 9076861025044543668262) (lf 114908697059465)) (node (lf 97318524526737) (lf 7084324429206577840156) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513254010118275088) (lf 136353804124246) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 112434676557187076642734132) (lf 675614715594063880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 1134996726899245086) (lf 14429905047) (lf 14429905047)) (node (lf 3825655861) (lf 9371810767442782191646) (lf 3825655861) (lf 3825655861)) (node (lf 1549304248285167688) (lf 1062934733606715404) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121032761) (lf 675616914617319436) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 6494001592850987663380) (lf 2617319431)) (node (lf 1035927981531652258) (lf 918844280247222307) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559217) (lf 8265105211006091182126) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 1130517866820010022) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3457357) (lf 882795691481956388) (lf 7527046286980976582788)) (node (lf 8707709976289488486540) (lf 6420241635954756255760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 9298122889031309770816) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 138005219033158) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 8560226095687728234544) (lf 1543675923)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130484879457419272) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 8707610875103090622472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478020865789331144716) (lf 13087637548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 9298167906335885885470) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1062934733740933134) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 7674638245168773726220) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1140924423) (lf 3326245) (lf 9003074038853966594068) (lf 1140924423)) (node (lf 7046832165) (lf 1144026463994478659) (lf 7046832165) (lf 7046832165)) (node (lf 125907840344261) (lf 7527172400960118521908) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 936845489918836784) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3318163) (lf 1098968476817080356) (lf 96216999387271)) (node (lf 91277957943849737030778894) (lf 98965710602256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 117661166649416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 1108015261108060268) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981059645553156114) (lf 810737553593761820) (lf 1062963868517138488) (lf 10182981059645553156114)) (node (lf 134702322573477) (lf 8265096193911231774748) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 1044920334828765192) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 882780298453483528) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12819095695) (lf 11678277678) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 9371765739143089799212) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 9076861010750892507148) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 90119) (lf 8523849793) (lf 6493929531958414721038) (lf 90119)) (node (lf 1302673) (lf 1144009973803499566) (lf 1302673) (lf 1302673)) (node (lf 4094074925) (lf 9371810775139363586092) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 738675561106538518) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907719) (lf 3457321) (lf 7231862349700968775702) (lf 9731907719)) (node (lf 7046897713) (lf 14228414548) (lf 7046897713) (lf 7046897713)) (node (lf 125907840311429) (lf 9371900851529957670964) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 1130533260654116912) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3211625) (lf 9002947946860493013028) (lf 10671480971)) (node (lf 97318524477583) (lf 9150404794865009737744) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 136352864600136) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 918820090991370268) (lf 1044942872669372484) (lf 14295408787)) (node (lf 1098981675319574676) (lf 9150548916650155622428) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 9002893888271801679880) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1597587) (lf 3318163) (lf 9002758783581515202574) (lf 1597587)) (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 123156845821996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 82468070162454) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 15033172003) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416071) (lf 9298059833138968330294) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 138004547862584) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398537) (lf 3309943) (lf 1098969576328593446) (lf 44533509398537)) (node (lf 3288719405) (lf 9150548910053085855760) (lf 3288719405) (lf 3288719405)) (node (lf 122059750981774) (lf 9150548947436481200212) (lf 122059750981774) (lf 122059750981774)) (node (lf 16443662515) (lf 8559928836122088685576) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 783715955963707422) (lf 9076861061328427384936) (lf 10256777031044682629126)) (node (lf 135801968418983) (lf 7822230222052832739358) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272597) (lf 1130500272888872972) (lf 6510272597) (lf 6510272597)) (node (lf 8121147509) (lf 6051171644292049518604) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 6493929535256949604372) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 963875884313002048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 9150449847353957941294) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1130538757407031332) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479126669) (lf 3293509) (lf 8707610890496253411364) (lf 112710479126669)) (node (lf 97318390243469) (lf 16912449603) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 9150485886046581620800) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 1130537660042870852) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97316510998665) (lf 810737552788455440) (lf 1044931877552980016) (lf 97316510998665)) (node (lf 864788446912544912) (lf 9150359765465805717532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 139653010145376) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 738665110377365512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 783720904101576748) (lf 1237129) (lf 1237129)) (node (lf 4362543157) (lf 9150503881753393463326) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 1130485979371716622) (lf 1007709) (lf 1007709)) (node (lf 136905708437736) (lf 738667308461096972) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 792714902036152340) (lf 2617434119)) (node (lf 3825524773) (lf 13423370312) (lf 3825524773) (lf 3825524773)) (node (lf 680003) (lf 9371954891426951331886) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351))) (node (node (lf 25839664226311) (lf 3424597) (lf 1098968476816965668) (lf 25839664226311)) (node (lf 26941189316623) (lf 9150359758868735950864) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162635) (lf 136352327729216) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930162339885) (lf 1130534362313244752) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013723795) (lf 9664225296) (lf 107756837699640) (lf 12013723795)) (node (lf 29140480991253) (lf 9298023790048298139676) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852433477) (lf 1130494775062216712) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 7674638242969750470664) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10537312397) (lf 1144008874291871788) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 9372080983420424912926) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 1062926485121597452) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 738668407972724750) (lf 1138821)) (node (lf 1581213) (lf 918833290969448500) (lf 1581213) (lf 1581213)) (node (lf 8389107757) (lf 9371846803936382615596) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 792718756635082774) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499205) (lf 3457325) (lf 9002749780780306956310) (lf 110510650499205)) (node (lf 1400875) (lf 1117009268907638868) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9150593965840568942644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1130537658700693552) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3244397) (lf 792724797640802342) (lf 11745353871)) (node (lf 131403519221903) (lf 7527172381168909221904) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 9372062992111659581512) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 630578718380752904) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295474325) (lf 963856087936163868) (lf 8560226106682844512324) (lf 14295474325)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 1130538755527983112) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421719) (lf 1062924286098456584) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8560081961807954444302) (lf 1409359877)) (node (lf 3557138469) (lf 1008906383028650038) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 138550008840236) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 90170355810340) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957921293) (lf 3473723) (lf 9076680872263355498518) (lf 24740957921293)) (node (lf 59927477723173) (lf 1117015863829921888) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 135250333057080) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389090457605750792) (lf 3391869) (lf 936839987327451174) (lf 10035389090457605750792)) (node (lf 3288719377) (lf 139647641436176) (lf 3288719377) (lf 3288719377)) (node (lf 130856783528078) (lf 9371954912317672259668) (lf 130856783528078) (lf 130856783528078)) (node (lf 9224480056519836713138) (lf 666607515399782408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 918823944785068062) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 7379517371482252951582) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967255) (lf 882790748511567884) (lf 8120967255) (lf 8120967255)) (node (lf 8121147449) (lf 8559928838321111941132) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074183301) (lf 3358995) (lf 7231862348601457147924) (lf 11074183301)) (node (lf 56628540203047) (lf 12885426211) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 109962840309806) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 91269867438118) (lf 942181) (lf 942181))) (node (node (lf 112711552835717) (lf 3227975) (lf 792723699068698660) (lf 112711552835717)) (node (lf 130304007577741) (lf 17047249022) (lf 130304007577741) (lf 130304007577741)) (node (lf 127556839309448) (lf 9371864829330008408128) (lf 127556839309448) (lf 127556839309448)) (node (lf 136355080093896) (lf 127553751547974) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 114910844559501) (lf 900809545336029200) (lf 1107982273275691056) (lf 114910844559501)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 138555109113976) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104933028021) (lf 9002749773083725561864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 11511308769138242404404) (lf 9150539910550412492830) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007699) (lf 1130494775464869902) (lf 1007699) (lf 1007699)) (node (lf 1040507) (lf 9002749775282748817420) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 936830091722686484) (lf 10134560903)) (node (lf 3288653833) (lf 1008918479804039244) (lf 3288653833) (lf 3288653833)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 96767425577008) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 8560172045895129923620) (lf 81604190059559036492267526)) (node (lf 61026049810447) (lf 7527055287578597376016) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 1134986279256612880) (lf 1098986069003108408) (lf 1220629)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 137997836550152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69827109511223) (lf 9002803816279254106120) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1130500273425743892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 882782497476739084) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 8560027918612425900046) (lf 1138823)) (node (lf 1843345) (lf 12080930868) (lf 1843345) (lf 1843345)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 882790749182656534) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3457327) (lf 7674593214670058078230) (lf 1138699)) (node (lf 11611234443) (lf 1008923977362178134) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 138550545711156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 138001863180344) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3285391) (lf 8707655927592038826022) (lf 26939175854093)) (node (lf 131404458745999) (lf 9150485859658302554128) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 8707493781512778776584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 10940022812) (lf 9003074065242245660740) (lf 117110136348821)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 666609718919331852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 8560226073697495678984) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 1098956382189060110) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 90170355925028) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 9076734915458884042774) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 1135030259721961539) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899512329) (lf 9150593966940080570422) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 936856485035114564) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3359103) (lf 8560226090190170095654) (lf 97316511015053)) (node (lf 35737416605713) (lf 86871887822876) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 123159664394326) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305913909) (lf 8707529810309797806088) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708439) (lf 10940039198) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220062870) (lf 9150404802561591132190) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120868937) (lf 936833944040112140) (lf 8120868937) (lf 8120868937)) (node (lf 8121131065) (lf 6051207673089068548108) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1105927) (lf 3293461) (lf 8707601874500905631764) (lf 1105927)) (node (lf 127005338427527) (lf 1135012667535679552) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362543153) (lf 8265096203806836424750) (lf 4362543153) (lf 4362543153)) (node (lf 843811) (lf 91269867552806) (lf 843811) (lf 843811))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 8781442902787499622436) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 85771570872336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 9298113881832055013440) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 130852286480454) (lf 7449960523) (lf 7449960523))) (node (node (lf 14027202705) (lf 918841536031588368) (lf 936845484885590064) (lf 14027202705)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 747672309632122888) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269907) (lf 954857689941966892) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 9150548917749667250206) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 137998239318030) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 9002758782482003574796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 7046750217) (lf 1117004865827602499) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1130511270421233712) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879765196806) (lf 3359067) (lf 1044925280483328036) (lf 9961448981879765196806)) (node (lf 91277957880799342247591950) (lf 9297942718657935556624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 116561655005256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190509573) (lf 774708756574732316) (lf 134148203790392) (lf 46731190509573)) (node (lf 93091568025198314593337364) (lf 112160655638556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 137997836664840) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213253971786519461942) (lf 1044909887320424456) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10551960982613777399830) (lf 963865983540813870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 137998641971220) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388959) (lf 1044912086343794700) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 6494001589552452780046) (lf 1204363)) (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 116559775957036) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3424565) (lf 792716002487304214) (lf 9597722763)) (node (lf 1417261) (lf 14362894422) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7822320307239519846454) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 138002668585016) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3277173) (lf 91264163184678) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 9150503874056812068880) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 138552156323916) (lf 16040845521) (lf 16040845521)) (node (lf 1990771) (lf 639585917635510280) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371475) (lf 1134992876326379548) (lf 1062977062656868422) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1130494775330652172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363702) (lf 8707908112678497615880) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1044913185855422478) (lf 4630814725)) (node (lf 810742502000967812) (lf 900825489529700416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 7527136368864564609070) (lf 12953575607) (lf 12953575607)) (node (lf 6510338129) (lf 1130517866685792292) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552835723) (lf 3178821) (lf 7231871364596804927524) (lf 112711552835723)) (node (lf 97318390292621) (lf 16644333688) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028745) (lf 138550679928886) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 734172510832263184) (lf 9076897053841562697766) (lf 11879456911)) (node (lf 106114751783057) (lf 7527046286976412385308) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027432137) (lf 138552827412566) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 6125057697579801018376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 8265042151815214858270) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956272712) (lf 1130533258238197772) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905775554793) (lf 7674521151578461880332) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 747678905762365460) (lf 4764803079)) (node (lf 1035923583015338118) (lf 918844288233209928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624304816) (lf 117659421818926) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3539277) (lf 90164651556900) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7084324422609508073488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 123158187999296) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1044949473161969744) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 1008895936393117712) (lf 8781695110963702595632) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 7527136358968959959068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 698140414741495816) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513108) (lf 9002758780282980319240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164980977407000588) (lf 1116987276527599660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 9371954882630858309662) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1071941932995690510) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 8707655913298387664908) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1140924421) (lf 3162407) (lf 9076861015148939018260) (lf 1140924421)) (node (lf 3825508361) (lf 963886879429279828) (lf 3825508361) (lf 3825508361)) (node (lf 112713432342661) (lf 7822320306140008218676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1130517867491098672) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3514795) (lf 1107975676206039076) (lf 9731956871)) (node (lf 97318524510375) (lf 7379517363785671557136) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 9150548940839411433544) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 819744752848519196) (lf 1098992666072973368) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 116558702215196) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 1130531058946473992) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 7674728314962298044424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14966841503) (lf 13087653934) (lf 14966841503) (lf 14966841503)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1062934734143586324) (lf 6241820701) (lf 6241820701)) (node (lf 1148555359906676926) (lf 6051198666989325418510) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p37596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc2e052f58daa1baa979c1e701a94bc636486cf0d26132a977c15d03514bb6090811521a24054975c30724294ba6335866d00514b9e287848ca5cb18c42f752e38d561c32970d2b3220a4b7e3559256a5bb1adc36452db8efa19e296cc05f25694b2e39383fa87570e9c1d583fa8007440400190e0a58b016c96549198d5a4b12001c27321861adc00190f4908f246442392d4a5af23f449352d58d1e1b22969c6b50d914b461138260a59f1a4c365492192562482966c83501094b2e01985a32593492c04248478d6e125e861827321c1000e02f846304e60a1486190d1044e097c95982e3060e441480a86ab092e232c467892b124620cc4238085000603ca48cd10312324382962c05f08c616449628498a58f233492c40a18092052c0f380a1057e034a95bc05f256e0212962c8cb11a224ac48b883310ba021400281a8a587007c06d4919a1ea017c2318273050a430c86882270d6e097c95982e3220a1b54355849711a623f448c870ca48b158c92252c18db21bfa952d2a50df549162b3856b21da491482952bf90c621ba95ec29d07f5492e92588c0a57707b40cc477b8b7e20343bbc77b0ca61dda95cc0330b454ade41d88b311aa496295ac4630d5a163c24c52b386124852958c05103954abe16582bf07f54ab68f088cca557177c28852a98cde1c72953d25724822412952c66f0ebd168e23086890ace11da24ac463092916862d085dd0b454a8e2ab859ea5430724829529f8ad211da94cc839253206a294ec031005a3f2a94dc4630932069c94cc38d11a120e6356859509310ede47e8838876b0ed41f383b6a52f018404c800aa52b248c423438d922e21721c4c38d07be0e22949c6310b3547ae22791eaa5231304947c6930d8d4a362ec85d308961ff2945c78710ad1da6112804b047d1d8e26c85268e0b1da433087628e031c1432f8700911f246c447528985220be2943c6a1048d15ce2b985eea50b1b6438e5283813e034a940c7230ec149ee22383aea4f319dc0145277a4ee49e493d527f8cba49f632f871ca4f749dc8bd52798f6e468a5bac0b316e949de3de87b322fd49d604f8110a4e7027c06b5271a39a0fec395835ea4df1c8c3b2526d844e098e35e826289fb110427e526b88d2181c3048490914724a445152698f3e1e741d6859ca4cf027c06a526583b2074c06a52638ab21cba930c8cd24bf24b448e525d84520a5c014525b803619e292cc6b124af118c24b525588c601ac24c491f922e247a929c35507f5494611386bb0cf1493e3168526a49b01b4052524b925a20d2924d24111c1491e465892b1065239e49488e6a48b014424752438d661b228efc21f23be08da23ac46108e9124e2318492a48324ac465523f8bb617b4289523d8fb21c942f740a5852a0294088523b8eb61faa3ffc1b70c6a080206ec63b08a21ffa06cc0d9001e037291cc537025948de307847b0a2548d63eb86330f321ff2919c4450fae1df43fe52318eae1d1433c47ed8fae111431787fd0d72106430587ed0db2488a2e2c62f245913f614a833b063d13e627c85c509f948be3ea86110e9a1fba916c7d7088a1ffa416c82d10e148ae6a188031a8d48a666f8d47100e3512913c6150fd9489626f87db0c6e1c3c3ff83e90dc1488e3ea87eb0fda1c8c34b8678903b002c40e881aa4431f5c3be87fd0bba1cba90fc44f100148763498488a4371a54365485788961fea413c82710ad15de2b885770bdd486631e821ca42f1adc1305215844e1adc12f521386ba0fea5bcc60f0a2d208e41188f10b792d1e5738b7901662d1a908c45d069520063eb8800a41711a4905520f88d208940298028a41b155c2f7520b892214fc24752098ac616f28ecc6990a1a12426f0c60f0bdd0006004800123b1214e4968852922b24ac48a4ddf9bc2377c2f752078d42014c24648c791fa231a8ecc17f23b216f243ec16307f520ae415887c814f07640535205860a0bfc1fd5203816202cc5a25201922e23c2832c56920c947fe30484d90a82144a8fec805185d47ee3eb87fea3f31f5c13186bb0d7a20028fbc6bd04c147d61138262a3e71cac33c51f1830e064c01451ef852a0c7a8f6c60f0afd47ae3eb86370e361ffa8f4c6090a96144a8f3c41508bd210646189231081215648b8854921f248c48751e59a8a1be461351d9a3b2214a8f1c7d50fd9478649688c091d7243c49188c2911724c4445482d905a23aa8ead1d5177a083c59d51d5841247528efc8c711fa21ea8eec5bd23b723048ecc92d11dd475e44f892910c947561018b688ff71f5c3fd51d3918224b448351d18db21bf2368c29506351b3e367865d0da124ce4188932a39f1ae43cf51cd845208ac1fd51cb852a0b728e4c7d508461be43f7490188562402417c82f109a04b28e3c8b710c724c4431489d926222728e2c46b08da17ba4a9c953129e00a2067c0cf04720b7a8e1c35523830a5420d83faa37f073430281e092030d3c1d1487f925621fa40cc8191202196a44bc91b112d224e49c8892a37b155c2c0492f926224ba8ddc8b510db24e443651b9927a21d647f8874926f24e449b51b788360b62418c83110d146d60e680af03c630660968b1f90c624c44254ae7963e30640588ae6963f02bc05a8b1ea36707342fc840303c146c60e78623085e07da8d7c6e107ea17ba8d6c4df0a49) (ReplayFast.packedGroup 6 0x194035900aa1db142424650e1805219ac12f50d18aae166a861c1ad005132ce42188be800732cc0e38002a11701c4113830704bd000e845800300d243d2170c4e10bdd0b6e16d83e105c1414e4068c98a02b168c7e5d1db0b813d2609d8110962f12d458b490d807a2c5a47fc6d90df520e634c883890d3111c8e1485d90d20f6c47f88b0800732cc0e480029037136428b42618c66487a001c00321c2243487a800321c212ac82986a708c632cc11380711e92422c0ae85911036126488488d10d7a245c42e92ef071e09827a4c1c7196538fe11383ad23ed206e231881a9c7b20744664cc98bca1692659c0031e920a2c8704ca78c722c9e26c8524962f1184340929e95ff07c410e4927a38e1162460c463118115e691e85ef02d215822b9c5790ae511de2308476923b107c1fd426380ee089c1d6826292331a9c92b490d84ea430a478c1090051232e303864a9183164424c48a78d4e4a9a442c71b243d20de34886ca8007438487a888500063d2403890c30d620884036901500de422c02b846322020e5445386b30d6a441488482f10b2a20da453c8a721e9000e87a84ad000522a6496890c910b43d4001849d095a12847a490ed008e22140a88094906f20dc1284885a202438486888a70d6e2212453d10100061284876849d259d221613690c28a5b13642f745298a52177c296488381e6210e495884290b30ab434284f325e920de44288b311aa126a3cec09701e506ae49c88a907b5000e00181ab22011dee0ae86cd8ad200f40bf464f86060fea282c56b0b79125e316864a879f1c8c3ce41aba1ea06ac03890c30d624384037908b072a118c02b888285971a3c96041e78c9a495a0d5cf49035601dc24b41ab9e92438487a800d0032005c71f8e3d211606ac36681130396132c2c8869304e6430c03a864f202a1e9408d811521a23f2c0f380a101a6035416582cf08f614140cc8361106e442496c839911a6232c47e892b114e249c476877b079d20de35b801b003a1efc1d5838504ba1cac18486e10cf1206e2ca839925311b3687a908b1e92438402b801b001a005c13990c30d6e072c2c886cd0f4a0a148688495119623444958917106623b442e80850b7e001494e863d034e06a40f3814b03e20e3c069821d06760972366cf4904e6430c327c6b725e113f620f838283573d2487090f50c9e072c96b90f52116164408980570036003400b86b700ea405408d811521a23f2c05081e701aa034c16582cf0d9a13f488485a125b20e644688ca1122e094c42e8c4d01d206aa27ed1030d6e38fc71e87bf0756489c883825d0fbe0c2427e8ca707823322366d1031c7e1b343dd8691244e441c3ef8d0c8c9f422c02b801d04e6430c35b864f0d9a1e9440d91070f7e44241cc89189037164423192450b7a23bc47888ed125a245c495891d11a220dc42c8499010a193432980050e760ef40d4464f8d261a4487692c5220d1616230864e8007000c7a491010b0a071c87090f51182422c40d859100d213148768b172541206e1c783951035230697390e1022601a404a8013008e010c876905311821e9457f90c30b221adc130838f10bd230608980950086414c02390ed002601a423185911182430c1ca8b178f76217a460c6b704c21b341c7867b25c119463c683b48b0b000c7a491010b0a194240dd0c3044e485a2c2c1c71035160e2c185d50b09193e2b4803d0b7a23bc479892d11fa230449384770c9e1de247ac41505ad206e87a908b1036164487084c521da01a43d28b1721860e5447a4b17903643d48458591098a43b436180690f4a089c130838f11eb4a8442fc15d0ad206a42de885f116623d240dd08b21ea206c8618affa1c20e54358806908c6220e2c8849911a2245c42e81a902ba4a8240dc6b7044e098484590f50b22220c588908b0d6e089c130838f1035220e3c685a0903701a423181c9028a04e48298fcb202a16440ae80350352216c42e892d122e206c46892970cae1262328d101000619447a440ef8d6201ac110846301320b9c94b8829104a206c45988fd125a23544418845093209440d180ee891f11a42474651a1c243d457f864d0cf64b74861806b0f7609b486886c924861ad48829109072e163c328908b162e2c9c0de8b06962f01ac0a3813b1f96405404c82f124ae2c2e0799295119d2bfe97392c71f96438487a8463033601a494790c30d620e5457f84c521da164401c8499119a24b446085a3220e1a4436486b522120ed42d087af19652bfe87092ed012a2c5c57f804307960f3457c8b0b06aa104c1c152eda18643840a8826d21a14b1e87090f508c6010497c90c304da43440a38095098a43b4976908b038a414c01e856908ee2304496806b258d4bb60358463072a4bb297cd2e7251f43d435b822704c20e3c94790ed08c601a4976c59125c24a82973c1c721154a3e35b84c5251d4b8601e856902ba11dc0d488bf060b24ac42c4003a2020c1400148478bca166a182d0e1060a4b847e54305a1c2211c87a805f022609cc14290c3060a4342970d2ed25af09cc861483988d2013497346518ca2193c326859510720e6446992d70ef11dde26c852a860b1adc1138261071e4acc882921505fe0c143d292e111a623f449392f92212163c3bb52f99c7e38f41d383ab255e48423bbc7f30eed4bde4608569125a)) (q (ReplayFast.packedGroup 6 0x4a5e2b485bca49307242de85691ffd421e2e091db08e514ee8fb92490a7506960d38393098a12740d290c1217e01940e390810b2212544689201039216f443fc569209106960d38393093a000c0d29087038e07248fb88d124024a5c2c8887ea52f41142b49296a54f15a42395087834e12748fb88d1071a018c262904f838e07249539087209e4bb62c892eea5d71a44973c6b50f7e1b220d2c1a707261314875849d034a000a96fc6090c954a3e26c8510834b071c84481c921be41441ca81a487270e4c9475209a4022342182d2b50b1e0c121c9c1a70992011c24e80030726431486080650d4e495c46892412402241496c90c70d32071c840859125be04647e1850f2412124296fd0c10b22054459252d78c8a000a1c9c1a7093a4b5c87190f723ee23441c68063038e072484690550b220e4a96cc67d0d814b5e0d381c7093a000c13a90df210a47dc2c888d1240221fe32285be860b234490085be834b057401e8569252e1184031822111de23b48f0881d060a21fc23b81a50c9a03ac12852cf91622182963d2f711654b1645f8472a54f421c1ca90dca5431eec865529f8c0e15fa0cfc19f103932ce0798cb308e54a76924853c831306240b6529b8d1211da94cc63908920802943c047236b1a4c2464c7f8d061f7c39e49178d521ac487b4393872a4bba0d3c9170726072463f91b50726071c48b81c9034e05140208fb718fe411484091f7119a4784943908f8d261a44843908f007a168a63fd28721be4144349869121d6160c1c48c7f21f9406e842908104da420a1c9c39300e2406a848c58f21210e4e48b81c703920e4c947d00f202e09d48054393872642148da90de87270e4c94791b521814a3e030839504ea43dc82a91f70b2243fe468838d25dd0e4e1c9908ca037069c02081450129249605180d4922f000c48b89249f6f01c404a43cf8d6a1efc1e74fa78d664b3a6e5c2270d764b44014835b02d924c649890e3217a09c48654dc98c9a11d2530d2ad0931069e0e48003034e24940e3890d21da15fc49c81c91b9246d48758fc914c241426e4cfb7210e4114530c4ef0ad233ba49cc4d90a2524b6038892a8c7f16442c990fe872709d484041a7838e24b47d389170006069c9479016834f40146e48dcb008e404c23180690b221a9c5308499119a23441c69201127218fc32181c91ffe403c0ae803525de1ef40d3881d072616f404d81f90aca254643b85d0927316fc2dd87b30ac624e2496d28f008e0724496890d21da18b43b1848d09161a742c0492d922e011c0e3800312a224b4038809502a2406c8dac59119f9406e8469085050e420a496d1b50232026480d81512532431449690bca53301948fb88cf252a03cc17390cb04ea434a8dacfcd1f8609d47e3501b8c8a2c4a4a8c1c921123f2486f905100c2046404c91b502ba00d44a88151203525464a68951103e235c29e4bc38d32206a5d7cbaf078a2f0a94bc6450b81245e48b928f8d264a1e4798528a4d31adc36552638c7608025dbc62f0c95245e48b800289bb13740534bad9c6e38ec2f7400b871a002a5d2cba5078a0ef45d64ba5976e0f2c5d241e783ce11d292cc68f0d95491686090df04da433a91dc11f02323f1291ac817117d489e80d90dea3f31f2c39187c898ff15a41b78c7ea36b138c27784f121d643e48d7c699091943b62ee85e50a4d406e867828721ed24e6247869d203524c649690d304da4312496c275050e42ea495c30912531aec12f49258962129c875490d8ba62432491c62d0ec5246e42a800a922f12ec25390f6921b175c2934579a38a15e2077c11701dd240e35e9268920301a494d48fd881a46d247dc22723f123e63ed91ae91ef11a487648f38d661b2a3f6c7d5247517163f685c483c307340f041f3839e07ca0fcc1cf03f11f863e687e0846f087c11b41e3839a078a0f2c1cd03c907760e681dc83bf07340ef447388c211ca23cc46108f122f61dd890083f7073c0fd41f7839e07da0fac1cf03e9094611082508933118c24c47f58f9e1fd224dc463093522ce25a890c90ef22f443b486b917a21aa414c8b3105120ee459883a904b23f441248e591fa23ca469c8fd11a5237648d88dc910f246c443484d9236213244fc929113d22be49888ae904324c441048b1927222c20afc93902bd228649c88a091b3245c49244d79246135a46bc92311c920fe496883e915b24ac45648179256205a32dc9030cb5174647d85d0916323dc2e848af91f2174226bc8d909ad22b646b84d687b722c41ed48ab915a0f6a427c8af07b5208645583da82bf213c0af400b9042002a40fc81f0015205e40b800a904b209400548299052002a90ec06525bd486e25692d8a42f089494352078fb2498a8fbc06b24b11ffe0ea87fea3b31f5491351c988d247628e1c4692439442635b921a82db075c0b6472f8fb21cba3fcc7d70ff11ff63eb87fc84bf089c12f425d844e09720f7c1d303dd091e1128246848b08941224241844a0902121c2250485096e113825a891711a4245449188d21242370c7db0dc11fae3ea87ea8fd31f543f447e78faa1f9a1afc22b06bd15862368560847f089411f420183aa08023f7c7d50fdd1236234848c891311a42444e3f80ee38fa442c6371109441e03a92eaa20b112c91a40dd8fae0372881c469240d440630a91c8a1eb) (q (ReplayFast.packedGroup 6 0x16442d0895d14c323548d3495d815213142639199234a13942778b1a91ab018c8b188c1850e460a1d5c49d00c6458c09291a511aa131c0e491a12332469c83f80690b2200e43538a61162d03be1d590b9039241fc0ae80352306022c048849d00c6458c77f8efd04f2443446091a710be4684077913c9183018c143916290bf1adc34a92d104be0914434824290831a84122464387d20b721d5c06322c6460c13c910d008a0254038826d2279018e031913d00e20eac42f815511aa190a1d5c063227a24b48d480710756410c8d08065243a233c94a88c11ffa02644ae91a5023203cc171825b071e071c42090b892bb018c89e807102aa23548cc81c920fe23047fe80350756410c49691a92342487446691e10ad22c5c23b91a70cf624a635b891b898e1b2a46ac04709860252460c3ab2086018c89e892d2352468490e88cd23c201c40e4907f0082051c04a885f098e130c8d388b32331217e031913d0756416a422c6a1048521061d5904300c644f449691a923424874468838d039241fc0ae80650b2206a2005c15d001606a22c4c2c70485018e0e390b92342072483f85890756410c03186b105aa1644468838d25de0e548c1482385aa16443cec82311a11aa60ae8099006a118c71e82d48b1316248d384ab234116262c48643a33212848d0463f807a11840ae891b0ef516262c491a502aa12741d5904300c608840e4907f008e1a4c2c288f70d9601bc7fe86a3234242e404c803508c605742c8882911aa126a2c4c4a72341146e318877687571454036813b075646642c291a7008e02548d0851b093a071c85c80690b220b54468838d25de0e3c8c18275227a0c1c12d43aba30604ec0368eff1dfa162488680450756469c13a913d21160c1c32e825b048609141aa82c5057a0fec21f83488757011431f849d220e131c34a913d2342469412186b1058e3ff427783ab0a2b072483f43ab8756145445f463f827601b404a8045221a460c2c4c28104ce469c883913c8b0b011c26280948a371a8c354908b2279145692082d5038e42e2272c5150bae146a1d5c03d254d0c4e49c84d90ba6149217fc3150d7647d20d3c315125106962c89090812f025c8098097034a069c24e82ff20321aac0e3900500d2164416a88d1071a01c40e48fff201e4bbc1c7839925a21af480e42ff88c601c424e86bb25a20e3c0e481c71ffe4014034859125de0e3446882d50c9a1a9c9709017098a404216ac069118103d639f8678813b1ebc2c24097834a210403886b725a20e3c0d3849d0006024c0e481c7012e046408f809d00ca14a4959908321fe412a04ec0710d6e4b441c7825f098a1274875905121be42248678461007a15a43dd806112560bfc42f90fb0b1a03d436b809d09ca22b49624097838e07240d380910126069442080710d6e097c17184c5093a025c294890d21da05ec2bf89691646372c27085270c5a169c594417b80ca12544ae88cf21da4a543ce8dca812f071c0e481a70122024c0d2884100e2131404b90de81eb3f240ae8e3b1c7238d471b838f10be18fc2c483ab07fa07a407a84e309da036416a90f881eb00f42b48473210e231432188550ba205ec43581e2812f422482890eb0d6e097c96882e3093a000c29483130f7615a401e806119663f240ae8e3b1c6e0e3c42f863f0756025c42291e110a611cc2d1847702fe13b487e867b06c243e43df87230fca1d8204bc1e901e603d404b81f101aa034c27184152432421a659c09909de32ca82ac43f08bd079e01c84ef03cd2386447884e83cf14f447188e123c249040f34841a102489c0328003034e1274264804720aa047c91d90d310821a9c92b88d12482480448292d921aa1a6428784910ac6071c2de859121052c2e032921d05d62c2a82ad2f1244e069c03281a50a521aec038849d0392071c9689055211a0e3c87fc59121fe1252978c1a7099214a491381a50d7601940d3849d0d4e495c4679295008e11a403881c9038e097c17180f3012e43b46e5529786aa0e0a924c6bd04bd489e8409226a48b15a482a50f5853a19e2847c5dd0bca14aa07bc4d909c24bca07ac0f7000e03d2840c1a520b701c44958528a0b3178c2f68526a09f15ec24850458cce1bea80dc63904012c8631f908890831ef48654393a3a61b020d2c393034a4034805826d201d14ee342809900720ab405b884108e90e4e0d281a70006024c0e381c912621314822901b072642ec82490bf023e15a42c88b208727069c24e81c7208a069480d81c91262131404991f70726233446891e12402164482789010a764a5a827d04b04da4132822c1a5248916ee35992d48727433413690dc834b06941c987bb201d0e4e0d281a7093a0e4c26285bb218242fc03281c72102164424a88cd11a2214c1c681c9217a41243bd83bf25dd16ee1c981a500c6069c24e90f523ee233446891e1071a48040d384c5093a071c0e4904f0f4a411484785bb0ace15a482690590f5e1a44969905aa11f16d49248d248a771e9400192f10a7613b482285bb0a5215a4921868f20ad41162c89091208a1ad484786c8a5e316bc2da8b219642492648690ed0afd43d63dd90de92031ac423180630442057401e881d01c224021c9c1a50f721eec87141a5834e12741c984c5034a402c809901121ea1ac40e390050b22126446892012491) (ReplayFast.packedGroup 6 0x4dde6db84f31d6d4dd69ba826504f635929bace2704de358a9b9d37304fa09c471353739c82099472f537187c60fd416e936d03ae07647319371005208949b9537187c60fd416e936d1cc64dc49b9c2651c854dc63318242a6df04f4088536d8bda075c2ed81d9044e00a423486630a324db46de936f0486390a9b7c4691d7e198c35d82a913aa13bc771827d1dda09ec36584c71b014db69b682ab13b94db6331936d055a27729b6c2431b354dae0eb81d91392271c01453698556366a3f6c611083e1fb23cec58f0f3a4ad29b3c0b503c54d96236859ca6c71a6434b857c9173228c45c53618fb61b7e36f85eea6bf08a41138318a6bb18843e781cd0bf222ba9adc5570afd4d6614d831ea6af1d1c3ac8678a6ab19a432e8764a6a717e49a65351866a4d3e0418130857717942ef859e856f0aec1e982b6999318c4664852ea69b103405781e2977b18843118bbca697136428c5349a31e3e5c252919aa68f450425b8f60a68b184c3a69343884a1faa988c61926214d060c68388a6771004194933a86431e1431987fc863b0c841f4831ca67f18c40d8859ea67b1e14442533b85220ae2996c79926594ce63179337889e47ea99ac6bd04b94cce39c8376a66310648f1532f80ea096a996c1bd07654cae44f8374a65318cc916532789c2029a992c69b04854aa633492a8a6470a841b953218e9e0e1298fc89905f14c7631b922ca6371a6c12053198f0e1ff244cc87511314c5e12582f2a62b0f641ba53138d3e1a6c3f75311884a478a987c89f11194c363a787eaa617138407d80a6a613094c93d5307869e0ef41bb52bb8c16108c317844b23c61ff48fd86ef25754c0e0609302a60b0a5419e81050e36113c18f5303817200a2980c355070d4bfe3a692f8a5fb177c28b52fb8d32123a97cc42325ef182c3f552f3832a16020fdc4350c4e068c3b881fb07464bc64518870a5cb1a7424652e184ba1c5429452c58d76097295dc6b924454a9e2ad816ca53709a488a524785ba0b5c34d8244a47706341c352398aae16721d0c24b0741489e17d88a5912e22928fac34f0496213c44b82f4a3bb48f43b251d387de0b628d7c5570af946a61f482d8a34f1ba45c951a58afe15f40b7873103ca475c1bc51a186d206aa8ccc1cd039e2cda8c1c34f0355443688684f6a2c7101c2fd80b502f2079289ec6b704b9443646e8866a1ff1a7c12050b98aae42562c0857d00a246ba7abc69504813cf605980e9065607e491c8f3b909a21ca02dc05b1e7a01ac0348f3a9e7b016c7ab80671e79016e02d805d00be4252844c569007a477423b50438d2a0114121491d8eca1d7c1aa891c85ff01d417f5011912e213a7ffc62f0ff9220e2b6929a80c7018c4418fff034f01d40d34ffd8356222415c406380c63ffa017c02f096e0c427d1c04b048503c6350908880c703c48b1918300c60a147d14e358e4e0d7a6e5c6370ff9210e02492ba8703013c34f83810489195e026848a833f1a84029849081e3410c44183090d76097c03b800d00c63e8c80891a108c642e40318fa300b238d48c1827f221a372c7fe802d013204540428835106649044219257092a03c432b819ea1fb18dc87d4e3580c63e8c24e84a51c6a1b2a87dc44b0ff942460b285609c730c1c71c508980a6123a843d1d308e942063468310a0ff1a4c260905b809a23da828c68d08e940762529256a03313043655013832a0e1a802c4db0dc13bfe1aa83b29c73050c1a24e358d264662441c0631f4638d480988831ffa012c71c488380c63e8c4419163050a460a441ceff234e00ac00688831fff44f40318fff1f45220e0318fa3220e485482182e300b2026408a8085110620ca77fc063200a3e8a71ad1a91c6a3ff477f901380c63e8c25691a090bf01dc42f4effa342018c7d18fc920863bfc808d1a7200b0a2c8c14eff80c63e8c77f9163220e44f47ffc27323053bfe0318fa31dfe3bf4137827b227a443403a885e9f9300b408a8cb29c7b2c6c92b4e3580c63e8c71a8e39a21a09fc8c14cb380b232ca71ad1831b97018c7d182850516458c8d382c70a2932ce90e8b1ba48e0212585c04514c31a7c12248d586aa111c1d948c18ba6167a077c41b239502260d8816c80c7298404491a111aa443407780630942129c8cc91a50a86440a031c0ef19662354886869501124684077811300c605148b18ffd01322c2c47991a88a2b1a54121408981de145446080ef01122354886804500c6458c77f8efd0a62132442f8b1a996704e482148c180c6458c26288c1234d25762ab92e491ab018c4ae91628a2b054c8d243118ad211da077c1c701de46820bdc041012903be18880ef1ffa01042d0817b11aa3edc89e417b893a42e42c8904300c205ec8d386a7093223348f08cb3234a130c8cc88b30a2932ce85c85912086018c8b1811f164905ee24e90b90b22410c0319163098e469408f85290d66235489e80710a52097c0e482e302f5235603188d522c50c46031916306222c6e89e88d584da460a188c31123410eae1ad83b2862301b40d391a901de3ff40208095093a027c85c80631dfe3bf403485910d56126446691e111aa469c262885f0d6e4664886825f0d1a00fc23a831109c6035c933842105b103be0779043075601b40319163012a0114886895d84f2460a1d5d1a1217203bc821806d0756)))) (q (q (ReplayFast.packedGroup 6 0x76401484691cea39e434081c9038e37b4707859121112dc60228b3f850238aa571c4b515c62cfa531c59114c52cfe24e84b5097639d473e8b1b8d3214ea571c0471ce929be36c91fa93a308e416b482b83ae076433a92788a77141c246408f9b4617b40eb85db03b2023c415802908d239d429d8e7d0a2613bc73e85e30bb6192c3228a6e8a77368c0ec81d7011e20ac014853b005e1a3c36586c91cf2131c6b4805f08d239d4250803907c6074c1f581d513a120ee3a687ea9057089c72482251c56099c737453b83ae0764974408f805e368c1fa83eb005620ac73a808f1ad212dc41d8ae30d661adc35a8e49063639e4748805d0a762c6658d921a95c735a473a84b70d1e0f8c0e983eb03aa1b2c3648e7900be27464e88085022627562a2845f0439274625b88351066478492092b924363a343df8e90918f14fc365483b905639d46d18e7d247e13bc73e85e30bb6192c3228d168e3f17b42f186b30a49023e017882b1cea01140218ded07c60fd416b8da303a6176c2f485690afe20ec73e923f09de12c438f8b7119de02bc0478b1890771a3c2f185e9098e1b2c35a8e791d22166c250858f19e514ee0ec81d5022604540888dd0805f275429d802f1cea20ae0238d6900a620aa017c53b1b463a144ea802b0bda074c2ed85e908de1a142798519118e0ac47158045009e35a46f6857f096e00bc2b488c916e220ec057808500be39e2463c5db0bda11bc28c853b1b463a1427989d507c60fd416e88c7009e37b42378eca918f176c2f6846f0a3214ec6d18e8509e627541f183f505ba1c7c6b4882b9c5609fc737471f9c56010c6f6871f06d639ba38fc3e307e22fca29dc53b13aa1c7c6c080451c8609e4752471f8a761c361428ea48a7727541f183f505ba17b42ed871f13a20ab429d80470a321c34047882b26d6231c75b9377024a2b8a463c4c704fa3aea415c2ad26d91c362f485db008e010c2bf85ed0a3201144e882ad0e1a13cc608882b26e237d2415c1d3167e0f8c1f8922e8e1b011c415453b87c60fd416e89d50e1a1c7c4e882ad26d214ec97184f326d635c4028929109c6176c2f491c3118e1602971c71f13aa0f8c1fa82dd13a214ec6ba82ad25c64dc62f685db08de128428c8c088a77275438f83e307ea0b744e893690bda176c9b8846f09e6146429d5371a6d635c4260929184fa35f229dc49d13aa1c3438f83e307ea0b744e89369055a14846ac81170a764a429b4c2ad07c60fd416e85ed0bc6176c28b8d7909e2192c3228c14a523074c59f83e307e24dac6b8822d00a2356c2408c11245f05e45f9c38317e527462f685db1aaa011c02280430a324da46cd827d1b7627449bb8d951b5e3b2e2ed85e90afe15a460849d19b2a36bc2ed85e9098e36cc2bf84a1122715a467b471f8e3e24461428daa8e3f1c344ea871f1222244c4e882890a4237624e8c28913a23aec0298beb84f639024e8c121094a14ea489c2891d9d24462f685db0a2e1c7c15683e307ea0b7460b84f105123b7a38fc27b0e3d23e625684bd1d95231e27191c30d660f8c2f183eb25221efc917845f0ffa30bc601880718611c7e38f8859850a09bc727471f850a1c3409081d703b2069c717920f221212746e98e950a7713cc29d470d8e1a0a146d58ea90bb617b44ea85e30bd223e41fa83eb17d60c6c386827b05120a144898519063e00ac009801507c60b74090871f10b213cc7594859855a0414571471f8e3e3aec342885909e6129448888c708e91c7e3558463055a1b5435b8e2f1d2a1a54342885909e619e448589d10e3e2062489c0531c5d1c364ea870d122611bc971d36b122b09e46b649138e1a35544ea8beb26e21b541718d7110b2242c48a92e31ae91c364ea804726e21c34415d36b04f23a52386c3f517d6275402293690bb617b4023851900861b54171802b07c60b742f185e91056366c42c890b122a1c343558bac905709e441584f31b5520ae34286d503a62cfc37589111226231c4158479046e05e46f85371a6e209e475453719b0a0114722536ba6d6014c0238d62a6d735c40228e3297d74dac5f593711ac64dd4144825f0d6e39029b8cbeb26d64dd413d827d04be1adc6be4beba6d62fac6cd827d04ca36ec90a8d9ca6df07640ea936e97d7176c2f689d5008e14641f183f505ba4dac9b4804717d64db47194beb808e09f41328beb09e63aec90a8e5297d72fac197808d15c54dae2ed85ed03b2075c907851913aa01141f183f505ba4dac6aa826f1b3a097c35b82891b754dae156936b26db13cc60b536b9ae209bc729825f0d6e0a2475d49d587c60fd416e937907c60fd416e89d526d2075c0ec937ea6d34dac9b48dbca6d70aa41568e4293ab4db41f183f505ba17b40eb83eb0bb607640ea8e851b463a2471589d50562145c28c84690052089c18d8e4926d60bc46e8854302214db61f183f505ba17b40eb85db03b24db47428da326e238ac4ea85170a3211a401482271c9219b4332826b20323a024eace2b0562075c0ec89d509e213cc73e8e7508d200a411386651c92123426182691ad14dc61f183f505ba4de29b6c3e307ea0b749b8936d03ae07649be82ad26ff27749bd537983ae07649bc537d9b3a09941388d9b0a2a36ea9bdc9db00514de612182250cc600a24eac1d703b2274c4ea8028a6ef4ddc27884ed1b5d) (ReplayFast.packedGroup 6 0x3ce00388e31aca01dc6af85910bc617a42ce8d55013202b402b8a5d04ae2b840799295119e126c24a86a7093a2bc692c8d7c95c316446aa8d6907ea0f8c52fc2dd1b020ab46114a5d800e01dc6af85910bc617a42ce80ad15e229746be84ab0a8e313252ec1d30bc617a400380770b3a357c2c88b4b015a2bc46aa83f507c6151c2a1910918a20b5c05a8bec91c739f46b442a98f0a166a056c0ad0552238c08b811b1aa9238e15480ad000e238c6aa8d9100ea09bc6ce48e3855202b40908d59000e01d405681211d6e0aa6056800700e201b415481171ba609b46e640ad800e0fd42f183eb0bd2368c0568dd1022a35a403780711c1e0c6473c859d0b22392470783eb07e2075473783af072a231e5d880e9186d02b603680751ad23924047c2731cdd001e0178007015a04f4047453b8cc61994014413d8d32011c261853a811f238c04788c7000e2974022813d011e0a1c13e8e2e94bb04f4003808f03ae0764014828713ab178c2ed85e90392071c2bf8df10b3a384c74a8e990ad223e62c88a82827b001c47c84a5027923e6471808f118f08941139372827b238c75d813d1b76023c00380ad0a42376408b85db0bd2054c0e4857f1bf615a4591413d827a0fd41f5831f118d04f64718dbb015a001c0eb81d303b204f447c8029012a14fc4b4899b016229d247cc00711c6023c0228e4104f23a82463c0ad000e17b42f188c691c702b4003802f0bda0fd42f183eb0d1e131c36586b30d6e0c6c463d36f0a5d20fe33186fe8e3f069c29340ad815a2fcc266c1a720b112a60229378894b075c0ec81e788d2011c01440ad815a023c5f981e726e5127e5878ad5016a2b820f3c02f0db20f8c1fa80ad05ae001c2ed868f0e3e0b2c91f86fd008e131497d883b0d8d02b62f685e30a4e02b4003808f03ce0aa66ce826d1b55079e0ec81d7044a01140148125027225a20b9c225008a00a2056ce5b011e09b474e4007894a001c6bc808f0bda178c292852704de069c72d4007805e023c59f84a5015a17b41fa81d707c6178c0ec800709c605cc6db81e70a4a149c16582d7241e37b40d382a909de09bc72942a99b664adc6ce41e783ae07648f4920f118d05ce00384e3011e2cfc25280ad005e17b41fa81d707c6178c0ec8d5509de35c490782d702e5001e017808f167e129405685ed03ae176c0ec84a91aaa35d409282a91ac6483c2898d7117e60b2c14f849f007214f40f388e3000e20fc05b42a9895212942f685e30a4a0f8c1fa822d05ae355404782a9005e2cfc25280ad0d1e075c0ec86b3059648fc23486cb08fe4dea254c4a511f2023c2528b3f015a075c0ec84a904de09ec6ce89d51b3512a6047827b011e4a4404784a5167e02b426681d903ae483c13784a91cad1336252808f1b6e4a74252808f1b6e2cfc056805f03b2075c907802d099a29748fb92571b92394a52ec1d903ae275690784a8899b017c96444a9899644220b9c2cb0a4902b62f681d703a6176c0ec8dbb1afa3b7c767802d1b6e12a4231805f13aa2fac1548e41044a483c28984cd1d762dac52e8a5f015a00a40278dfb259a478440e817308e52fae6dd8d7d1dbe3b3c6db89d500be12a401685ed03ae074c2ed81d904f63904112920f0a26133475d8b6b1812297c014804f047237ec63e8179010a492c23949d583ae076427789d51d75291639f872e90b31cfc3f544a5967e21646be808f1b7629140eb81d913aa3bc476786ab1afa04840168ebb094a017c71e49d5a41e2faa42cc859148a4da2463c02d006636ba42cc1d907c60fd442c82d7148a074c1f581d50282044418d89d522112166522802f1d2214fc34783f507d62164934831a90b3231c047921510b14da62f685e30a5d4ba61428e4ea4f30ca45724e9187c6074c1f581d51d2249e40a089d4a5c709ec948c2851c5d49e6017868f0dfe199c4638a45011e0fd41f5831f04de0a1412f8e4e9d2300bc34786ff0cce1b2a463c08f148a00bc3478e910e021bf433388c69d23361434783f507d62454748831b0d1e3a446b282e91ada0f8c1f5845f08ae311273ac3e307e23d5c73a93789d230f8c1f886b70d923d5c9bc874f1ceb013c1c34915922a358a522c02f148a3a443478e75258147a6018802d1b353a4659f808f1d9635f2522cb3f011e29147488ecb850a3a82748c6b3005e1b641f183f505ae1a6c11285e307d6176c74891e90ffa3b2c884853f0df61fac39f874f0cf248be00a8244a3d31acc34d86c89d970fd41f5871d0a420c62748c6b3005e0f8c1fa82d70d361b24359802f0db20f8c1fa82d70d3607640eb920f0bda074c1f585db03aa1efc22f87eb0df61b2c8f4854d043939d635988c6948b023c59f802f0db20f8c1fa82d70d3639d40ec81d7241e08946b88d7d0d6629140148679009e356c36485691d223ade73e8d649d231e946ba92d1034e1e046ac8d8d00ca1e72522c6b303b2075c9078d710d360f8c1f585db0bd21b246b68e910f7e117c2be8d8908ae159c5224e919aea178c2f48d8d1d1b166c2c78a9e9cfb09b46b64e7583b2075c9078ded1aea12846b84ded896e12b47594db7824e04846db4bf38bda178c2924b7184fa358a59fc08f05120a1c6b64ae38db24942047c08f1d0239bc571828b1ad12b8e0478e811cde2b8c1128b3e95c7023c7408e6f005e2b8c5b887bd03ae)) (q (ReplayFast.packedGroup 6 0xa047524037805e390c13f8ea4805f3b4c04080451b02017c006804b005e36f40158037001612742678173010a04546ee9107161d05ce040800b008a00dc26786951d7e013c6ff85691b02017c015849d106a20cc8f092411106486c77c8efd05ce4b4a040c0810702002c24e81731dda2b847718ed3098e360402f80811bfe00dc75f856905ce17a42ed857f0d2a0f8c752849f1dfa1c8c8f1875e893f1ebc3ce42e78f4a1efc3ce8062810305cc776800b15c23b8c76984c71b02127401b8ebf1df24ae445f924124363bf446292010ace3a943db82730b7a398c2c8808082e7089401b8ebf0016075c2f185db0bd207643868d811da605cc77c857d0ace0b9c04581c5005238849b288f885cf002c3868d8102e600dc75f8ed30d4e1a04112849d03ae0f8c1f881d91bfe00f418888bf24820b54710806f0052198c1c3824482e7002c76980371d7e1a0424e8ea50f7a0e046ff908904ea163c2c88e631dfa020671f8e20806f2b84771800b09863604260870d1dd9002e0b9849f0016377403689008017127c0b9800b1c4201bc480400b85ce3afc0b9800d15c23b8c00580371b0200c40168e431b7a1a8447b403780160b9c75f8173001a2b8477183f507c602040a481551b7a0b7401b8ad88103002c4a6849f05ce3afc5708ee3022602045318d811b7a00d44a9400b95c23b8c56a8d810016054c4a6c94d1da6066c73185e307d60fc42f4859d1d4a0ebc2c883951605002e0b98ad51b023b4c231894d1cc608841738ebf00ae2b84771811314c636f404c81c91d4a37fc2c8839500152b564a6819b02e6037c03d8078929b127c0b9807112032fcc769449f85ce3afc0b9805715c23b8c24f8d8100da01c403781531bba398c7698e2114c6072411086b11b7a1aa46ff449f85ce3afc0b98ae11dc6178c1f583f10bd21c34776907f0d26127c6de81152032377435b86b500e6398c7698063077216947108595073a3282386c28b1d49127e1738ebf02e600345708ee320fe127c0ab8b14893f0fd41f18e8505ba09ec28a8e4285cf05cc4808e8505ce01c43868d8085cf24047428e631812398c4808e85093e05cc1fa85e307d617a4036806f1bba0c647698e210b3a0b9c2c88c4c9203127c0b98ae11dc6178c2f48157129a3604036807100de37747318ed31c421674358859105aa2c44466890112a707246ff494d9d4a2bc4731828b04fe3bb48848e42893f1284769417397623bb463e8ebf096a05cc6de8bb11dda00bc6288c7d1d7e254c6bc8ddd01321a0401c84610bb617b428c83f507c6074c5b68d81022a127c56a894d05be013c11c8dff15f205e40b8847700b248d25b6c95318fa3afc2ed85ed02e614646de83f507c6074c2f48043008a15fc6ff82df0ad22db467780b5181535e60ec81d502220c1c731827704d636040228e4292a731440b9802f17623bb40ec81d512a604441838e6304ee35e24a9cc7d1d7e2ec47768ddd12a6128c769495398a205cc6de81d703b2254c08a8d79812a360263ecc7d17623bb40ec81d7241e390c2348029044e09ac7314c7d83b2075c9078e4317623bb402382831b013146628817395c23b8c0a68ed317623bb45708ee303a607640b98d7901a60b1c721828318f935e6020804b1b020a0c7214a63809a1424932417397623bb45708ee31b5e142475f84a315c23b8c6d785091d7e138c5d88eed07ea0f8c0e985e30bd207646bc8d810082034c0e382d91c42167453181729af31a0435380331af211d26d7c3f507c6074c0ec80d501b2012c16c4d7980be22fc920901c98a300bc57081571dc52ec65708ee31762314463ecb3f1b0131465d88c511cc609bc1348e851c86012c163937898a32d2c3868e8497633b4c5708ee3005e2d2c7318bb123ee23340ab91e115e2360404a8585039200ac0228ebf1bfe42047214bf3895a36025d8cae11dc600bc2568d8102aa16142508ebe969717b42f19107256614ba59fc14902f52b862f685e30a62149c5708dbd16963a1409b8b3f1c8614c45b5806d1b0201d45d84b6b8bda178c0ec81d516d604425a5cb3f15c236f429883f507c60c9416c81350bda074c2ed81d901b2034c0268510967f2b846de85310bda075c0e985db03b2012c5a58e6317e6483c288926501b60b1c7428b3f026630261378d8097e714c42f685e30a4e2b846de804b03a607645f98e85026e0b1c0694bf380da36045a5826f1cc52d2e29885ed0bc62d2c03a8526969714c42f685e30a4e2b846de81d9009614c42ed85ed03ae483c288813524c92b8629880a9169637745708e6300ea2fb40174ae195c22bc46c04bed80ea2fae4958bf2976309a47314ae19696377429885ed0152178c0368ae1005e2dae187852482e7075c0ec81729697037c59fc53120b12c3e7318af184e63a92573c62903f12b860ec81d500da3d240174ad9908a390a45dc88f1175297e5738ad891c7074c24dc1d5043903ce00380f31ab201cc6af8d75015a178c2f4859d0b2203fc59240f39aea037c2f685e30a4e001c4718d6500ee357c2c885e30bd216746aa8d6907ea0f8c07982e305d6361452f80071ad21aec36c871d00ee357c2c88057003a0fc42f492c5071e126c24a88d1071a4bbc6ad8a5d1afa09f46b1869b070249443c8872e94bb1b641f583f10d1e16ec92887810765126e24e84ab15e1) (q (ReplayFast.packedGroup 6 0xae005802b005e00b410f80f31ad235f402c8b70805f00b4017828b051239ba017cecb1d0100b610f85ed07c6178c2ed868f005e016400380f3013a1ad40478075005a1b642dd92590f7e1fac37d853f0a4d00b60178059043e03cc0168e89050a3aa2016c21f005e0164079808f0482050c01642419cf20a1474c4143893a4422016c6ab043e00bc02c80f3028600b40038057015a38f20a1c9111b45027604e821f005e0164079800700ee023a04ec02f043e0164079809d0d6e023a04ec68f005e0164003800d048a007410f80f3044a0fd41f583f10bd20ecc96a808f00ea097418f86d90cf21d0c397408f811e4ba4724408f84de023a02cc04b05cd00be10f802f122a35a2017c02f25c638aa017c27f04f639ba015c00b043e00ac02c888300b200bc02788330d1e0b24120802f0d52012c04e86670dfa1bfc3a7923f0a7e1b3a04ec68f0592090401786a900964964364874f0e0214fc91f405980b223dc287868f0d6e1b2404e87bf099a00bc164800d1ce9016628788f71dae087c31f84a50bda050c2ed85e30bd2377c24e809d0d5e47a402c48f78d6e24ac184801d00ee297412e405980b23704781811516311abe31f849d028617b42f185db0bd200bc02786a9001a4acc6ef8ed71e06380c7618ea900b215a424f450f82861aba252c1d303b20b3c252814f0996013428780da8d5f17b42f187070a5d12960e982cf094a0364026850b09951336722827f1d51027604e821f099a357c03b8b4a899b027435b821f028617b42f188f7099a0974184852e899b087c3578d63033635b4347809d0d6e1b240eb83e303a60fac1f883b30f7e36241c2836d099a06640288d710ace3212266c09d0c7e17b42f185db0bd215f426084cd0a4923de0cd81ca813b087c04e81cb043e23da04ec21f013a23de44186af809e00ba04ec21f013a220c354c053005d027610f8d5b0d1e35c43548833110600bc00692e71ada35940eb83eb07e207541d88d8d03820e5c3578587013920ce10f83e307e2220c1c382c91ead1aa610f84a11ae900ae015800a82872fb403a814289530b3c28580d88287050c254402b843e00ac41986a911ed20ce6b688331af900ae10f887b045a00bc164804f0096003401580531256253471c890126d635b46ad8d851afa1a0445986a50f7a12d41c9490191f224044a98dbb1d7612dc08a8cb31d9d254e02c84bf051637c46d58e9511660454964494d90f600345f5487b90f635f46b282751ad92406754828b1de123e66ec828b1ba5220e47c8d631aca099c6b644a583a60764252487b90f6220a47cc8f904fe09cc71348f99c9e09a471748f79d420a0c71746a985161aa2441cea104ee393a43dc28b04e6397a419c2810516358a354cd7d04fe390231fc6b724b112a60ec81d5060e0442252c2cf01a50b9e34d82d30485087e0e381c9094a087c0eb85e30bd207642548833098e13142ce863f044e01c4014888310f601c42f485db0afe379470b85690d52383c003827905ce381a354c3e307e21aa2441c0710bd2176c2bf83e307e237d4759856911061aa60b986a907060dac50848838bda178c2ed85e91cf2001c13c82e7175921ee0ec81d700e2089c0148591153d1aa60b99107012d18fe2f185e90b3a0fac1f883af0d5218fc136839504ce220c2c8808b10f5220e2f685e30bb617a473c8173175921ee0eb81d9145228b4014463f8bd2176c2bf81d703b237a472b863f1ca520ce10f868f0bda178c419809500da20d6479852e8d53382c13682671c1e05cc70344a98d5212a47db807102a2051400344a99c9e12a4419c151028a021c00346a99be2384c0eb85e30bb617a40ec84c50afe3a542ce8e990c7f15a42c88a8314fe022c01444a99c26019c1108df10bc617a404a806d1ba6167474c85910d6212a409e88391d3a36ac25386a8895337c42ed85e90afe3a542b484a119e5087e00680470082001c0a884a9043e384c6f88e951c9e019c2b4809124b21b3c74c86b50f4a12843ce8eae89531a3c35b80910d95087e2f485db008e15fc02083e307e201141c1807b0bda178c1f583af043e381c6f38e2726d615a41ca8091193e12845d6421f8bd2176c2bf81d303aa087c1338e0b1bd2394c6ce836b0ad231c457d8b53174e0684055863e894b129402284a90a76209e7508e4104ce397a29dc53b050209d4713453b9c5e09ac72744a9801a01040038151008a011c01584a90a76384c6f8800d0082001c4968ea90d4a011c74a802b162e12d445f924105aa3a6229dc04500f60a047038de726d61a043de84b52112164471b44a987c60fc41c18e1d1bf63a847208dbb02ba0dac75d868d1bf6074c2ed85e90afe1b342b4882715f62d4c43d80af046d12960eb83e30bb60fc42f481d90a7637ec75084a902e60e0c720826706d6397c1138071094a00a475d857f0ad22842254cea109523a041368e5e8a7714ec25488331c9209d47374833850e09c472744a9844e01c42528007028a12a4386c4c9012914ee0eb81d902e614ec140826b1c9e089c03884a513aa00a229dc5ed03ae178c2ed85e903b2381c6f38e2f04ea389c1138071094a00a42bf8e3326ca15a447c8bac8953142c93242e785a612a20b9c045005d020634786fe806f075c0ec853a805f0b24992400b95c23b8c005802f1c8600dc6c084c71dda) (ReplayFast.packedGroup 6 0x22ee5cf8b99163622ec99d529990da03a493cc39b0b9607e287ac11321e9126e24d8d47022649e410e529598c234dc5ec8d171d664afc47b527986aa06d454180dd24b7069c2f64d81a38a488a6a5c8851c261af418d449ba4f2352c47d92790936496c3f68dd123d632ec5c78c2b1a5e10ac2018459238e2c6260ec16f032a07840ee85ff015e307224dc33924f2352c24d8b889a9747ac65d83c31a95126e20d88fb24c649e494889110226126c8f584031a36360449388f6a52323ec6a25279a4f223ec73c8dff1a8a2e24201929110c622dc9438458a5231fb492bcc27163234a26dec6150c22495a131c4510c764b141318dbca4f349e45c44c198162306293cc41b11f635144889279250f32d41e18d42a4f3100c73c8dff08b222dc43188f71a2d49a61f482dea4c71f5c3ea8d4ca4b747ac6a652578806344447b8b191829492e20188f6a47f092c632523b8bfe078a68ccb8b11ee346291ac1c1039506060dd85a082fb14d423884f8800b0604002817ca37346e40fb52178baa179428c51f7856608b41c451ef8f0a1ff28f4c22b1c65474e224821ca38306dc26650fd8f0e066c1d950fb8ba64bf271cc71b1c7143d64718868a187201c633444983aa11240da83b3193e42063ed829907f5414620d823b0ea60e121cdc1cf10da224c1cd81aa9beb18a46fa504f9856357c5c741b38366430a812c06d012940763c38dcaa033309c6af8b889daf3b5c5a64f499ca6318270ec0d11c393cf659a80e9169923ee08987dd11f53c0e20d8eed1de2390277ec863237d3be60e483889de30d643a183869ddb08ec3a983889dc718dc8fd482f905e21ca74ecbef1abe2d32085ce9d17f1041e08581069dbf20446314e999142224c12583c11d313b5e59a8eb317053b4e47d8cde9d9710e40fc48f1821a23c2761c1d706ae470275fc2f307b20e926d9cdb310653ade814932f221d3ace07484391b453a0654181b51d02097a757d32f25c13aa699d8ea5911e219a750c0df0bd93a766af8b5a9d330e841ec82f29d2b071c2674e91a2921f7c8a64e8980ee097a742c75f070d23ae47586ea9ceb06d42664dd38c1e374a72fc389108a160a47dc8fb1b81394e0748bd891f7394c9148e5f1ce9041e083802884c7098c47d8e8180ea17b273ecc6117b232d469b80e91be139e61988c609ceb4a2c6ff80dd080a31845ec8cb5066203a473c87851a6e189c73a4e79a51632d406e8bd90ff2187473ac1f910da22d4737c3c108b1397e7298e5f2451398e14783fa9b671d4c6d94e5f86720d247318e5f06920ce45ec8c6101d239bc0d3863721f6396a737d029078243f465a4e6386722b8472fc787258a396e6308cb51caf092c1e0910e9ca747ac9144e4987de0f841c24e4586b21cba721c385070e013c1214e4195522ab433c4e3d86b21d0c9104e39889e36f414a810f099a38fc19142618f0a098271bc4df0dc138ce1ab80289c5f18ec0d982009c4f18ec0e1820087370bcc1cd81f29c4321b40fc4e1d8c2e07ba70bc1951b9136de3cb8db69c270c6c701831e9c1f473487a83fa9c1710bc2158bb29c0f012c28a4dff885a37fa701c07525a137fe2158c389bf7113c8f74df581d207e26f8c1a303e534465be88f71a2137a663180e917b50e2e659838a9bcf0fec8e682990cf137968dd84588e531ca433c4ddf8c6e1fe26eec07104b5376668b80d11711374e23d85109ba30cdc6134dc988f6160a6e0c8111a8536f631d84511001065e0cb81ee9b771c5c33c4db78f2219e26d9c7cb0f8a1b144194da38c4e07e26cec53f246d363629f881a9b0b1c448024d81885a10ac6338869197535e64088d4a8b13012c2c44d698346359631381f69ac706542c14d5f8c0a4d326adc679193e33ce12a83b099670fbc16f4ca185b60b7c14a8348993f1e043c5867898fb0be444988b498a310e479e4393897e0e4a626c4b5258d2c3e26c8b0e8d4b1a9496c4c0b866249e2604c44b26592fce2af933e97db107491d40f7809203da188c6932031074601e831082bf07440af44d788ca135a456c465115929fe2068b70929b18b44a64a5d883e29fa516c41114b9284631b8a2c89531824508414f829e12a25f5c03f20a12c5e25b92b8899b18e458b437f86fe1332252c69d094921160298844978718649a14bb1898a4a1a5d6c053242d2e9e98a82b296e3180c9b34b6d8c06249c9b34839a20620e416b4b53883e06543ad8386969718bc87d4b1b88020cdc22c4b198bfe4d3247bc60311ed2c5e226810f04012c463aa8580961f2f0c28941bf837e4a6257dc1f91e7604ba57cc52b0bae192a578c0df03f12b8631d84510ff92b662e985dd15ab1d549794a83836a11241d74a7f8e9e1fa2531c41b23a60e1252ec60503c528b638a87830ff1284626c85410a2d275634a82de92a71e143e2494d8c121504325491580a215cc97d49118df24762480c70f0cf123de05881e29087111466248338f064b6a357cc4f198a0cc458a45ed88a2498a286c39105e5140e281850d0bdd143e34b8ae283db01240f692c3108513360b18e3487271a0495c87b307251296028904e87e31af496842e78c1e13644ae424184820b9c1448277203d0b9e817826f2049090678d8f1d04e23c9a0a1c697254903ce29f8762813b01b4293408f803a496a017c4c1163500b62f183eb23f5))))) (q (q (q (ReplayFast.packedGroup 6 0x159419d9198a5330d541d74935926a1f827b5cf6f0fbe3daa92dc107203515962b29215a5b6337a2b2c5652333106c22f502d9e3a3ea4091902ca05f407c6b782871afd407e6b58e7305163a0a664cc39078a453c3b88cc918b93c9e78e8f0d02323d9a78cc4d90a5d3c0e2f5852e9dfb3c7475b828b205d39267a8901f022a3f426f1cde31ce50bc61398f1d05e23db26f1ce4b04e635aa6d9c0a524ea0b7269cc6310a4934664318a2c977f0fbc16b48f9849632d22b2cd45083615941138bbf06aa4cfc68c83b30d7a097c00e807500e234e43c388f91b662e0a47cc8f90fae0d5420d908107f636dc15e8e490d3a3d246ac8083099e34026accf191e3e0a047934d3986aa106c6ac8d390d9236ce11d8691070934e66ac8355083634e43df9081005631845ec87df01d2378a6acc355083623e4840922b1a730d5497948f998c22f6407488f91ab134665df8d450aca01dc1d692151256215c44a4bd39c7e496a5dfc5651a8a097496293350d6e1fec44ac7c9245515962b28d45112a0d541d7841b038e070c1c1823b057a48ac3eb8b8310f60fea44ac35507621e2c1d7841b038e070c1c387bf10f6420478145658aca4cfc97e8d45041e32d4915889518c12e0e36492430d6a1fea44ac7d7064a106c219824b17b203a444a83c51712489c727841107b20d3494c83fb10c20af48df816f070522560748433155e2ac45c584111706068c69c863323f61ff438386b90f1e0bec44a8863237e28b468c816f01521c3c33c823b0dee32ca5c1c63710ed2a560368095001e044243bc43503e621cc438889711460bec75f8707253921462b085ee8acb4cfc97e83251a8a083c2b28e3d064246641908e3d041e21dc42883211c7a083c21992d5177e03a40d18a9517062a5c2088637120247ec77687071df92efe1908e3d136626d45e9863712021ff432f8eed1b6606545df85a917953bf617d816f1dfa2252992c70726394b5621992d501d207cc4398871112e228c17d8ebf0e0e1dac3fd52d5886638f459a89b3136a18dc48087fd0ed64c928ccc9f913f630e462e8b9f169a10d40d1862708224d0c0fb4caf82de3bb243bc3211c7a092c428ca31145e2ecc6578b5b1d6610449a14565864a32d4630824b26ca02ac6a341a1945a2c7c09440ab88661f341b08aab154e3d245c48bd923322b9c20886050c5206740d0886f10e621dc4318897145a46fc47b92d5006a02ac40f881709ae21442e8856502fd4d961258d47262b10cc7a48bd915ce21cc438889711464c5417d4e7d8ed61f126e7cc61196a092c2198f491cfa351c69b8bd910e621c43b981a3112e228c75f4dcd9b9e37341fd534390de218c8df816f1dda240631b8a11120247ea99fc20925f94cb61bd83faa64b1044776905102de0d348df83a51142218298ac7f31d7d4bf6089834899c3200c67052fb86b20e12979d051193d4bbe1aa8787076147be38391fa9a9303a421a92ef1a9247bc439889705f61c1c77151ef81d23acc0fc8d3b0c3a47ba913c637244d4bbe21a83c503f634ec31992278ffa47ec3b58707244e0e82974c07301494b9e96293350ff54b8e18f83190d764b8603892d0a4db01c493652db88aa1122309c78715c1065e3098196a47f4b1491f52d585261c2417a52c3a1da1672948d33504b601dc2d0523fa65e14a287ac35520a221a43ec92c29b8337046a2416186ae05841c1449ba47e32e2224c4492522186496a849a9ba3066c0fb44498892374422490f52522107c24d843125c24b1c3f68a5d184e2e2468b874f0dc602bc5b6925710ce223c15b822d070a0d5496d52e189364a4430a92d5883e4c349634b9997322c645e550f5880610045a1444986724a4420f87d5093610c496a874f220229745c48d170dea100c47b886110c621b445b845908922f646fa8c6121ea4b6a224caad1552112496dc3c1196911261aa8448a5ab4b1c24d52cd8bfe0782964d2bf1be94b1e4058d42a5870d5443484470fb6356a72fc7551cbd4ae63aa81950711498e58c8d2ca3a71c1c3fa4cb3883632cc1c14d1b90163522633c6e30fd1126e24d88fba3d6351a41fc2cb0f95126e24d88fb022620fc1aa92630e9e107c5a98bed070e0e140b78225251a2af45c78c671a5e100c2ff81e110ce223c52e87eb0dc61a6c30a8d1b01624cec8e98c2aa51b1e1c94687eaa4c73534632844b18121e1c198842d1a760ecc1d881b504922f740748eb310e6225c17d8707251520fe24d883f2522389e3a78bc2907f37fc24d92910e9e107c41f8cbb171e319c7138c2b015e29743f586e31d5236f2713c331171e100c3a791011a3623dc537c863116e39ba41fd291083e126c3a788fb24c6044c52e87eb0ba6176c30a92b914de06140c8821d01ba114471386d9239a20fc0834a6f87120e1c34d83e714de1bfa95cd2910936297408986f50dde087406e8ae10d721df472048bb82de06540f085ff1a59126e45d83550936063420e838311f6351430c81ef00b24c4245dcd4723d622ea95bc38307f608b414782b2a5670a7471b52878a6a4d4272dc1f90c3a149245dcc61250e37fc24d818d2522080c20e861903de02a498886e3256622ec08983471cf2396a959d29109364c440c68203083a18640f782cf250e318473c811317b2396e074902924ea01d472d52a587a60bca94ec76b1001) (ReplayFast.packedGroup 6 0x309c5c49019015e218443381a110da213406f81f70262066c0d185311a6e4b0e31892c298030ce419a8c00a7b311ec8f653d7866a30a29ead1eb08914f4e14d9326a7a3137c4ae53cf8c6620029e6d2f1073d4f2e1c1899504854f2634d86fca78f1dcc3fa53c586aa1d4c3a18d5aa57b1f6c95e52638e261c6433c4e5f8aae183c23d857c9177103405592631176397a087c10f099a4eec03b8318a787485422493c1882646a29dfc0af17114ef619a8c26a7774eec18f5359a506034c00b829b26b24eee18c93b98d764b429dbd25717114ed620f930ca41b370466f4d798c1e483260acd7918c92dd65ba8b430162305268dc80716c133866708d1aa767473476f502d8a6234e2793cf27205a045408e8fdc9dbf18640e9931126d61b6406e4ea18c2a4764376936a96eb02bc5ba481983363a82399c733103135e676f8c429a37353468d8ce299c335e44038ce0a76330ac4038c00a75f157c2f753ad90da224c0f982f3033609241d750fd86aa112c87e4fa3932a3e8c1c1531988964c624cac3830d3e0e1a224c9950892265466f4d799af233929d4d39d1be926561078994a73b21d41ed531f870a1a6c7214e6381661ba415b4a4b8e0e4c7a4cacb8901563184525841f132a1fb43f487eb0dc618549ce8c26983b398c60e539d881a02bc1958291274e0ae675282b8a5b709241d84a4b97124b6c5254c1d881a0e141c3822d02de30729b6c0af23ef0a441594c1da72e0772525c1cd132a02ac60e8ce3188630043e6840f1abe02bc195829110c2219c44782b3045a0e240c8818523ee0e141ee8a4b149a044c9b653998f0e0eca8fbc34d06aa06ac2198c9a983b08240558c61273247dc2228413132a4e7c14893a9183a0d549ce8bdd275703a48f7539d87362f628fbcc6104124e7260ec0af081a02ac4308889183a47da9d4c0af081a02ac1c28387045a4e5c60e53a1a6ea337a4cac9952429498e6af9262a187310c8618c648a1b1f3c286499584124e849cf8c61275226544d989b527492656222829106561d6c20980e923de4eac4c8899527494eae4448861081a02bc9d382b90dc647628f7c43910da224c0fc82f90c3a47ba9d4cc610eb602ac9c78bd91712351c6fa886f10c6495a9d3c40d163234429d2cefd26394e86104939f17b231849ce8d4527420d5460493a39712357c430886d1d6634da9d0c0ab27322e241cdc40f0f9a10e407482911abe21841cd8cb4a73f02ac613539d815635149cdcc27271e2f645c48d5f10c221b498a53998656309a286c50d1be94e5e75282b28a1b21bc4398821112e14329cac7f527271dac3e4539183860e0a806c281222924d643589349e3b3c74814827f20194b269648d5ea71f10e421d8bdea71b30a40578b8ca7173d4c79f82811eb54e260e6885ca70f21cc42681292017092c810827f20154e1695f8ae6a707179c2ec857e9d3b31945a68bef1d3a02bc9c0c867111e0ada843c4f3210d4dfe65c810b19762ecc9bec861087621b46fa537b90ce02bc148888f05654de60578fa8a6ef0cbc19a8beea6eb4b1c6a34efd8e1e3bf29b6d36d043948ee201923aa6e749d40069266a6e30ce466f529b87d208a471e8900a2034404869929b1ed144068808277050642ea9b7c43515f546ee8dd8df4a6db070c92d530983724c229b5c7d515c2037431d86b91b014da608a8f60a62f0ce41978c42a54b03a475b40ab815648528d4c44108bd457e8d4845ea2033d041358f509edb12440cf804d05ad02ae20d80ab10ef110419d845e8bf71aec38e40ab841217ec22280ab18a621dc65a8aa9155a393e31b91fb0ffa1c3c6db48778bf6106c222845f041e2f641c792e701560c9420d89110faa10d443b8c6101d2092c6a18e4f078a0d349134e4f9712350c68b83c501623f4c72792ae9dfb1c549ab4c5388361d6437a87e890ef0c94055841b0e9e0c8488087eb0456174c77e89fb152e03a412581a310ed17ee5ec80ab1eda314c22d820f18c2457c6a380e9087237d4437887310c6213444b8cb506aa02ac20d89110fda0c943ea8b891a52345c05888f70bf6077c09483d302de0bcc1c1838704e608ec15e82c70e8e36ac48e515fa20208ac1aa8a311df93db65ec8d471eda314a880c41b0e9e297416483849edb02ac20d8911086a0c941078c6101d237d4125886f10e6218c44b8b891a2e4a9447b4efd88361d3c52e86f50dde0b241c283590f9619e435a87c498a7314c5ec4cc984ba4b146ee86b71eda452c145915e98a7314c20d845f087e32d2629c38f18a602ac124825d258a4cd4997825b1bba1adc03b93671dfa03a46648c630e9e1f0a629cc5326ce350c1e2910f04963182629c0ab041e106c3a791010fd61fa422f85d30bae17c437783e7070e05bc3e287cb0d6a1c7429780df1a8e4d9c21a8ae710de21cc4318897171207849b483d3262e314a9b4c0b103bd4d9e1978c6087e3168403883f08acb104447b40ab8aca02ac220844f24514d96142828904de448a9a1c26d1ea902ae2b280ab088a3b4e7698d44a37f10448df40aba5b602ac66f533f8aba1dfc3a18e44a62b37d46a340ab9a8a1594221843f196a3184125832f041e02ac6a352fd838e1682055cc61196a02ac98a52f38d7a1f228ccc41b031a38722b2c56523d646649144ed382263b4a96ad1eb24554a762518f8aa333)) (q (ReplayFast.packedGroup 6 0x44472482af04960ef4619491f85ba0b640258a6085e34d9c089893b001e003412d8111123e0b5c16e869f008a1bec72482af0db20bc4630491f822624ec007800d0222096c9b380410096440416c868f0df6137c48f493b8062044c53082d705b2499c06a869701461bec48fc6d926ce14bc3188dce923b155c345c631038e16722b6c09503951126010801301a90e4623684690af90dee025804907050c0620082b4855f3f649b49028854f1c446dd40ab8db614ba018c031242902863dc8fe481034c7c3f44031889247ac018407f8046005406940318156112403f841f0882083c04083550fba00c498f875901420a9c9df91e4854f02ac224807f083e110410783550faa4c7c3ac80a108be1b8c5a993bd0fba00ac902929903860e0c116837b23c9079e314843d03ed028637186ff00564af2018c07f010200c4224841f06aa2d4c22087d508be1fa499887470eb2174c2eb85db123a0c0c180852e810300c4055820f041201fc20f84490fda0284040861523b21bcc3f5874703ce2f7c6158abb157a32ec6978b8f086a020c58c8d0510c21364931853f10da396c06f852883cf01fc20f820f0062028404091d90fba47949df80ab00fe1f741048031083e083c050808123b2479437186f30892110422f87ed277a079c15382af06f70adc4488831276d0abe13482831fa64b747f242a780fe1fb4055814f00b232d421b82af023a0a9a157c00304d20a0c89092dd22f50a9e5ec9385276d079e03f87dd041200c420f820f0142020430a87eb23b247943a386ed0de611243f6837b196a0f1455781e7010614fc68141e7996a10dc1e28ab103ce19e406f87190a51079e5ed8d2b15ce4afc58c40819a8e02ac5ba811301b201fc3f693bd184e079c37182a7010219bc15740818dfe020434d8fe505063f1a153c37b274e390c43341e780fe4cc42e985d701562dd403f87ed16fa01fc20f87e900fe1d643a380ab277a11242b6852f01be04b429885248143351c107807f083e1f7415391d923ca4efc03f841f054e18543f5874723b21bcc2248441006202ac3ea839101423c3c6d581c9156e47347da83570d162e6449c810d0212079a345c53f027a1b3c7f08fe50f723132050c07f083e0a9c30a87eb0e8e476437186f30892110422f820f04121f54055814f014208ac03f87ed01564ef422481130d16037c48f8b88872302ac03f87dd041200c4153841f23b218543f591e50e8e1b8c37984490882117c3f693bd041e1f541bd81cd081a247c06f893b072208ac5be81310a622e6626c85130a5211a49314b7d9096218c9db43918f9e2adc6aa8cb507f6481421b828f1e160e447fe4ab78392307249dc0ab04124ef403f87ed041e00c41bd891f01be0a9c20f91d90c2a1fac3a386e30de61124220845f0faa044c0a780a104561a2e3458529002a498a48fc1291092212c436886317321cf621e8ae68d174a0c06985290046498a050cfa3014200ac1fd42a78892110403f841f08be1fb401880ab041e044c06c8b75184e1a2c78781c9183a0a9c6ad87e8854f0d641a68cb5086e02ac5ba811301b236a43e7807f0eb20df47e382a71fce1bfc157c6670f3e3fb43f986d91fd10a9e15782a7035621849db468b815600c41078b75184e01fc20f87ed277a0dec9d38867109a04c4094853101be1a2c48687ea8d1701fc3ac874701562dd49de8449026204a429880df0a5215b638c87131c810dee5ad83c5171500c6055820f04121124220807f083e1d3c52e8ab708be0d546ad8d4d1a8e02ac107807f083e1d3c3f5861516ea044c06c8ab70be2297437187ed0f4a4ef43ee8361273e24ec7f5837b045a00c43458389032247247f084b70b46159c462891f0e790dee0558fc7056e21141bd88911fc23ed4418856d269a2df249dc2090156083c9cf93bd015601fc20f874f0fd618545ba8ab706aa17c42eb85d314ba1b8c49d8e43911e09fc15b4d4d815601fc20f874f0fd618545ba811301b2351c6a68f0e9ab707240b983889a9b02ac03f841f0e9e1fac30a8b75273e17c42eb85d314ba4ef46a6893b9276219c439934d16b62cd421b862915ce07dc06f839923a614ba6a6c84d026204a429880df107e14aa60ed3cb008a0e0a553c0df0a5d01fe03f8d448c9f07543eb864f01b9136e6c587df1b0501fe90a820f08924f0c03f8413088e0d5405584db184e48ac5c4840f0fae02bc6af8867111e2a9c2f1922d0ffa0c24388929903864f2c4ca8015002636da553c413088e0d541929205256e070c94c44db80fe104c1aa80ab154e2adc3a187530892111c1aa8c1d257a136c224829d0ce619c401586e324c61b8260ec7430ea60d542238aad1552356a55bce43070a1a543e54aa7a786112403f84130156044c06c8b750e020c946138aa700162ace3748d16954f0d5422392bd155a2aa45c48d17278a30743748dbe833b10ac22c407f9da64f54107820900fe06746a248bb8d2a1a441c4419da5aa112203fc44901561e945538ab3156e30a465c8b8d17ba22ec03e807f010610d443091eb10da3534573862903392a9e22491eb17b232d46a380ab0c5210dc3d28aa71556406403e807f010621844368ae7033b07dc070819d0346207447785bea7ab4f549ed9228a7bb48ac6a253db889247ac6a282092786083c1928bd9196a351c21a80ab0c52) (q (ReplayFast.packedGroup 6 0x14c45be8d0090570824415484f80960912415d367006e10fc018882b161632446328b8d18522f7420481cd112a0a4407484391112223c9d6886d069a07e42e5884e961731849cd910517b24e8c6134ab18d2a0b6a49dc27f202d22e621c93ac91571cc43e24895845e4db2415c037087e479a0b5c1bd0c624a8a085cb5507962e2a01bc0370062044c085816b043a109c71c922887b70f6c45e464f82f24cca286c7510e820a9a131c6910ecd05ae01b8031082a1174131803708ba1054018816b16aa2d6c5a183bd09370cd411790cb21fe4c6c748416b996a00dc22e83dd07c2042c20a816b09361054558449b806e10549de416b8062044c5fa8335015e22ac7ec876926b2432c006804127763d841418269228e443c0b1c6b71c05042e01b83fd0062044c085931705e205ac6488c651972126c671843308b222d41a4816287b722e422c416b806e042c089821d07fa0f741a4816a87371d443e5416b80624c5c1cd8cb505e20d3c0b587311276443c12590c3188630545708dff08b21efc45b9147113a09ac1ba439b85e231cc619839b1055042e01b8031082a11740858263992232e41de864e821700dc20a937708ba00c40858b55169a2d6c5a1843304960ef41488eb7221e39b41ed82631e79042e104810a8737092c973910e821700dc1ee841526ee0e6c44a8c3917f2042c2868bb305224eac4304895a6ee2ac21cdc03118662fd41cd8ba8908310242ff817903c1193e64893d718524e34226c22f1fb21da486542af886a35a20b1c4331ce23adc06f82ae821f0f2c65b40379a8a00c45cc82f1022608740b18037021e300422681ad1082300401893b1045e22540578abd0fbe2f6a226ce9126362c2c646410f80622e64089821d02c6043c91481ad889a193c06e8ae1061e1cac2f681ad06bd043e14a844d021d2e665cc8d4497bf1ad43d14bdb9fd61da48734b9982c6110422f833b064a2e625cfc16706bd2e6665a8ab10e092af605793811abd2ac6613822f1712309c55880af1abe1f7c9c048ab957a32d20b1ccb50062058c98b8113043a00dc1a4816a908300c441547a180a621020b5c2f118c2092c887933504ba1adc13187c319c1058e6a2803102c64ddc0b58c7317f230e40858b5b081622aa0b5c163006e044c1a2816a85df219444f837282d74ddc22f8429088a110c0b587a1229a39b43ef8b9904960f6c75b910f05de33225cccbef045e3a720b1c16319692df60418afa82c700dc5be8209157a1c1439a834f26ce2e6422d8163173e10cc1258f49244d2e7e6318b9f064210d43e28c5d0ed6096e0d1862707464bc40fb416398c2092c219922b17b2096c1478163266a097435b87c282c71f7c015922b0062394489283fb059242f41b8905f02c6373c3e2877f06bd2e6622f844318c22f6412592a4971f00441af4b7d806e2af4630832f04964534893845b266a097497386b70f8648aa55ec3bd0e0900de65a803715792c2e8658ae7845e309a55ecd450e622e24558c70508160ef41a78c27045e2ac46af48ab845e4dea1edc40b0f9a0d3c45583db23ea228c41883a10fe6413a558d32b10c91e860188c9116aa30cc5d48bf519264e3c964450da6fe30e20b5c031077a2d546198ba917ea324c0e6840d01d20a442864037822600dc10e87a100620bc4089937102d62ac49144ab78d221d82558c44d0c9e18ec06e8e3502ce0c3c100416b889a0a540ea891f1ce61a5c1fd872706fe38d40b581670ece004400c8a612776072c16b809527b2499a3d0c03702260d243d0493ba66a097435b86690cba1f243b048959a362e3a415cc93100e31da3d0c037022608743d0931700620bc491492e715c2443c90687bf228e09dc1358f611616432a3d0c03702260874228922885e30bc463983c719350bc61de83c118ed0abe12583bd069e40a4736910f19920bbc0d5403790ee082401b41a1a3ae0dda01bc2af08be00dc147832505e24b9c3d081a118c91e866308cb5051e0c9412584330f9a1c1420583bd1c9a4c948fa42f19a8a32d4630938f04962f6412dc7cd039e03a438282f308160d3c8084037855e117c49d803705be1a5c371845f064a00c4015825b0fae47341fd87271c6a1d84013890084b700c40898cb505e2096c630824b17b203a438283bd1ca240841fd8111003e38d2382c03119190bc66a28031003238d41fd85e70bc2318417880730b3a373a01bc325022624ec44a92e700621e8463081a124ea00da0d0c031192232e424d8bdd069e352201bc89525ce1f5c018803711060fec1bf8e3502ce072a01bc113112a4b9c3eb80a9006201ec0e48041012a00dc1fd8e3502d6007c06a93d90e0a20ac5ad8bb301d20682415c3211e924e1c0d08ed6806f17a401b926510564f643b34aaf8ea219e23d0c7d7003238d495785e90bc6220c29d87fd23f6071c39186b90b3a1e843df8826912b02a401881131a8a2254997927500e601b400c88831c6a0fec6e785e70bc2167244ac031196a318412582f104b62f64074900b204206841de8b5485e332d401880191c6a0bc499a825d0d6e225249dc031022629840078011001a044471a825b196a3184178c24b1ca63732157c73100620fa4222844308b64d9c48f86e305e2138c6a28cb5055e0b5c0548dd9126b1814208893514590abe089805914c20114007800d04b6) (ReplayFast.packedGroup 6 0x3d843df81c70392450c8a6909b20ce16441b88c88862b2444089821d03062b843cb861301ba112c48888e1079a2dd41ef81b51d022a0c18a85ec96eb07543eb91cd1d410f36089834b006230045ba80d91fb2337c1e683c7191d35563dc90d29993111420c8b830d221a3c3f44b71886a0ef412dc34f04b524460c1844511c2106422f8183022624420b3c167112924468f5834491c3044c070821d006e03846aa8182912b1cac1af4891869e223621a825a906307340e78b348c4b18442be44d78baa4a4a1bac75520250d960e684d706ca07920c1c1831a8d095e2108e1c84ab070c0f741838062060c646418b8d221fa20c1c25506ea115419c843107fe4dd49148aad1552108c41d83c71a52116445a88b710da218c4208b890c322f0c98888590e961bbc33c8625052a080c5ec862903ee1cf40cd80df0e32060c18f831d088e1af465a85a11c69060e14a93110c32108c16781ef264e062c0c181c90052095c03c4625878e394a21bc4370c49170e0748afa87ab10ec6fa437599be083c12a84151712102407089111a2e23dc430886d06ea08245ec843d17b2095420a8df5235231821bacb890812095420a80e11222345c47b886110da0cec630843b1bea39e212ac031191a09541ff843108aa4ef49ba9229184e08bc1e38459116e218c445889d07aa2f0c98887310dc60dd41ec830087ab309c5c493b7015e36f43a688e1056d0d9e87f931b0fd1095612a820f19bd09560188367112a32349ee93a1277a095465a834f077a10645c48c27081202bc1178cc91a52184499887eb0dc61cc415b930f06e9095620c8b891a86309c20480af079608bc12a8d1716e2219c432888f113e2e9c15b873118cd0956613822f07962e240578409155a2aa420c84410c2a476437687eb0dc61cc415b8889111a2244436889f10620dd40f193b7069a0f542e1923104aa2a0c1d78dd117b13326204817905de2c6244ad3bd00622e246468cdf184e08bc0708c27015e00c46468409083220ec694925702f2219c432888f113e0adc15986e307b233221b3c89527424ef43e78031171232346138c6108760d9c73cc20917b122569de88949ce3106482a4e6d869e068244ac0311712323466f8c2718c2102444a8891106240649db8d451cc7106441d4e539cf210c40188e531919396e72687669ca7080c1ff8c6117b246ec22c4e4d8efe15742cd42e585ca0e7a724c291080e2082721c40b0fc138e6318852e86d3032c0f742b5911620841b482b4956735145598c269c6b0abc69b4859884621626ffc3bb1bc934168e6842315692ae655c8d051bf7108c1fd4dd98a42206a1edc3bb07b5373e16b86d91b9b1a6c37d41a1881206825ccc0df173106860d088409b7702fc16f4dab8042006c0884da98dde1bd46db4d4d88a21f5c0ea91cd1a9a478a6b4c7852545356e1dd84589aab184c9064d4d8dde4daa6a4c433230534be3cc92a29a57102442091d70c9d1cb6396855f06bd346e48f87e89a230d741d84d058cea009c1af4ce1803e004406a47278e4e22aa664c7e919771cc41bc4cb78812210468846258c4a4f1a64dc6e30e621f82649c86310813246211891098e7471c4204c638a42406a62ec78d0f9120ee308883a98571cc43f441a182f2068260ec04101a9305632e871c8493092417b4bf990662d5630a8b5497b72f6c3fa4bf586123c625f7c74d0f892f6e3838322975b03741878b99836a17b25c7c6e3266105c630887ea82bf05c40af4b8b84aa0c8a5bec4190fd52d56379874b0fcd03d630a91d90fd61bb437980f486cf02bc148836710de4c525a6c74d0f952d0e3a687e6961715c43f348e18dc61f9a1b2c36b06ca238415944d7880e135a55ec34f10ba2dc2455c6110ec90d9e20681cd10c6222c41081dd06ce0aca443c44b203920ae3958b8e903f0c3c1a346e588562c6a2a9c86110ca06ac44f932285430a840d544d790c2219c0d5888f07b20d8c159449b852247ba070c20901c1113634d8704871f094c18c42fb86b60fea146c29523960b6402582238d2a09120bac71b1bf503860708d4481cb0f5c15940e185f60a3419d91eb006e2f645c4832510560e3c06f80e501c2309c6af8865113e219c447884d10c221b405784110c0a073c3e68031191a08bc55e8e6305661b943ef8d1704460f5c1ec8aab1a8e0de4314816f02e205e40ba81f7103a207c694819b10b6135c30781a91162072c2c3855300f646940988bad0a62025a146c2fb006e10fc018845f07fa0f8420a828d09364ef46138c8d015e1132146cb8923d62f64146882b984e357c430886d0e7a351a146d3bd0062037c18c831f04921c1c6138c8d045e2af43748d1710560a34915482ba77a020c145811d1a0214fc8ae8f5700050a360188c27015e357c4308867126e221c4478c8d045e0a3415986bf07ae351c314939489372d5422f841509362d0a382c04504890bee1048d45171200dc9b387051056318417d91050c0a102c5ec8f491a6e4a546a184391d66189c39a886f10c624bc516884116990bee21f901c85ef0bec1eb82f6905700dc415870518c24d9c0898345271e18142058aad15522f646a38f490c5237d44378863125e159451688411a2e02a4694860f161648ac37186f10dee1f8464f88aa96b71e340de85a0969b02a469487e10c1e1b8c585c81b1b1a)))) (q (q (ReplayFast.packedGroup 6 0x4947ba4cc7881a0ccc5b64cc3883e4d5c3f74bad8ba62eb25cbd365172e09c41438f52972f4d947ad826d1eed2cce24680130cf1291e1578a4686af2e5c53f8b328187030c014418986ae0622044c357011132de023848c900301d44004c8f801e00340884c898836379a400c6371d5e4924225880098af1a642444c3988961e446884c3383220152600c04501292fe6022902485072fe46198c0104d60a0c9c54c3397f20a2c13a938a98033d0c13b90bc97f32fe4600826704fe4e2a600d12304d23dda5fcd0e3218a09cc7a54be983220614083438b88360134028838a94c708ec3488a6297a72f4c887911505163d425e9cbd31ed209d47b04bd384ee09cc8a34bcb86ae06140b64bb3836e167259ec07300ea4a6256fc0b116792b7656e8ade95db473471983fa95bf2b7c5f4833515d92b7619c8adc975b175c2924ba9975233542d98cc6975316e42da8cc2874310cc1d04ba58bca14ba5c7c9951d092b76196833315b92b7e197832715bd2e0e2ea872e96f321045bad2bf055d2d0e00c800d03310bb621c81cf05d92abe3a08aae966b1364064854316f12ae62288b749463184431b92250fce478c91883dd0e2a47ea49dc611168523e6508863711f21bb491248f981ea2fe41ee87fc8aa707340bc855310810c560ea83150401238634b86fe9157176c5c7802a914b184491887ea8fef150c49c479782f20bbc420449b88b60fea178d2430d6649f20d0c73703410bb643688a1035607cc176839e836b00dc5944183806e085459440378062060c31b803683170d3c7244037843e060c01b844b05e2113c21493710316337c6468c611e9206d465a83ff08b222d44498e9905ee1dac38387f8806f087c01b82f10306062c8f5863723f61ff4383876b0fed00de01b849b08421e5a0dcc1b904a60ed2415c1b907691e5e0c187d7006e074c8e6821f0c6e47ec3fe93190e1e1c543cb920c8937087c9b8818b0306337c5ec8c8d184e10bc1e38b1b116a47ac6308f4909351f0e34786970f851fde9b38c611e922f640da8cb5191a10e417b834f114a0e823cbc1d30c323602394c4451b950f6e3dd87b920690f4e6d58d590cf10ea62c8902a862b059c1fd421f841e00da0dac8f918c106b622881d30fae10949d9418b840600da0b3c3a902cd038621583da806f044c10f821d043e4dc40708031062a060c08980dd08a200dc906842303161f5c22881d50fba34142118ae101ba2f4c0d682f1221e06d48a3418b970616ec0c541b584d609dc8658f61008a0f320d6cc910846037457081b5150617b41f783d305b216ec0d643d388460f3400a804b1b520b721e6ca61048a1a6c3f441ada2020b5c0209266806f060c06e8ae10d7211440ea821f26e2038401883150fae0c8430982f111c200dc3ee842313f634140d6910f079a432a01bc1830c2600da0d6c1ad245e20ca162c41504b7111422f421f81c2060c22291e7062906b632f8129a10220ac122410f803e0064088410ba38a1ca42f740e184b60c540c1811302160b1416480e1069206b410e40e18062111407093310fd2174c308869f24de1ff2085c113175a08740c184451b962eb418a80e10676096c018810b0252060c22292e71992323451883bd021d04a60c183150676111408592e704b610540708cc90fba2eb419280310fae044c6d58637245a1ae4387821f0bb62e2464681290fd21bd416083fb157247ca094c611192232dc430811326e6037c01887310fc60b7c14780a5003200340cc8129174a0ef48f78c3882534b9c0188a97025232dc0bc886123de315a094cb3517522ecc7368bca8217060c12d8315082a038401887911b7a042c32f86d9266222ac3f4410b83060c5420a80e10f2e1e4408587e90dea3902085c183088a0c5420a80e10fae1e5c12d8bad067632446648c010226323c6de87f7043e18442f88325006228c408587e3191200c449d807b038e0ebc1f782df015204a4424884b10c6078c65b83d3175247bc619421fa662087c371802b239928c67a48a309b7b4c740c14c8f8f2e1e446488415088a36ac9b98637245a1c3c64782df0dea36a46acc08f00460442647c3ef25d20eba10fcd812662087c4414c018062097c0388075180224ec644cde907962ea40748c3292773564145893a98033d248079035050635625d6c3150306044c1048349035b2eb40d64a97a0be41c4135904c94634084807826b206926d629084c884b7060c089825b136a2b8410e49b58306044c12d8349062a1e1c10e81ad806200dc21181ac84b70c5420a8183088a00c43eb80e1180227ec12d82c9057a091499887e90022176c39f835f07f5096e0c184451b960c5420a8183088a03844fd833b0412300497380310fae1dac3be89b51106473412d8a311201096e0c183210062096c48049b583061df418a841501c227ec018820918020cec6488113152e26d4518ca15077a28c254bc1830efa1dac18a8415088a03844fd8c91064200c4089825b136927ee37a874b0fd126d620a84450fae32244808229239a087c16f425b936a28544fd8a31152e10e412d4c898892307401189009803221c0c14911845e432a18ac911022608744888031062a0bc4089834b1802060c57080dd0d7223848878c8d15ce432c7ab823f008a451c13b8f6091c311449688e031c5d0f361358269228e) (q (ReplayFast.packedGroup 6 0x38cc0218f7319a616cc4a68cde9ee71efc347869300861b1434a81ed043e3dcc1e384a11fce403e3df91769ee73dcc66983c71ef7406c8b74e338f7e1b1434a868f0d26010c0f6821f1c66334c1e38f7b201e406e3ef916ca01f1efc34786931ef61b1434a804303da087c2508fe78fbe45d27bdd16f094245da719cf7308e233344038e330b5240727b9c73922de16a41e383bd19b61e3464e41eda622297449d89fb0fd22d543f3860b03da337c6b6ccc518e716cc66941ed98e62dbc6408cf7181a33c41e38179045e02d482681ed1f8d31ce63983c70782323463a878720a531ce6b6842b1ee631cc8078ae69ee7439c86e856716fe307c6638d1295cf2b9c6464e339a4211c469a4d6d9ada32ac2d98cb49adb1e347b98c73191616b46464c73845e38cc573421f80861a4c34a86c50f7e33a410f8c731a664ae46b68c969c3b020c70e4d6d878e342480d8e1c98e734242d985a91a8a34fc3c68cbf07822fd4041821716592fd67b885671ef5087e3df86c50d26010c6748d09202234cc2d985a91a8a34fc3c68cbf08560f0410b8b2d067208440e48b931176100c64b817b98e61162021c0430f7e1a3c7f286c51a121a5410a817b17ea34fc3c68cbf077a325c95c82191a6616cc10f417b80861efc3478fe50d8a342435a86950d26085459680830cc22fd469f878d02f635b496880711c3935b688e84a1223d2fd62d682191a8905ee7f28d09165a020c65f824b18d6083c5fa8c2f066a05ec9a38f711ada3dec6b784b10ace3dd469982191fcd05ee77c8c9717262cb40bd8c2f045e02bc7e34f73a1ba128486f4f4784ce3d6270ecf7109423dca692cf4509423d1a021c6c5008608546928e1ca03f1f7c7c390f304fe45ba692c5b306df169c40290208087010c34986950d8a1efc1b782151a4940763c28d149a4b34942c1816f2572083c10c821f0bee40746408b6f08160784432889f203d4086685878519f9407e20587df100a342c3c393071945407610c821f0b5a40540418b250f0a2014597501b896e12b48b3827f21d540563ef8f8709423e4a7e7c7871945349667b8219043e16b469287851ed50dbe1b782151c3b086410f436f842a0dba1d3cc1f0dd2344a1b7c0430d1e1a5436287bf1df20dbc1079015190a0e9c5fac33b1ff90e9e5bf8b23183e05ec11780af0fbe3f3a1b7c6c500f6082480a8c5916460cbc80d40438d261a3c34a86c50f7e08541b7832517ea0cec1d3807b0412405410c821f20360e9c3df86c50d2a1a3c34982151c3a442c0219196a03733dc62c8b23179a14e47ccc43901d2188c57d4e1d8f7e1a541d38ef90e7238721d3c7bf0d8a1a543478693042a0dbc5fa833b082a00ac35a8f5d1c7e4cd412f83a7087e0e1410c820f0396087c5a18f990c1e15f49a585e7255d3e662a88f9897eb08645fa50198c5648e280bc5dd0c952fd65fa87bf0d2a1b143478693042a0dbc1a2821f2572405a7ccc5331f313f9e2a88fe705ce1e8a7ccc00322fa09fc7cc5017a3d6405c7b54533a0322c542998b1ca03314e429b8cf0a02f2014805c5b31a153dae4028d3497eb1efc36286950d1e1a4c10a836f1ed62fd410c821f201608bc878910b25ae20142b385511fce34d25fac2190d261efc2c183450d1e1a5436286650cc6405410f90170c1e4d2c2be80490bba156c4788bf51eb9405e2a89016843f087c5945017a02e08bc96b5017982e3034572853701063e6280ac6930f7e40460e485829ed71efc36286950d1e1a4c10a836f15fa32040418f6b0b0608640e48c8115fa323429c8f99100a15447f38c989ed7321410c8e1d8d8a32042d98c8c86df3ff47b58e1d043207242c1818306de3204807c5b319090dbe805822f21ca442c1b79056a0173034719c5b3183d05ee719817a9c3b104c70e845e9ebb402c7a68f7904ce3d72805d00b04fe09cc863500ba1ca09a48924f6b9ed6402c8a4827b21c9402e142827f21a93dae7a68f7904f23daa7dbd1df08f1010e2b38569201641f40218fb6a0174604133913aa00b159c80a4ffd882a457a7f6c157029613927f4c6092556192a7f3d1eb0a860d127f2c4190fd13e8e30391bc9eef46fc95f81f69ecf0d548094f5b889e1fea7abc7150c6e14927a5c6ed20093d2631e8afe9e7b10240f04edf884a3b7a78ac80d258d30162018c0493f7108c4fd4df1886a37c26c2c29d1b093c3e08493d28e271c4c9594f0987ea00ac37183e305b92e9e2038ba696db10345b64189890206240144ed784fa099489b4ed3881a078a602c40d180930ce11c8c329d97089c8704eaf8022003491a4089830a0222750cea1223a09bc7b84ea1850a4d0a74ecf63222209cc8a04e918bc2149a742c69d09213a060748eca9cf33c9c08d8117023e3c52729c6310b3938d609381251e112e962ee8ba49c67005c00680d299af335c2d38cdc87170e2c2454e2f883e1fba70ec3e707ba0e12701c8470a5d37d600f801101ad35661128d589bd318643f74de792860c9c4a24da99b52407a6e8c5e10bd61492602c4111809065e20e81968313156c0c44dcb8bf223f26dec0f1058e13926d4d02f050a0a247514bd3972e2f4a6acc22905b134162fa85f319953356371802a8113157c0444bd79ece09cc8894bcf8d26123a1c5c05307152f265e785af0b6a2f225e7cbcf0b4e2f5a664cf0f1ec2) (ReplayFast.packedGroup 6 0x5040e884e909b61a0c34a85a30eda486c46691e1050a1e9c58b8e968f4f136c274814103a21a0c34a85a30eda0a14756476d8bce17642be85e10ed6166c73b87a71d1d1cce2b38d268d071a543ed87d9044a1b0c33c85e10bce1dac74644e983a2050426d869502aa1f6c3ec82250d061b0c33c8015044613a473b82851d2d13a61b087a500f61ccc3df84e91c7e378c142826f1ca113a63b682851d1e13a4708476d9d5a3854274c6890ace13a2399ce93050a3ac2341c1d109b61a0c3ec85e10fae179c73b8ec9120609bc72a46838d2a074496985e70bb21a542d1857d09b608947498f070ace1a0c3ed87d90cf21ec454746838d6e09bc73541d189b61a5423185d90faa179c807883524861b2496e86a30d6a07442d1857d11021b54341876d1d923c1c7358567162e08846988d330e6622fa341c6850d063b1a3b6c6d50bc2179c35a859b0d461f5c231858f243634f46a08a9911a61db432d48818bce17642be85e10b363bec76087a700c5168e3ec87d507024e0c3af41d182aa3b1477b8f0500661a1490d88cd23c2168c0e88f010702381241ac251201e050434a87db0fb208943618679002a090c11182c70bc2179c4b48a75106a166c54f858f1d92018c2798dc4906b1f5456483f30f7e2fb44cd80b11b7e1f7c6e1414182aa050441a888104a21f5c2a882191a161f54463cd09100e3312440c69511e605541fb83ed1bc2442418d8c4f0fae342c58a832f0fe63a4a41ac69511e6136c41a8e8b221209bc733483582821a5447984db00be055412886cf1bc215443d28f050c7a0c120a0c1411069136e26d815309b6131c5fc883489b71a5426d836d201e14fc6b5869502aa0fdc1f688f32212361c6b3859586360ba462744db8b2a136c6c145958d2a17ac2f084c7208623cc0a48bf90a5d05261fb83e50291136e34a85e10bb2179c6b986850b2a362c26d86c90d6a15f42cd8d8f0f4f159c3d3858f1a4d136e6c58d730d2a1f6c3ec85d90faa179c1128e7d1b1e1ad433c857d09b6159c54845959ae61a540aa87d90faa0e046ae93830ebe1e943df8d8f0b1e42221b6c7db0faa1bea128c5eb0bb2403c1b6851882ab094424e815501e24012288c5eb0bb2144c02c851082ab16540aa804f032a088a2cac155093a1b3c12883b90f4240121dcc5d90bce2c420aac15504a235fc2568ed082ab094425f84ab1aed05260a4815505b90e3680e910284a3407c03685e1003a1f6c2f587d9044a09441c68ed10d2a408433c438da03e01c472c82751fcd0946255901f010e01b4037807100ae40ac7308e1f07720b8c75186b1072a0944440838d03924bb46fe43b99c3e39846ed83ed0bc208043ed87d707e6179c781871d0d720ee477a85a51d4616541cb88c716053c0e2f08f02a057407c036849d106b17ac2f0869510694086359852ea03f011424e809502a612742ec85e7203e1e840788ad50d9e408476684ab1dc1408625d84a71da1407e80f84b109423b3280fceb5094e3ae280ec5eb0bb21aa41d18516a037403c73b50158b1e124a1d6c7d90fae1af41d687a2914f1ecc76341df90d6077a09bc13724e50176257805d114d40462798474a01f1f6c3ea82c9279140168028d73095a3ad2802c4a1096e35da7f3c4ab1d353f3e3d687bd1d613f2e6168c690652339a7dbc1c71c3d01ae74d806b1ca13e8672e806b1d993dee3ed87d9044a11a435086789ee71a0433f8ec69df303c42a5819e980301c460048df8d3a3e8a3bcc8df10d629fa356c58f0d5a1de2719c7bf2501381e572833316190bb621783ff069e116417688b49bc31b3c0218d018d6a1b2a477c41f0c164c3245ec4450ff9194e26c8de08b1b1a347db44e99046164432985bd0e76497c47743a3858e21121b7c5910b790db61638e06846f1ac492a4231a2e212848b4421f807e08da0f6d14d0ace45020f2d0e70ace4372021c0430d261a3c34a86c50f7e07b410f81e5046233141e08ca30f0e201c68542318f7e1a5434980430d8a1a3c0f6821f046207941b68ef9203e43c413f8f8286db1a543df823107120db425084b70ace07247c9436d8f7e1b1434a868f0d26010c0f6821f046207941b792b9078232ac3c38e3283cb0db40f2436fa572334a0f2c7bf0d1e1a4c3628695008607b410f8f7b04621dac66288bd19ee0dbc4038d012042342c7e7934116de10ac2aa85fd080a0e240b78567230207944a68cf083cb07343e686e909d213cc60681e520a221841a688a1116216341d1436d8f7e1a4c807836c9c67201c69a48bd8d2a4ae4118489b86661162118c7bf0d8a1a543478693008607b410f823118f222f444d86c50462403c64048bd878231d43c388071931226e362823119021a4c3df836d9ee645ba118c7bf0d8a1a543478693008607b410f867b0ed6102c1b68cc5078e08c467b873922de15a44038d0b20421e1c651834f06ee226c45088bd0b2245da118c3c70f4a158c719916f21ce08c44098fcb08ed38ce3ef9015078e1e948728813046240121b6c7bf0d8a1a543478693008607b410f8e331f42405480d8fe706da12dc8088f4ca0371a5434786930f7e1b1402181ed0fbe087a80ad01b06da1f7c8784fa18b063e848cb81c9203d3e862c184b7039240547d0500f8f7e1a3c36286950d26010c0f6821f0fbe45b47f3c4a122e93dce250900e9c67))) (q (ReplayFast.packedGroup 6 0x3b542768dd1028f1f6c3ec86b314ea19e204ec0390a6201946bb8045028e02740a8870c813b00e429885eb0bc202720a3c0651da239ec0a380390a62374401c853109e1051e1388e58826f00e429885110725023e0e3816c8073019409b81470dc600e40478ed10d2a35dc263904311e6052416a8ed8811f00e409b80651da2019474d828900ca3a6c0a382250fb21f6c34a8679002a14540138023011e019475a828504e639ec72c8251220e16247658dd71b6a0cf4279811512ad13a674d82898d6e09cc72c40398072019476c8e9b050e09d473d84e91cb100e609b828900710db61458e9a8073051c33e806502aa3ad473d8e9b0f7a1a9448391e124be00e44598db51bee0b1c1c087691db60d842b38c7e85ab011438385eb0bc24094297428980ca0a220a3c0651daa403c73d81471da20a261438e9a828f403c73d869b06da051c6bb826f1cb214fc88441479cf605541fb83ed098e24a44798e590b2a3b620a0c2871cfd04de76680658282144409b82891dc214f435680651b72012c121876907ca0fcc74f899505160a1c6bd8e7f028e0b52032c1410a22019409b82891dc21a0c774853d1dca1a040aa85eb0bc200e48f089071d3e09d43da8e5d0d4a1c7c773453d8d1214f2356c29f00ca050409b82891dc21a040aa8ee50d5a3b9c36a86c11b7213cc47580388d8304dc0a082891dc20b1c29ec53d1cfd1ab609b814105123b842f585e10d591a0e34081550bd6178434f853d1cfe1a242c48ee51b7213cc01c88c3121e1a0c14f92f51dce1ab638f8e5d04ea3a7a341c69f0486011474f828b1af514f61438e9e851305046e8813702821f6c35985eb0bc21f5c38e8527034e0c3c72e8e7f04da3a7a09bc065028214443ed85eb0fb217843eb82250a7a04dc34a86b30cf20db438e8527034e0c3c1448e871cca09b4753428989da29d209bc53d00ca1a0c27684ef028214442f585e107263bbc6df813705111a0e0a0851102aa13246784289828217ac2f085270282069c341804b0d82392c14486ad1acd1b06025814104ee09c46b586ad80da04cc38646839b4e09c46cf413780960b1c09b85268b471eac75144f18bd6178438f4065828214443ed87d500ca3af434a84f10b45193638e830f0a4d13c6278853d82823742278c53d00ca3af434a81411d7214443ed87d9044a1acc33c864d1b6213c453a464d80ca3af434a81a71caa162473b826d1d2d14f60a085eb1d2101960a08eb90a220554353864d1baa019446788d311ae24243418e770d123b0496c853d1b62162434f88a68a7b13c408c853c8d131f6c3ea869b05921c0a326c64d1cee1a0e1438e968c9b1afc0a0864d1ae609dc72a81a71ba11936022806d02761c32032c0651231168e37d8ec089b71acc6e843938fb61f546e6436fa4a23742183c13b0a4d0b560c680d8807300e480841418282055418382d51d7a35fc02f839306de0e046fe856903961e747518ef504e638fc730436f8726050416a8ebd060e35fc26781550bb21f542f3857d1de6159c58b8cfb117e2314920920124360dbc77a8e1f1c7e39841378e83201e1f7c777439382820b543d283931de61edc75142d5860e1f642f087d70bce0b543d287b30f5a0e4c6c58f0704ee240c73443938d3e168a16ac6a7060e05541c98d7304ee0a2472a8e7709d2403c7628ec10d4a2414920921b05aa3b2471f8e188727136c3538141060e133c6d48d6f201e074432683931d5919360aa85eb0bb21a7c1c08589270637cc28c86831b59136e3538141060e133c0aa85eb0bb20a2c13a82870f7a36a46b98d6709b6403c326869f070216249c18d5d0a32355c341c56909e633ba326cd73099e17642f3857d1b16159c4118cf91ac238fc3e343078282055402283070d3e0e042d182430f4a193434186810d1237cc13a82871bd637bc807892d058e38047028d990d4a00e4843468382aa050418383810d3e168c32686a70f4a3a5c3418275050e395473b892d1d8a1a94482924105aa386471f90151d911a260aa8141008a0c1c1c0869f0b4629841b0864d116622fc92088c510aa1b3400489188c9b1e9475e8dfd0ad2071c70f85911046193484440018b1e000424f4307828205541838ebd1de63edc75187b70d12164484481c91bf90c1e35681550d4e1b0416a8e251d5a09d414387bd1cd23a3c71f900f125a3bec1838f008d83055446989091d5a09d414387bd1cd23a3c807892d1df61a9478046ad9ee61a9c0aa87b30d5a1b0416a46ad8d5a071c399ce0d04ea3852356c7b31ee61a9c2f385d90afa05040aa87a70e660b5446888d90eda159c76487210d5a0e6474b476d8b2217842f3859b0f82349a399c5e10bce17642be8f730f4e166c3d9814102aa1f1c39982870eda403c49688cd1102234c48486a510691cce2f085e70b363ac43998e968edb1db474948cd82821f1c2f085e70b361ecc2ec857d201e24b44408307106b3c1476287338b1e1cca183cf73008a05541f283f30d4a487436a890711520c1c0e28387048a08fc32e829f058e422c3758d9309e63752183c3ed07e60ecc6e383071bb91e9e35381550d7a38fc3d382d51c2a0a1c708892d2116388c90e8dc68f4f1ecc35381550d83234c48486c08d073a5c7608287203513a63ed87d7061217ea26dcd83201e35aa0e8cea70516360a0a0c1410a8e) (q (ReplayFast.packedGroup 6 0xe4c2a2862d0c96182c1dc8ac887ef18b40a4846b08d2152429381390996299a1f9c60b176d0ee65678807043229521d1c54509910e4e0a48a6686db1d9c3e54231937603a44ff41518c5616720a4c151043205220a8c36d08da0e8c729414994aa052424e801d002a0e4c11884a10962052424e801d002a02548b8845702a2455a118c4690292127400e8015012a08c422b83b9094e05448a843b988ae05448a9423188d208c42539166876f18ac32543a3838e05221c9c1530129052624e866b0cc611a40a486cb07190e4652a880d159d0e3625684bf096e461a1b7c6330bdd0c1e25084ab1f010aa63a68306807f00fc2c642878ce219ac33186751c8208065678805159105261008287094212d47c686630cd6127436387bf02920aa41b6c36d0b5a2a7a1b6c6710cd6198c33a8e40860f11a423686248403198c14384a11f2619c4234846d060e08042be86110df63e3c3ef8ac8860f0a1c2b38a8a855311b49494287893a198c33584691efa12ac3658f8084ef18dc13b414988d240140a482a9094212b46b8828685ab12d47c642a9829211a480282a91aea0a1a154c14908d240146f6828788d611b432486470bdd05260a48469050d0a2625c929c850f0a1c7be84a71efd0a1e25884a11f15052625b814884ef11b4154427181624432100c60f072105fe4b18031142905b60de91ce82ab3a8474e414988d212f425691848283131c367409d8cba199c37f40858eb63d9a035c57f25ca160202ec27d00b9019613e82812285017601c8281228900e68bd827922b900ce2628fa680131b6460a86fa800b182c5be4001806600e40008e9f000a158c0cf901d1cfe01ac1438ee0800b000401c8e9f00663dec0aa80051dc21ad435b8008800b000401c8e9f00663dec0aa80051dce1aec35c80099d9a3e8424f8eea800b00e40008e9f028200e40008065070237e402e80330f420d84422829f02aa0e8c3548db91dca00d433e86a5120e24244548853076e4bd4002817f016200240ae80851c36071c6bd4065800200e474f805d00663dec3d0836102aa3ba433f809d1dce0524352828700ca3b920a4c039000205540198f7b0f420d8402e8ee90cfe0f941f983870d7e1a8c483925f0e761c8477586bd1d9a397441182711c3639fc0e284d1071904de69a8d33100e334a04ec6bb0d723b347d0816d1dd501ae00082890065017601c800100663dec74f87af0f7a3bac35a8ee0800300cc3d086a10fb21f5404e838100021e943af805d026e0c1a02ec0330002130418340018292017403580330f4202741c08f7b0d42014c0aa8001241507463c4859a80030d842b1828b04ea35746bb8d6700021af46c7414980ba01ac01987a1108a014c0aa85e107da17641f985e7098604f40a48bf9180202540788ad500de48e41d78733040233fc65281a3175d017602e80330f4205542ec87d50fae179c0e884c301e22b5416a41d180663dec0e88d7709d23b420e8c06b00661e8404e83811ef61f641f287d507e607440788b8f098209dc9798e6084ef09cc6bf41d180d600cc3d0809d07023dec1b081550ac61d540e884c11bfa35fc00083b883a301740aa87d50fae0b52035c0331ef6055413b8d6f03a23a8c35a86b7098213a4758806b01e2158c3ce427780663dec351884500a60554261813d029202540788e9b00de158c4118e1483a33a6c0198d6f0d4211a40aa87db0fb2017c1b68eb124361e7446985631212067c13b85071ca2074492886a51d550db6019836d1ef5017601987a1013a0e047bd81551df2158c2a09103098613041c9836f07ee3a9c7518d6f1d36017c3ce805d1d610fde2b1863d06c20fdc1458d5d1aee360c00085c11b1e239435c89090d4a361a1fbcd7f1da2017c24f83b99dea1af41398e6086df00cc2a091030982130c7bd87bb1d4635bc7e7836d8d7a09dc72843078f761ee475142d59a06343c4028d0c813b00cc04e81b380a61a84905405d8d721af47558e5100ba1a9204ec0330f420f941f9901280cb1aa473f40398072019404e80331ef61aec0d983070d520b52183ce6504ea3a9a16ace7304ea392a0d9c271050e39420b6c721256a498439d406580ca00cc0b684c5013a3bbc3548e830a621a8423487db0fb23a8c136836f1cc105b629880331ef61e840aa83ed07e603c41c6816d1da23a6c35a86b71dba0ec472c8397194505b60ca856306c20f941f983870eaa1b3c7518e831bfa09b473086bd1dea1ebc000413787721b3a04ec53100663dec2f585e1013a04dc16a816d1afe35ac29286bb04e2359a0b6c033108a1b8c1fb83e5026e0b74298803900663dec3d0805308d217ac2f083f30bce0894293871900da04cc04f8111241e2fa40d9816c85ab00cc298828989b63dea09bc53100663dec26d80330a620e342f585e1026e0c1c26841378a6217842ec864b00661e84298901d033e04dc128c7550f9504de0198531203a3dec01c86b9026e350c59581478a6e347209bcfcf0b463bd204ec07b00cb14c40198f7b00ca1acc01c406589a200cc1c68da8807314c46e8403380ca00cc768836d013900ce04e80651d6a00cc01c85310a2205541128695026e3b5434284ed08ea230c4878251053e4bd40a38ed884a3019404e86950fb61f641128515002a13a433c409d807214c42888065044a027434a8eb5026e) (ReplayFast.packedGroup 6 0x23e68f58c3a91c318649888bc3117e2382478c60b11d7151424b48e5883e1faa46bc62f0c161ff423591fa8e57169c65a88d70e46189c2c382e314661ae43d1872b0e961932395c62d0e0e30ec65f87230432327410b8b051d022394437864b10c618343958b5d108231d2472c531080a10e419880e91d022bec439886d112e22d417b827308b1235e2d48ca30c5a15145d6864a914b201c660472b8c1232a43068b5d0e6228cc2eb85d30ea61c0c39591fb07d21b8437189350162085c582472b9466193638a870f08d10b0e16182d107f517ae35a872b08d1178644c82f6872f0e641ca911a861b42941cb909280671acc339830d0cca246c114801b0456235c01983fb0fae17842f5864c80671acc332891b0036235c339830d248619dc115892d00660f949088415114a0d2438d830f21da24340e481c70afe4b0c93d87a30f8a108c3b348d9806e257a46bcb6b20b1234e31b9232861b0c341a484450e39233e048808b005123363f585d30bb61ff48e68702918743b49494081883e1d3c04048bf884621644fd91e30dde11a2235c6b923c61b6423548b38f0e2d2a454c6b324b1033623f80cd0a25229e31590d08a5718dc26f870f0a55005600a8b32831300540c448a5802a3222440c0151985214e00a91e8906b00545764833802a22923dcc01511f11ed600a8a308f5f005455740f5802a03d23d6c01527891eae00a9262854f0054153450d802a14323d3c0151df91e7600a89008ee3005492d476d802a4e923b4c01525351d7e00a8e4e8e7700544784107802a041a399c0151c1d1c8600a90f48e3f00546db4703802a20ca36ac01515c5143e00a850e8d83005464f46a9802a47c233cc01526ad19d600a93028ce3005495d466b802a4972331c01524a117ce00a92308b8b00542e2446b802a488a234c0150cf100a600a802887a718cc3c287f88773011c24543ad80023a6c1408e3a872700042c3858f0b22391c1d68e08871f00041c9838f1c610e4e000828104ea38a21c8c33d01290e3e140826b1ca10c1602f84ad06090dee72488b6867f053406c42e9802a111c14a835510d23b0c0ec8f0906f600a459e838e856f11149e742a987de0f841c1428780861b2a061c22f056d02ee00a80bb0185090e00a869b15c508c63918d1082ff005461c82a6804f037c71040158e3e0054013839081a30a5419e831e804f00540bf86c0804718bc3fc401d889647ea00ac21512d2082400a801d0676009a00ec9ff0cd619c433a866307a60ee4556872102fe005400e853101a21b5200ec20f07722ab4390817f137610e419f823103f221cc426899b002a008c6488a75065e02c400e4201887e3bfa0a4c445055101fe8d5913f05d24592013c015082a41540a4866b08820a547094023872605fc100401d92d208c4096401587722ab4234820f042a01fc29883b9155a0a1c20c8e63002a110422f832512d217cc0a4846b13ba2a2c4cd88fd01be14bc2d38631153d005610480150cc6090c10a807f0cd6009c00e80231d960d1413e86cb098e25a433586710cea198c1e986a904623c7213ec9310e0609e413e826522451c0e381826720190a1e1dc8aad02fe0a1a390c3b9155a11a623481492639136e0e787cf087a4ea2234cac310122b3a189c4450ff501fe10a814908d2136c107807f0625136e33886630dfe0ee40a48721155a136c1434721975a4cc238fc3b915591c3685e90cb04de3d0a381d10f04d6451a366c41320a91b1e19a822f1f89147e09f8135000d136e0bf83939592203c56140d181a211ac234890d0a4e144c31680c90e050cfe310862313890aa620c845e81a311ac234861701a2144a0a4c3b9155a0524154833f02fe2b3a19fc4690726132433586630d910aa61dc8aad055205fc360820f13360cfc08983930a7e008c00a80d505520ee4556817f14ea148438d86370fae02c456184db04121b1a26dc3b9155a364436691c488db20bc0fc42a9959e05261dc8aad0e0e11b43f88621101220341438a551586106441d8a8b0292147c2d38a9f09b60aa42ce89bb0ed6066c21e91b90fe905261dc8aad0292299c234846d0996071c72985a7153d0cfe1dc8aad0ce219ac38687f1101a1c74143896914aa1064220833f08bd1c361c9870d0a8e25a2386c3b9155a19ac331846909922b3c0bf86c88e0711ac23482870c2a324403f85128dab25a429b8a748d9b203c2da8a8b0c222b22363c3930a8e08c611889688d83295440a8ac2855311b42cd42778826117a0bfc27702fe2a7c56482a90b4e2a2a2f9c5f90be6263235fc4af1efd1ab621191e280bb1144190403980ba00e2354c335065e27222e1c4390b85136e23684da8d4b08bc19990ca8d4722dc58d468983ee1a0e95f88408cff11141904625842a02522d1c619029a165621281ee8b1b18549da458991ba13e22bec74f0a7b107c1c3451586aa112c9cc4511869e0efc3b8888c89e31dbc1e2824b225113a63b28bc289b718d45d9449f86aa10fc1d7417f893e295410489bb09b609dc0bf8637110e22f451b8a9f0ed62dc226dc7dd07720a1a0bfc49f077205fc402846914362b3c13b8a9f0b4e2a2c25cc7551ac505fe526821502fd127e1dc86710cd6198c33a88131c8111d622592ee87ef182c24b43b987ee18b400e846b00460e4c2a28527077247ac10581108773)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8400383dd0fd6185406d80251cc60664220843f088a110c21482ab07ca288451e89c1140e29ec4d08a93080e0d3c0e7829122c602d40bc88611b2e06aa1f2c0250026066431083e5135227ac5078c5114450f963e7840707ca26bc4d889ab134e25d48b1834f05224e221f2c4070f9e073c1f2898913ea289c534829115790f960e784070f9e08941f289ed144a25fc1489163016a05e443091a11f610f960e784070f9e08941a782ad12f227c44208179016a0a864308fb105423eca156c34f039e101c3e782911c9206ac437886107aa210410a893e8557001c22084450886279c4e589a5138e275c4bb884110c221b41ea8215128505c64ef880913b100164c28007157e1cc4002844507ba05c43f586111012288439b8a9282e31cc4509873702e22a12003c00707ca117a0a2c9ad13b5001e0098229003608ac01081450832286c1fd802b000e1b8c8ec80da828b276c15582ad13de089c112827d082e1b8c0a28625098a131c27289ad958a1ba453846258026006c31242ad8452006c11583fb03a6001c0a2c0130042051406942ab93de26b44ed84170026008415682ab042a034a156c227044a0ac41568a368557089c1128a3f05561c341368fc2947f089c1128fd11e1a09a47e249ad845208ac1fd8215135927be01591cd13de104c113822504fa288c51f82150026006c1128943012a08bc10c84c7000619144af4a3f844a089c33986650dfa3d7251bcf410e1a09cc85d4a298e1a3d84134910e944708544a349ef942a19cc33286fd044e089486a911704ce45224d6c013003600840e980d3000d261650b8abf0e6a2b1226ac4d51589260619b89da91f319b43328227044a09f4865910f0d9609a40498f60802b086400a8ac5142e085c10589b714a213543e688b323d6259447c89fd04220d3c1dd8501132e34ac0cd81a3150e28c454d495592ca03a44fe488d8ee622324a7c42b085a27b24a5c34f1a55140619882ec89ab201c56540158422005224bc97701662612017c54b0c95005610b860b041600bc50b86730cda199400980250cee125c49f894d11d6255400a894f075e06644ac817908e241b2224c0130042034c6488448892f285c105802f042e004c0128021129a03544cb83af033229c40588fb502f22a1a1d7c6730cca20ec49d84230dfd0e4610c8a50834b0694590402f942e00bc10c83c7135900be50b802f1166086452a402f84320e4410b8a170faa004c01282250042125c01792f91922108c3a680d5239a066452883bb14ce13541d780b1132d0ebe113822b144a29ec1d7819b03cd13566ca836b1b3500be24b8219044e08a426a85010c5210f44a58981139e288c20480af005e2184436893703ce1cf41ea839901be2f6c4f7494b877628ca017c013148607740b7802e8a0329641dd8a3c89f70ef41e38a2289ab089c11583af038e28dc305866d0cca23ac36544978432089c009822b129625c41dd842f0c5225241d7819b038607dc0178a668723285c012801307ba20ec0cc860b092e085c10c83dd107619dc0128a3f0ac2182c8f186e307d61f543398665002608a400d8225004214c432385ef09aa140406a85450dfe0b5c5338a7510ce21ac46e84fb0382072c1c88a47077628a44a48eb313d9291e5238a2289f722cc4cb8a870bfe2a2c4b88a7b016213ea545c1cf0f9e18a42e88555153529d652188b3088e265c4208a9312b20f544fa4a6790de218c5438841132d28fe30583dd1076089c315864b04321944521886110da28fa521ca43077625fc4208a26948726044208a42947f089c3288219085219940098a6714660eec4c08a59148618a40bc81f7072a25342a2920b20c229042388a3e8ca306f43284a678432441452ac8f907762942526c74d237900be305893b0e9a160c3e58581005e405a51bc227044a0a0a518c6331ad1286e0e987d5084a473250ac33513b522461dd889093ff175c37049dd8e3e215a4e4c795120127161dd8e6c93773c9c73c8e351e4a04847d6499b83ae0764014851f26bd0c7e18f86d5063126361838f7c92d3005c00680d492c718c407949578972440c95c49358f9a17f44574931993a204c4088cb5197a23e60628b5d193a24c46588bb5042e2c1449a8eb311f124d643788632496253465449318c5e1e1445e8c9d018a2d745708bb508060c842278c3b0852085c58280e9018a2d744a685a11952066c47b892da57e07ca494d0470b2241a2395ca33117e19e44948cbc853b0a747a5452b8a86206a062c0c512622ed2062c20f193a084465a80c5146614ac65f8619084a07bc0c78cab101a20545e19311198232f434b873f23d6240c31b864d187632c439587f88a57083c64e8211102632d2062c211196a083c64e80c5029b204c65f40c5842232d40548931176a083c64e80c5160a188c4068cc1029a2fec8f58c3b125a3a020a6c20f193a084465a8815197a203466081eb1466284445f40c5841e32741088cb5018a031c4098cbf026a05344068bc32622330434b852b0dfd24c61088cb5041e3274519880d1026330476f8cbe925b083c64e8211196a21bc445933b0dc6204c9888cbe92530f2463a491981d2066c0f9490f88d61ff2484c7950f1e11a2483c6231d01241605782b926a5240e3c2873f0c9a2402121c29501a20cf418c91cb04860b5a480c6330ff1) (ReplayFast.packedGroup 6 0x1c0128391006e044c009802110a2034a012c1130026008400380d31436009422784fc804b044c0098021000e035c339866d0cca089c11280251b56066431b871d04fa1b2c29f85288333044c6d580130042035c26c80d32622142c29340258226004c010800701ae13640698a1b03a607ac0f487d50ce619b40b881ff03fa1c742f7908f0a164762003c39102261f543368665044e08941e286150b2a238c003863909b217bc01b8199242e144c29f881f0fca00941a38944804b009433b84cd2382070c2c18560903f05c41554199878a1854003863902260e442ca88e30faa13642f78665002606642838b0b241506661e2861502260e442ca88e3000e206c48887eb07ba18e43ea84d90bde19b43328227004a19dc1128199157e250c2b092370ec6329c40f89458d9609f24a1c4d90ce619b419091c10e3a34e2488c6150c721f5426c85ef0cca004c11480250cee08ac3f2857707f6158424781fd12c506661c88037102a165452840078722044c2ca821d00fe06340c781c30392109450d83c50c2a199433b87eb0eca00dc003891103320aac22580c48333089c11281990f7e4402488c113072200dc428ca1b068e113c15545958faa10643ee845b115647321e2c7d50ce619941e285950832116c8e685db0dfe4cc227ec4fd05570aac5284595878a044c1a544fd8722044c46c44fb8c46314224bc40911ed105e27d8a0d0782282a1e2c005092e0f140e484fd00fe105a27ec227044a3f147e882671fb113a6115822509f90f160028497078a186427443c5800a125c1e2859509d3105c51f43c587220f140e18005092e19941138013044a28fc13e8417031a063c24884e90166290450783c7122113a6002822713b2273c4eb89cb139a0f1c2da81ed03321efc4ef449786720cd44e743c5800a0e44089822704560f14541821c878b089c50d8447031a063c0e183b5078a125c3df8bc2892f044c0028add044e089488043c58cca19dc274439184220f141c84417882e125a1e2c0150ede47ac105811308aa00543368665044e08941e28c91068e1cae364827c878b044c22a83c51b5600544cb84030ede1124428860b0faa19cc336822904562afc4db8a7112aa492c0588d911f52218c1a388b7084611643f583fb0786112c395493f9832492a00ac8ef002921461148225064a1f74003842305ad1f76114822508320b5c002476f9596202c55f46258df20b7a278c53714e1110e48380e9105d0e76201860303c10a86150839d002a135411582250f0a0c841ee93910b41105e05780b113a50e761ce82a0878b10bc216820b134d0e7626a862f132e2b14105841723f6005400d93190fae00841e283e3042e47ac088839d121a192a20bc0150c5e4c641ee83c5844a08ac1c1816f237e21844368a33136e0abc54d439d8a3a00540128677044a192495c88508733073445a88b70356218c1528ed2872f0ca422c417183aa05c2186c32916d90ab62168b6c8557203456542a1958a204455f41718fae11448e640db902a2afa03fc6190b29001e528898112c9001600280070882085450a8de6800b001c00280db07ba08ac11283850706070c03f822703321efc13e40db80fe00140038441087e11141ee866d0cee08ac112879f01b6279c50383272722089c0cc40db8cee001c222843f0cda1e7c03f800508820f7411582250706036c0b8419983320a84186909a85430e741cb910e8333453c1cb90a482e3089c11281711402092c85d911b221e0e6413f9093038a3d420b8c76f078a453a06dc0070cee111421f866d0f3e01fc220822701b60c9c27889de81b7089c1128a010ede0f14894826521d101fe003843f14650016003843f1466036c3ee8005000e110421f84450ce619b433286770e3a05c43cf8761159627f4113807f0ede2afa0b8c0db000e111456580150ce619b43328677100a390206dc0070886036c22089a7134a26a421f81711355036e0038441087e111406d8a2113ce28f45038171844e0894193824b045e42ea06dc0070882006c0108443042a04440e7843f085206641508219041e0ab406d817107aa25ac404895e82e30d3c3e7886f1c9205c2150c1cf042a06640038441003600842218111087e004c10780d3055a0a844e68949055625fa156c0130042034c4e5894712fa0aae19580e926f10a8610a87cf039e001c214834f054221bc1ea896d1286398c15689588543001c21f8429082e392473182aa8333001c22080210f9e10fc2148013004a08944e38a0313d627b44a28407069e1894731820f13ea06644bc80d3163202bc0bc82a08c4b11045008809043227e220bca3b13c6062c50f40db947220245174005800e110421f8445088610a406d800513c62b4450f89bd1476280c14887cf080e073c1a7882110de0f5410a896c800b00140038441087e111421487cd082e073c3128a2113ce28f4503840b05220d3c410886f120e08544b84625900a001220bc005000e111422188051381001606d8005002a001c220843f088a110c21489d9157626cc51789f914262ad4148834f0816073c3e781ab10c2105c1078990882f357c10a895e81b7001400a8731000e110421f8445088610a41ee8e630fd62f0c30a80db13b22aec51789f9142626444188a8514da1f3c1a78291080e0f9642e916281b71cc40028bc30026)) (q (ReplayFast.packedGroup 6 0x16723b7c1cf08ce11943e786290ede1744435924b129a29e23ccc7990b411db63b6842f0c5a1514108899d1316263c3ce862913461e1426b864a8f3b073c2338465126a21bc0fc895f03ed1dc604981ca8edf17c4475476d842208644c1475f889611a231ac63524711cee20992528e57107c3a7928c8a7b0d5429e47218a82248a38fc60b0e1a478c3f383dd083e1a749378ffe8e1b141c62b47038c42188c5e844fd888a106430a84fc8dfb342c4e48cfc8d83164c2c790a68d531e843aa80f08cf3013c11146778c5a15045934673a14e163c85440ab8db202aa0a0c6b51236010c0a046718d2e1b6c00d4005800a25d2121c005048513f600284fc8c4b0014312466d800a1c32332c0050fb90a76002829c8c9b00144ee45f3800a233a2e2c0050c9914ee002890888d700142354523800a22fa286c00511c11336002890288d3001446b42e9800a0ba205dc005017505fe002817e831300140c44449800a220220bc00510650ec600287b8875f00143da4391800a1eba07ac00501e90b3600287ac855700143d542a7800a0a9a150c0050a1909ee00287a684f300143ce422b800a1dc2114c0050ed9089e002875e844b001439d4107800a041a10dc0050e4107f6002871e83d700144a14171800a1c0a0a5c0050d81051600286a88217001433c40db800a19c2014c0050be5008600285c4803700142344015800a00a2009d2cb0fd5001e00286d90d72148c0854005800e052c13d8004800f052c0a2801501b6115420b8013000a001c01088f912c9004e0a28015000a001c01080130452006c1158333065a27f44b289db089e266c1e2414b804219b43328227044a1caa0a2c00514a205141078215089100160a58021000a10546ac86e30056133410c82cc82af09b413c8f3e8297220c0fe40db8896036a0a2c0210452089447a8004802b11543b7814b002a0e4206dc787076100ce1ff81ea804300cc33986650042036c37d86fd068225340fe40db80661f5406d814502ae085c0a5415788b611748e6414b8ce619b433286770555051666a802081b718dc019813f02ae1d8c0108171006619cc33280130dfe123424883af0682256406d4021843600cc0a580210a56176c30a81fd059a11742664021843605c433280130922008430881448043086c0108145828a07f2010d3310041086e0b880330cca004c2a4926b0296206c413848c83d30f1c663417183d200cc10d8fed0042116c22e898926610086019814b02e20c94150802082e308a4112817080434c4406d8a5d14a2036c339866d0cca19dc538802123d60aae1558e40804327f4554842d0556221c4ed8997142e008451940db94a2036c4bf42a1842e00ca10dc1e900663fb40a281fd04260a845284145806611741a0821b028a0b3400584cc859b26444bf41fd8ce619b433286770a7507a601981570066085c01988d906820b3c0f482cd067a294433286730df600cc192897f102a0aac55f8887075e253c5198a870782261430c89970806249c0fe49858fd64ed43988a17138a08344cb497f8cca19cc33686771c8107a6339866d0cca19dc8ff81e90a7714ec72048d98066052c339866511b21bfa49cc0b51d5229fa46cc6730cca24e430a86fc904f25642484033904e00cc10c88d8806700cc4bf8990904f2684019c033104e25fc441c98514a1209e019897f11b214ee562881314a100ce113822508b6117426685e323f6220c29d8033104d26864bf839093232b144028aca931317642ed91cc930b0844150498190da241a4bfc00712c925f6422804f0b0525e62ab89778c6207424bac41901e925c696293350ff104ee036813b0b0925b63c0835d076525ae2ac86528ceb010c1cd42fb884a37a2129c6910d1e1f9a01cc0390005090e22382950632094c3ea8423048619d40eb82fa8487108c3ea8447052a3c24909824292bf037c0cd92c2921f18cc4af416b8f1a05aa1f7c44707de0d7418f48478866243a259c5df108d0b0e00082c2819b185c0664307895a0c1a144c4b30511257e0de8d2e90bf000442f427b883e09ea0f4c42303d10ede30383b692b3181c47545eb845617aa4aac6111499252620a88768d1b181c8d74085883e021210fc68d043d251e3488e328e0b03145ae46958d2a1c124a2c0011c59154e2068552856b101c15a4365881a0d924a1c7d51b0124462198ebe8f5b111c3d6490f865a3a621c5cc570715238e1648dbc90a31a3c53140e187fe0382327c4110c9d207e05992868fcb108c6a6475f88961d7a14ec633243e0a7448447dd8c6624243fe470d8c66189620c844509f916562ab8e528a17066c72944fd921e48b2278c32b088513a695c884509710ec61158227076113561ad81af24f51336114822b0fae11141fd43c58faa37ea1c8c4d514a109ee1158225264107fe386826504f63d4a0fec8412366285c0b784e883d710bc6ff82ae83d308a4112862482e3108c16f402187762db2003c39102261f5400384230042473445588e281a702c422140218226008422d87dd041e1122010c4fd000e108c1c8811302e232440108445089e236427880d3015229444db89fd03330cc422140d3800e108c0898021088a113c1148225004b0d2416b4021800e108c0b8839102261f5450d91cd11560872003c1130026008400380d31436009422d8004804b) (q (ReplayFast.packedGroup 6 0x10240f140d38a6e034a2f0c5e10432209246dc7c51bc21f2a412c825106747ac41948d381be2be232cc65910dd209641288339206336a412c8330bc22c9466d88db170a25344598cb1104a101468a8a6f0ac920ce10885e18bc200dc5924825885a234a2f0c8130bc1120e2c187d70c7625ac24145e18bc22c9441380368cb7209432d4827a3d620ca2f0cb251242178441380368bc334dc10485e110650c4e12582f712221c1c3b5831292474afc9a945e1a63a1c1c4438b25006e317c6588bd5049603a42f08906924322c466c491ba6fa1592484c909016602c45a04909982602bc5b948298fb2484a09ac1351051205e09a88168cb704d432d4825826a209240ec1351039240e4038d4091b7204469e46cd824a3462124c6cd093e0c9412445fd8bfa1ce4721454b8c12152c5db412b8e7a3cec095482f905e1cf2469c42b186d22fe198842d052231f458d48b19026336a1d0c34f074121ae19d93c0908f14dc68a4833900a3502416c90701d210e41488873112e4c9417c4827901e34f2410c8051a7d1ee6371893885cb21bc438882111460b923dac42308d11b7e4fd82798c6e09e2177ca7f02f20d3c11783bd05dd09e63fe877d04f119565088522847f08fc87f897c8c43157400d45a38d2617122cbc90113921fba27ac46b0b35119631983dd07c647ec9b0866488c718cc2ab86110faa1f9c8f1875707ba0f8c33286df23f5118634e8488826b119427a84450b2e168c09a8463104e1714334866f08c2199445f45d18e1e19922cbc4f5263a11965668463104e2024560413589ea197432f81350b46118620c8416826b209c09a85b5151104d641386450cbe197427a8463026a17e423084650b46106420b8a8d0ba23f9437186f50de627842cb8a768ba304d441385f90e62042c4168a1c8b47209c2d1880f158d168e2318ac089eb118c3da882688cf184401487e688c7118c2d184f50ba22b4c3e68135104e17e40e6846708ca08544b9865513d2357c31088608cab04d441385f9039a119c23282091292270c4198a088ba313d441384630b4604d42338465100a4d742e8886f10d608543dc935313ca08244a489bf120e2812310c655116113d623184f510d62b342e8c135104e17e40e6846708ca1f3c31085d089eb168c7318a8908c613d456646558c46195227ac1351082168c41385f9039a118423384650f9e188445888db143229749da86e30c2a29cc27a8537042a259a2d1c463108e209c2d18a5a8ef313345c185c48e53111431b88d304f219d43fe45978ef213d2231c903108e294c33f8a9d0e521dac23182091371118e413861f08ce118c2cb4729908e1ca45294903910e28d21aec35d1489211e413880d108e2b3247cc7890f89211e48188470f0a23e446c8a1891f3240c4138813101a23e44238321220a28d41ee8135138a1cc43f585d50f55240e4818827153a169c5444903904e2034566884710761d341ef83dd24422fbc33a827891f32b3419083dd158e20ec54448f58f121dfc00d48e181521b8c29547778a861dda46cc74f0f89235e30887eb0fce0f7c37986ed03fa193490382a6919f13646ce482d905a23a443588409107157472247ef8fae47ec01683dd03d617bc1dfc6db23c506861a783bf0341194e37a87ee8907120c24285c50ca63c62416c13508c2119c0bc856e8c03183c300427189b214fc69c40cd8c2e15340e984d90c62258c06685ef01f603fc2af8014826b09c409a888313251f762c9918c8ce314fc6e94135826a2662312c7551c2d165e0d182af105a165a09ac135041e168e4068a52826b2b343ee88cf026a2b1a0b2c1c300fd04d606b86190c6e18943da40d78c6e18643ea81d307622f0c9888a110a461cfc3a586710b8a13342f78561003e00440b2807f01ae168c09a8528919f1f744679345158d233e10787b4917f22fc55085b5150122fe2d785a71519220e01b820d12c1063e0c7807e910318643d64847958e09c44098aaa9067188c4a889068fff11443ff482784e22aaa3eec20f1026294a3daca53102a2b02329c7b50ca51ee64b7880512e51ed62ad81068f5f184431247ad8c6e1892138c21904e2294a32ac2091385180626c895d0aae07640eb8601037648e2300c145002a12142bf427184e2253453942718c02299410889990caa14d4138430d87860c323d3c48918ae1a743f3479d87d60f8c2344775889e11a23b7c60b0c951806300820b13711db61aa8c088cb3218c2b2427188c21194925860304e1090e19e82428c0323c43004655842e259a30ec6290fe918063b782170422187432a862f0f9a073c23384650c0222c4457886110de19644b385651d0225348f589f28cb32504740897b0e364ce2300c5f10c0a1804325854b130d19563b7861d0422085c3ce88070f9a073c233846512e6268c30288b110c215944a68a7c8c3b084410b879d085e187431486270caa25cc4d18aa50a8a23ac4a685d5121a29f42ce80df0aca066c49646558c4e18a410b879d093a18f432c86550f4e1e942df88ed12421dd445987a512b223ac4a691eb0eda17543d5895b145629ac4fb856501d2211c43047ab8f0a4a4a3d3c81115811e7610c8a52805f1824017476f842e084410c896f133e295c201842f0ede2b4c31688eb129a47ac2ea8a79140a23dc074886110da3acc0f98aa30336) (ReplayFast.packedGroup 6 0x31ac4028c6c939b09b47ac49cb8d3e23d24e4c4d10996010c24849c78d360b7405586fa93874d8438e49c1841e0092039d27500e616824dfc8f50f9108c63c682308d370b7434d82d684631f143e486910ece19a41188e8912d9098e91e82628253261493f81290e391cb62f3872d07f526f62ae872d2102006a4d4c53718a9225647a88952101267672d87c6932f102c2048b668ef310bc19889c0804b00943bc8901961a210e40a8b2a8ef300940148b0d101a2cbc286c32107ce0f4c3c2877880532c344098b2c804b00946488029020f041c17dc8151026353a0e8c2fb017b20344098d5280530094648802905f61f5c19083eb05ce210a014c025192220344098d53220a017499e8321197e2f8c63583eb08520cc4483890110da325c45a83ff1ab5009605e8557004a07440df81070c66108c30884630fd61bbc01484f51391074601280bd0aae253c3d582fa804b02f440a880d102600946a88d4f0846184423187eb0dde00a4062c71513910096409880d017a253c6a9805d018a00944df40c580ba14344df40bd818a26dc05e80c50c624cfc4cb81d105f5265e05e8165a67e0c841e983e720a2171205ec0c5017a06fc882810702ca31e46738cd316c6068464e416593561f5c31881d3084218645e185ef26aa07ac0b285a4820f339c4078ce8817b041c0628d05017a210c17d8ceb18f22d8c5dd89a910c221b44e181e690870f4c38783210f0a18c463988431c9a263c3e440bd818a02f44cb82fb99d620146744107818a0bec0df81b7020e2ea217dc0c505f6201467481b7134d0bee02e8cea837f33ac4048ce6818b20544068813018a26f401289cb0c624cfc4df89c6804b204c4068815004a353c6a882fb17864c444e486ef02150096409880d037e4cfc20d881323d6389c19083d318d62f8c4ce85c5033202a401249bd939a353c6a88c5313792736318933f00ba271e6a981d1a76a26cc2ea81d0837f389c6a940c59026203440a81bf018a271c4e5cd1d028e2f845c88d51016247ac0cc8c68938f26fc64c8d3517ca2e546a9884110c221b48d889c38336269e4c589a6937f47ac3c2832107a60f9c4df877993f61de432a49bf972631ac68f8be30662034a062c1bf101a20544df8c9517c235441ff842f220a47ac062899f18d20eec4e0cde5120d26fe0df8813101a14346a98997932e05942d0450da20a47ac508832107a60314214870f0a1a31ac64b8be30662241c1ff8dfe837f204c4068815040647040df910500ba26f465e8d31192a353c5c886f5138a108c61541bf993234d46908b9518da0ffc420853701620cc4216886710c6213445b812d08b2037c1dd81bf198126f606e8ae10f1e17124dccc45120e2eea4dbcce70b6a334a4d2c569007d033e20d80ce920318c499f878512021ff41f483e7083628442e28915047600944d291b69367250c52e49b180861f2a1c5c4890d3a0e2a4d7c53b120126b659d890716a1112630a8448877f0a9c14e41eb877e07aa4d5c4230baa15743f5898323c526a624b8f3d02f2332a335c1b10376032c3358dba934f394c2ea85229297075c9d747ff87ba0b5a083ce530aba179406e87ff08a2318c083809104a9194e211874b0ca5168e1dd894a84df134426586930921095669c84cb0b4613420c0cf75224209bc8a240bd8f0a2fcc21081810b421eac05e85d504a926963eb92af089e0d220b2c1bb036202f40b242fb8c32108413d871505f6250c2358882934716d462c49a186622e824cfc33118d1267629b899b9026347a4ccc5371999265e30c87890a4523062ea88c0922b1bdc378801a8a2f144c48a8516932731642da8c688d7f0004996402587d208ec0124289a6920a2435f9184930b1c740048984932319ac0534107820e157c729498f8d861b1400d498b8f1216824c4c55d0b3d261e3bf8942930b0a6416f497d974a394a46ac1bd11a9032e0dd897c817b02f406549838dea1d924bfd00b1a690ade9629335056d25f60d8801492f72cb44078b2a92eb2f8c4078be092e72f944b7c80517c5259e59788051659248619780d2906717841af841910ee2c944b285e11922259c490883292cf08241af4965841e0d7a4b0c7ad12b5257e222827892b734f44048d4092a324ec5f786ed029524460a587c486bf24444a6835e9223336c1af85e1164a345430588eb19fa14d41088b850162492c433884d12224d3a4a7c4231075035e212883b01ad240e4fd817086bf2c941af80368197032c00a435f86be250211ac233046a196a1afc5e1164a0d7c8f5890319b620545c28c5f1a7a100c4a78c2326a60a444318905110e22dc3718cb10dca29741dd8c8a929f32444fd883306ff114413c435f8bc218645928cdb102a34f41bf895106bd0dfe5e1874f19160ffc1018bd5085e240c62f890710da22d41e3845886bf113c21281d30faa389c4a78bc326221cfc3a5809d054e1ccc945837f06be37d403f494f884a2f0c5aa80f50e7e253a4a8c9fb0a4621644a7c2a70f063d6a3bec77d054d250e37a86ef0035250666d880d1a8120ce62f8b851a2a034c5ea482799b6205469e45e19a7e209c10c88330bc1244619c8cda8bc32c9448185e0904f34dc59285e11222209c496cc5f0656308a488c91112922c942f08921865e317a488c8b11a6d240e62f833119b517862f08d3e904b)))) (q (q (ReplayFast.packedGroup 6 0x117c21483e9041219fc22a812901be4dcc647869b2416133c03d89d3025e19044258afb10c62f144b78be70aca4752094c7c90ed600e4004853f0a62009420a801920aa4a444e0863108be10a41f482090cfe271c0548bd304fa307402d82d309c21b8438389d317a601ec098884910961904436893710c61fd44d68a2d17ce170c6374009804a105400c905500724a443188e4d08be0fa4104867f0012258c09486c3122a0804322818183022f5c14289cc82531f242688789011624546d940098c62393405f86c5131e3db426f91ad0996149c004808b1b6502fe09487ca8073009420a801908be0fb41f5863d00721544173867f037616cc4ef40398c62009420a801908be0fb41f483e71382082401c89790c020dd408a81b10f960e4448f86d90a5100e601284150032117c1f48039022a1f248fc8789122a3ff416e80f1009602fc94780cb0baa394a0ddcd09100a342a01cc025082a006410490550a664a4408a8bd300722a540dd41b1a6e6323c923403f8fd2261c3e24019807e324401284150c7a18c400c85511c9a278c012803f0c7a324400c85510c6210544ed87c908d6176c22d81668253132406784d0803300fc0128631082a116c5ad8019022a059c36185db0a4504561fa8230803318c44fd87d513b61f243e5846b11ea1d3c2ed8299112a059c0088019036221f42b6407d91ea01ce1c887c480b71f244e587ca80af191400180571eea09a4890405784fe3d1a01fc057007e155c94992eb07ea394c02d84c10386160a02dc0250cfe270402b89dd007e155c94992eb07ea397c24e804311ea137c3c6929112f2158c31887a5082a161c69c8527191e499c4c28223097204ec11b403f93ba015c31880250f4a161c01f849d0d8a1b0c726801b02521b4c14c81150a7e258c48a8c8f0402132c03992eb046e14fc24e87a5082a161c322845b00b60b1c3d08d8d0bb61afc1be807d1f3615ac79a407d80fa2344900827320c6141489c437da2fe15ac837405b89c60a7c2c3837d0cd6242c02d924100fa12547c542378c8a16f4476924100fa3d6411b8f8a80fb01f424a912f04e645c21bec0031eba1a1c375407392c64a4c03985d51b19045602b803f004a19fc4ef8115098e13141be92eb0c8a126c2b38569039241ea24dd191039215ac83a437da5fa04521b6c8051a3d0456012867f1382277c31e861b00ae00fc36286311c9a1b0c00d84df05321f6c094841513c213041b6878d25d6079416482c71c6e14841be8115082a126c2b385691e72362422d86bf0cf1126e20a8d711f0e116c2f7856b137a1afc798411584e6126c2b38fd7022a409a24dd023022a3f521becbf506fa159c81b81151fd50df67f08115206107960f2837d0936099c7aa85671ebd126e7a785671e890df613f82732192159c85f41e583ca0df41348bf486fb449c2b3911c86db18c47268025082a1f1494985a10ece17a41b6837d09350db60e1836d0cfa1a041338f2b0ad23d52340cf450ad23ca233ec27f04e621fc85f436d86da19f41348f710ad23cba33ec67d20bd0db61b6904c807f277402b8631053e161c31e83f50f8a4a4c11886910aba154447986cb0ece138c35b83611c06323c54a8073091e485c1648681010638742d98d2504ce00fc7aa46818dfa201468443f58f120a1a118c7c525261a442f286cb0d6634e2100c4c500da49d42724129a5223a243c6843f040208c202bc0570c6204a43e587c90f120e4426f87db24721e3494881c7099e21ec2bb412980ae1f243c692910f1247e44ee812904e214fc4b1891509a201b493a8dd90baa1a2a094c49d0f921e248fc87cb0c6200944e0867f0f4a161c31e861b13be04a400082c9057a0b1c34f819f0036133c26f8e37129626d499385f282530a0c06783f503922a5c094836d04d619f62b4911c87eb0fd413a8281217e0724340904887eb07241fa826720ca44b21fad24521dd0db62b490dc825315a48b540cf808e3a1202bc0250f921e3494887890f9618c433f84150c7a015c2ab875507221f6c14c86010aa214cc4f482c9058e440c1c0845b1c6e15fc2ed812880af00943e4878d252227744f589e7152a276401291f90f921e2448a89ef09c61e3494886310cfe1e9420a858707ea3c6493f871d06da0a64067848f012a19ac02b88231226431486390c1217e072433e84a121124122489c27521ee423487784a1072a328a411c28104ce44c489684a1092a4ab45f543f5804a47e43e48789122a27bc271878d252218c433f87a5082a0a7c22d81c9038e2a5c78c8e5324fe157c1b683f506c2416c48989a5122e438c86e908521be12d42b48822934b09ac4d2916a9227448c88e84b5122527be15e82c701e2011490b84dd13db032c72949eb804a1f243c6929113ba18f42a889e7152a071c96149e9800627a41408267226d27a68bd826b2241279e3e58415050621ec00082bd0d3e116c1b689e586fa0fea0b3ce4d02ce278e3618523128617543f487bf2525059e4fd87c90f961e343c488f50e9e42044de81671ca5278669c84cb001212440cf804d05bd277e7b58d3293bb082401249db93f61f248fc878911ea250c291829913fd267632e90448377011404a81bb25850fd616f8cb307ea22544ce49d98c621d8a340c681211121f60eb887c93af0cbc221436da3f20db24e9c32f139f) (ReplayFast.packedGroup 6 0x203c61645fb839a21749a645d18c3219b22e1c547258516f635d8e888b771cfc00d456d95ae29fc57241678aae26aa03fc167022601fa1fac3f50d9d158e21f873a8aa31f644b5453f820e4832299c1d1245114161ff89968a030024419435d8f020d72266c1130a0913063188e02873310341cc449b87761402176c3bb05d9116e206890485d3106c17443e9902a347202bc52900ae1ae446143e5885a10bc5d043db883e042c3f543cd92722e521c0ca7f180d0bfe3a584cc85e3151c29442e7902a31a216fc7ed18f10b1620f87590fd10afe08587e8848f10340e6834f07c908062a38d3882cf31141958c02828f4cfc3a9801a80ff302c19b8bf0809f091c027804b00fd016e318849b23b9009660281e28013009420a8877001100e60e18594805700ac2608f088013016c00482b70012009402d81470071016e012867f001200e431982008073002401c8381058a0ada01cc2df00120adc31882df0012009420a896711560afc0b38e4d07d2116c02d86670d8600e202dc05b007d0afe00482be85bf0094222863323f60b7c3fe878f0d7219fc004841512f632444a18c5313561fa434e869f25d6154474a8e52858b2d6c94842bf964616cc58a416d82da000a15ec04709210ade5978809165509063ed93d084031ebc4bd41479cc6259a02bd05900ad029e881883905b1015e3188529121a43b44e14009804a2524053807b0012015c6488237065e009410489750c4619142e140a78012015c05382710a7e08c2053c0250402051c0538009082a1b3c82a932f17a5080602b8963004a0804104807b00ae3244004823712ea0cbc31185c30a622762100c0a700ae32440048025082a08dc367820920aa25d494880e90481029e053802500ae3244004827112c614fc10482310402132423e82df047b0b1415f423b997e203c65e42018b760802053c025064a015c64880090412029c0dd8975046e14e40418f98814f009431880090d9e015c3eb8445220a47ec15b8601014e051c29088e30505029e004802500ae32441048975046e03a43119105056e1b3c19280a700f6170c1ed85391a0d029e318844523f60b7c88284d9082a21ec14182bd058e08ec11e80a70e5a27b2162c809101e354a02bc025041e082402b932900120b144048b9517ca34844908c6c858b2f840f2cc69065e079211bc23718d10afe6a788051aa1045608a85a0821f1f5420a82c9057a043c99887e907f608f411c8726821f1f5416482bd05e20f32036c2e70d91015e02b8009004a1054290810f0412323c15f814700da493493a8db30d3616ec264891d09210afe00480570a4208c40128057021e105482a82ff0a4214cc0c0426b8db21acc38e416d9dae09aa087c0570a42002401284150412323c08782c5028e01b4926927502da490c2dd89d482db18c426482bf24fe4aa424885570b2a05b42cd42bf8c6211143fe82df041e15b415f42c580ae00941048c8f034e14840048415046214cc36782c524fe123414489e910f606ec22d800105920af412282f193ca1fa2162c0250012015c29082310412323c0d38325082a0b7c107856318a60f342a84057804a105402b845f088a0b1400482f0858b009420a805720aa0b1400492a9239e4bf402b929117a50b1601280570589159e4048c6c84d7444c135915c85bf11142e842cf887e20a211bc80f18d5015e0128209064a002420a856724fe490c4e08057058e0b3c4b4892b0ac6478c2ea868b0505015e4e080250ace4aa493f820900ae0c940048415264e08dc164856323c61fa42ea86110eca08e44f64237801200942b3927f24864aa402b841505be1b541418551038e08dc72945678c6200941048057064a002422287fd0e1e14ec107856719c215b42b142bf864a0afa2b6d105088a1f5c20a866d18a6176c9384567804a10542b6823d04760f342b3456d804a105416f86f50acf00241928025057f08242b14057804a0c94004841505320b04318820900ae1c7435c820f0ac6478c2ea859a80af00941f482990412159c15e82bf052e0c9400486650e2a083c02b8c530ac5015e332863100ae1ff22b1c97503ca203c5c98c6b01a6347a0f2cd1d18d2034c5c840578f1e002402b85511ca616544d5823703c9154631e85510a66158a0f2c2830d262adc2ca81e5062334c44078d3280af071c2b682830622015a2b6c1c3038e01540654567a52244142fd45638d9e27a2282c02b015a13063718dae89371f54308895c87034414948436f8fae0dba1bec68f15610b9e35a85a0846f022c04885e50abe26442f9423189a2132c349924283db069c40041b1a066451408d8f74828f082454a41298a6e051c4048d20822b15743cf40198c621802004c025082a21dc01284150032117c1f48009192218f43188129022a1b0c72689b31286346a08ac551022904a601280090032105422f83e90f921f2c8fc878900b71d3c4a1891e8073016c13e4009804a105400c845f07da0fa41f389c1041218c4004855712f218041ba92930cea01f40d889c70156213c7fe40098c6200e47268025082a006422f83e91382082482a867f2522002429f81290982131c4c7823126e607b416b423181563ff40f6c9df13a604be0aa85670ad204bc1c081ed1ede09cc88c412f9e5a419c139905c825300e4004853f0a62009420a80191382)) (q (ReplayFast.packedGroup 6 0x226a042c085073a15f468b4103877e235c37686f30e8a0a9c3264085873a345c042810317b102161168d470f9e02141ce8d170c2a073c1b9821a845b0e7468b8c2718c20d940428cb5019a0a4421684010762350c1e18397116a21b43f482af01be223469b4085810a03361038bd8810b309c630829106ca10b4200839d1a2e18540e780cd1a8e1f3c1068b89010a11649ba8373056a3234694884110c2219c0d5888f06c60c02042cc2706ca0e7468b820d17120a442008615116e218c4458301045a18e420f8085252e11246944639984e10041b2829111162b9c18045c786e63232066cc2718c20a441b28401073a345c30a820d171218e420f80851a5217fc0668861111207840b7929723c608b42e340cd8c720d541ce8d170896309c630829106ca033445c4639873a345c6308365184e0ec46a1842d0802323431c83c908b118e61ce8d17184e31841b2844b052222d48f780cd81be0332081c1030c721fc23abc4850a250c0618088e10565171e3718300889305bc96643bf9b0a235c23387570e2e19321bbcb5510761d3449d83df07ba4884376817100361fec35987c086e74ed49ba42b596aa254214ec29d0dda1bcc1df853b0e8e220a14ec6151c5e361422487590e2e0a72158c6330c2a1f5426c8543111a252c07f80bb10362c3c37687e3135d0a9644e886303c207741b983770b8e0ac415282b4911b18cc3f8c5430ec51dde44c92888afb18dc082857c83fb1bb437981fc8a2f1fac8f18697044d03362a186370ec5031e31880c703a613642a180cd0a2d1a0e37984488afb1c6c3bb439d88aa138c01f437b88d61ff2027c4250c324c4c02743658652309a162c7b914b900fe01f8d16848703fc00a403f858a1fc401f8532843731846138c8d06f632d201fccdf041a081c16287f108620d945ec8b89274215f44a78d29043632d41e0898d191a1d3c01f8d37055e2234437834d10c60e7201fc423007d086e19e82430436037c64686830e7915f66138cc703d20f046468cb506aa02021cec57d07390d962188207041a0d942118bd917123184201832d1016350c4fd894f1a52245c646874f14ba1bbc4888cb5123e22d443682af007e34da488c74f1221245e201891686cb1fc41b293a0931b253c694842316f2271469b8731007d0d9621887cf184e2e246308291065224e41b286e3131923e60438014807f23e401f498d94ba32324c3c5470995240e1d7883b169a0f741658ee291f706140c880148fd321b493c479f94ba1d3c37789030f8915f60b7857c8b97155c3cf436f854e4cda162c2c519bd0c36443853e858b0834162830d171214cc103820d260a2f646308d450b9632d43f48d37018a14fc190878507a60f9c1f5870f096601cc694861b06de15742e285a320a23232039c78500e51fa62018655855e21b445a891e8a1b100c1dd8459116a22dc43688630a19172e4438dc08a1b210469685cb14610c3666f8ab3171223ec613893918c10b1666f82c50caa2614186850d1a8d1e3e99f874f11f226ca286c6310a1a031420b8d291a8632d40d08c8d18a61f8c3fc878f0a76250c91247e38e1e09ec2e2872f8a76220a20bc42308c61bbc20b4297852e4c2a186c985058a19546a382071c1647ac36f830c8b97066c0fb85cb05d91b7e190878507a60bfc1ee87c105961fa232ad1051a8d0b16162820d040e2e244c3898d1a8e16ee4fd842314221b7c32a83e70e5e48942dd87e88e5f175437789430fc6240c397498d9a6e081c6a18bd9196a16ac2888d290fda32324c3cd37184e2f644b78cb4861b309c6a18cb5061a3182162c2c5110e351a162ccdf130a34dc10382c50846350c6a382270cba197c20b85ab1a510b169d091eb044e350c61383e518c20ca449c8b6d0dc60f241628c8c930b08345c4496f96ea29fa11cc239002911a620f846892d70cd449ecea5018524ae19c8e6e886f10dc157491f885a0cb473746a381860f1c44586a2923b0d3c446491790820f1c4934913816a4e5c53f437b885a0eec1a7837b072d0d9630180b506ca2db2485c3290065241626f85ee91d3151426548e3871a2632466c7850b4123263c2819b0b41008e3c280229187266c66648b193522bba44ac887196121fe61d893917f50e5e200842d072d21f664a8809193119f633e8b948b7b47ac61a45159162337223ad28b08ea16f428a487b9722203c5c94877a3d608da43acb95100a2e4a410c8211a810c9e19391f683bf077c474443790ea24f421b484f86622cb21d3c3a71a6514f620d87d70e9e29744fd86ef11990a6e09f85ec81fb0a6c07e43f98e9e14f2174cc851cc6325210dc21b07f20ba21f4c3e9199920e658e934d182d20ce4048d1c90531b645864823a3d61a1a400cb63102a2e423d7cc03102a30b23cfc61126c6118a3c0c97907211d962ae8a448e770cd406146818d022f92396cc310e4f203460146fda3fa30c2375cc31101230b2370d2bf26991b664068b2e8dab2e6c3748be281fb111c92940f981f203f400a46d3977620345f246bf880a100c59c46b997c220545dd469d993a205465e46878c7a06fc78a88151aa10e061c08b688d0320245f0467d90122e4233cc53715e5159e2b38c68826b04d4464466b983e06845fd4665901e347215cca7f016a0ae2320c4111eee28b40b780a9070e326c16e4601985e) (q (ReplayFast.packedGroup 6 0xa4459b845b0dc60afa1adc3fb02160b9c10a835a86db0db46904373906634821b2c2b70dd603a4094832b11f90d6e1ad8009041e0d94430886d120e2c721b2cb770bf220e21adc0090c46083c26e835b12ce3a0437e886f10c64d4c43a435b88260d941b9858d23b20a44195835b0cf9149e2938d310b7233da293c5b50b66341a27ec32b2511137631984fd090319fc00484390c4625ec30093291d0203a4148832b14950fee08580bd07f6120226ac08d11f10fee1fd8bc489032f14340863309fa25d21fdc58d079b19fc4b9410b85ce02f408583cd1282336c4098d3f0b1a29747138d150dc62e1449c879f18450f3699f848109aa137421c933f0faa107c3a793b514ba1e3c5ad895317861f2c2ed85f10dc60274229872d0d1e006c14886dd07f60d34293880d079a3482293c1cf199a33ac5b180b50f9e103442e81e289bb1b4c26e850c8a330f4c99f83aa8a1b2eec4098be2890312040e844dd8e9e254a26ad33f06c612061e983ab8756254a213cb7f0b662dba1edc543084d0ac626c85431a7109563d585470bca0952085c2e7017a209c31e853f0d0e0f6c2408815041a2e4415883e9018a0afc37189390f5e314c377894302161cba15fc41f244a0afa240c63d0a7e1fb44db42b18c7a14fc158868687b718f410e80090f5e1ae4343863d0a7e1864988848107b6210a240c63d0a7e4c4430c80090f5e1a1c58683db89f60fa437680c507b5119e06482da8863155c31885470126132c24089ed09c203ec29344278126258c26580ff01f6119a1a9c6310fe10bb65dd832917350b9e61a82e7017a0d4c2138431042a104c004848705da3162243c5a70a0111d633c88b0886308545d08431139e29749da858d013a174c2eb928515e62a9c2fc8c6d17e21b8439e4431841e2d3a213c35305ce02f4222820f042a109c2438ba1169e140423a8c3b0c3e10d40d18f7702de10c2243c2e7084e1e7c63544319dda09e2213c353042a11141a2827686a70d4c4098c4486a70b9c2188353084d119e23f801484ab024c12a43538f3e0d4c622443185ce02f42188ba1084e2974371841f0e9e1fac30a8c4506a62fc45a78c550e56254c53f887f16ea317a224c41d107510c61738e27084f0c0462442e7846e1fb44c941b785ce311205ec1b7017a082462241b7836e02f41048c78877f14dc641429b9932201464b41bf86562fda0dbc207041202f40df81b706be16bc14d8ce687670dec1af41b7836e18d4104805d136d0eae3a985c4837f081c0df436383a2185415141bf817a0d8c10481be86c7082405e8ceb06c600241af81d10fda0dee2d38cd286c70dec56e81d10e4e29741b18b0c86f708241bd439d8b4e16bc5c0437b84062d8a1b9c615276a0ada1b2c61519224ed4375431586560c521b1c29106b71b8c22d42fb88360bb2151d3b503a106ae2d785b516f502f610381ab017a0b9a0d5c0bd035609ee40a8c94835702f442181ab017a09ec28087ed102a169c698427b835602f440a82030662107c22a86870f5e2e4406e831504f6319a0d5c2fb017b0a8c0d580bc8457070c11541ab835620342dd8c98835714040d5880d0fda0d662d38d3485470a8c57982a3017a2bf41018ad7083e2b9436c8ab914ba1ee458e42a3817a0a8c61a845506b20d7c3f685a718b10d6602e8353901a31b2151c0bd06a60a8c05e8353101a0cc422a835906be2fdc64c831501ba1b8c38a870f08ce169c642435980ba32621a9c2030e9e20349da8a5d0c2a0d4c1a88b9486a74ed430a8a5d0dc620343a78331062a30c41a8c83f01b90c56148845a8603204c63542ed8eaa0dd47b387cb0f8a0d645ef40bd817a0bae4098c968547080c5ab40bd817a0a6e570845104f2095e3a989b08357114429e40cd8c521f3c21c8291080e29fc430886d126e06ac0f3873d069a0d4c1a8819b07661dac3fa870b0e120bac0664205885e245a01fc183007d05fe59a8551122904060d783aa818f0d3c12582af03464f3201fccdf191a021429f8533064a00fc14d8ae10c26066c3b580e1196900fe08080850a7e14cc01f832502fe30a45ee833d18ca031c4438cb8818f021421787d7006634ec2868b8d04ae185c063417f820202141e3853f0a660c94613833d110e2f6421783ff08b222dc44e8c610f9a021429f853312620d3c1768033033634dc5188d290c9e2612080c0850a661f5c14f8343089e05fc31d810101ba2b841028303054505fe18a80850a6614fc14f8343267a00fc5ec830126324a2c2e985df06120c0c187878709aa06e40bf80bb0a3213742438014862b0214299853f053e0d0c99e80850a7e14cc5ec83010f0e4a2c3e191d0860334dc192803319690a9604285328547109c18a41c1802200340e04289851212c425d84bd1f0108ce7cb84ab1f1508b6028848c8437337c1968c60805b176c2f1837b005903b62a38056810b0214076803f842a00fa076c0c90df2185429540eb86b6061c95340cd8522101c15c89130e7a1b9c11980ed01d6196a042c085042a337a042c0cd043632d40428d47073a345c30a8c27041a2e242e381cf08621f3c20083bb069e247469b880b1a86226c45a88b70356218c4208d2912aa05bc0ee82a30549086e042839d1a2e18541b9839d1a2e02146a38c27191a0f1c1068b89086210044058d43056a34a44208863116e) (ReplayFast.packedGroup 6 0x1b4c396820d075e0204406842f05d902061d2808106b207444a7893b10760f741f082070da61b8c396820d075e187c6758ccd087a29fc05a886110ce21b44478105055e07dc64e819b17de25b433a831f064a030a1acc3a506f620341ac43af972a20345b143a5a3d6020213dc27b18f10dbe22784b9257238f456c86a106dd0bae1758c7886ef334c40a8d30829b053464e435d99a6204c6994081842a020216fccbd10123302162cb9b176a2f34117834f077a18e20bdcc95101e325a083cb4f16ae1c140638b368103041c040880d02f631b41ac820d101a2e5431e85dd0fda253c49d90530e5a1b8c19489391a420ad46608033040e1b4a0bdc081102a041c106817b18d22e441628cbd044e169c69883af0c761b8c3798c2d12720fa2162c081102a05ec1038be1041a2e44201865518d105ee0408107041a081c1d888870b76240c066c259031603340bd82c514ba1b8c2d38c1f1272344a162cc8318ea25bc5fb417b82f6218443682af0b4e32aa066c0cd178a0b145cd42598b4e2dfa128c58704c106e63828b3711222d5a0c5cba118760b9c5bc8c5882f72104655890b183d033620183e5176a2f340dc8bab077605ea040c107041a18f45b18c450316327412885dd040e2eec0668c7905460fe41aa85d506ba020405c89b311f61e2c12c882a819b33ac31e85dd039a293c1bd894f10760ad460183dd019a3332128c18b193a221c2d78ce6831708345b181cd188a041c219820717760abc43782df04a233ac3e785a719a61fb44a78c790316300a128c86f10c6094466685bb0c990b7e67385ab0a220b7c669425186ee1634669884118f1041e31e8533061a083436c82070a1a1b74157886d116a0e9437483a50b5a1914103850d0dba1b9c083863d0a66161c66b8c49198a18dc508854704a2197c377827884a3068c083863d0a660e444b8824b018e425c63c81c304a23bb434385eb0f890e96103850d0dba1b9c10686d90bf2041c31e85330c3e161c4098c4507b618dc1d291fb0ddf0f9c3438708874b14cc21a81a31eee05bc1578871114621cc44b886f125e218c1d246e988061ba21d2c3a50dde1c260638c788ddf3ddc0b78eed083609e43b483e70c81031e1de80c6874b14cc192824b0c6e1c1c17a83d9074a0e7c3b583bd0ffa31e41f383dd1dda0e1c3a185c48dcf18f4299830d0dc20834103850d0db21b74157886f10c629fc37388c28dd3247c63546e78b5a169c3738d330a9a3422373c813198a153466946e19806204c61746dd8c7a14cc4988cbe8db32d8c4098b928d4b1f3472440c78872031a172c2af0346073c1ff803307760d3c172468986c631e21edccd30b4e336a008c01107b51a1e20d8374802300442af438b92ae0e2a121c0b90485157e2af89ec8c77108c308851686c70d8c34342a385461a1a31cc4090f2d07a621781e8881b103448941eb8bbe07aa2eec68727410f8e30785dc867b10bc31d40c181820cf2013c587004d0d4e07f8352805b0f8c01642978efe1d92085c361021502e605c829685cb10cc17241eb8bae07aa2acc7ef0ff1004e3ec801288f711ec79e882502de02a42ac8dc90d2e18e22accdc927b215643b04683883200145aa91d90dda1b0c4df4679869e1c12338c6230d1101d603a858087970f2c1178335174d19be3748ce884ab18cc72682548cb7021c4c3464f8b4e16bc698405b89b2016a326ca7f18050d962a183648c7710f421c8c4a828b150c07d80ff06ca051423d855b23d9121626c894b07b503ae0d780ea89070d3c9ce82ae87df111c1f7873285db07a469042bf878e1a920dcc2ed174104060dc844702020052115cb4714bd075622881d50ea209e20eac1d50c1e0afc2ad8451090612141154639a42e47b231acae90a6e306a2fdd0a10b22455a2fad0b70b224672242c193090a160a2a6c09308f6153426545e3869e10cc2fd45dd83ae156c15f45c79c4e08722dcd3b50bb6174c2c68a5d0e9e1f543e287cb00860b2c916809d0dfe19bc36e85630f4516d64918eb288931124731821c873b30842d38c2484c32f342d38bd4828f4cfc3c282610e2e1c44153814711761f1a0d5c39d03562e1a2cec78d11a903ce31880910be6089478780f301b10e161c280010aa1160696886b709a1127e24f92d08aa30d5498488fb01fb076407e452d8bba174c2c043818702333a26ecd07101e342224fc6bd0b41120632e865f0d050e3626c867084e3258c1878270860f107c41d42d591c60e3418382d487f70d542099205093d0f363ae87490555045608a859c867b0cf414a841b13a10d6e1ad8cbe86cb183c26c80ff01f602ec3ab801486b7201466042bf8fae18dc29642b98e0e10da085c10b0572085428042b985ce02f4085802717aa0ae461184fb057d0ae6085802706b60ae468a435b842a178215fc21516490ae62c6861512c1009e085835b05ce0f341fd8027042a12044b384fb0df9009e10a82b909c6083c2fa84dd06ca236452e93b50f12175c942802712422b92013c4390c4629fc43080271c710ae610784450c66052410a87fd064a00243ca84dd01a62b94148840d057e1b8c15c44dd95ae13ec5a243fb842a00221e6c10b05ce02f41fd83cd12e90fee10783fb0d02085452e878f15b61b8c59b831517350fee10784450c66052410a87fd15b60c9400487951736))))) (q (q (q (ReplayFast.packedGroup 6 0x34e731867f033a2f5462f80d3063d06760c582510b6a06820afd1eb0032016c33f85e101ce057c3e685f70816221c0ce8bb5166e2e6c1518ba0833b1f3439481a1033a062c5a741a197f6307c5bc8b44833b241c4378439039e16d433c8e4882bf30bc5f18b930b6a31aa073c01900b6039c20a8adb0cfe2c9412d833b15e6031c0af40e7a3d6006402d867f164a039c731818f8b4e2c8a073c01915e62b6c02d867f164a2b941488439080e2cb43e680e702bf221c58240e7839e120a02dc05b003218f40d0853f035a057c1af910501ce200428080dd0e0e1ebc34e80e3104606da0afd1eb034218f429f805b02be1f94308864e82bf068431e853f00b606b440080dd0e0e039c00c8add0f5e4d4c43088930b5e31a467380e3052210b434e8b9905f1016e8f5863d034214fc0af8bc326221a5c30c81d303b61ae40738019031e0d7c280910500b6339c634870507fe0a7202dc6b901ce18f429f8361102a1ebc62284fb00b60fa20c7c15f03421ae4073863d0a7e067464883e90a6e16bc6738c69033202a40c7864e833b06740d0801915ba18f429f815f084a186435c8ce70066145c34e419d8c7a068429f815f26221ae407388150a221ebc4dc8c45193a13ec43980e908720fa444b81fd09fa1c1c42b415f83420672073c0191201038e219834f081207349a980af05220cac43088671a92224c44785cf0fa21f4c27e82f50566037c07180e70442093c2f682350336057a0d0c209046e22048f581ab0342006428082371922079456d8b37176a0d3c1de85af17462f1c219824b092e218445082010b260e7a0f2c1ab0342006411b8c910a0207941158cbd018e31a2115c3610a2230ec6548921020d079600c8311067a031c58341ab834225240d58019046e06842808be10b5618ec5e641ab8356068411b8c9103ca068400c85af0a0106ae0d0823700321404595863b06a506868f581a1046e06ac4408b36835706ac0d08363046e08ac4408b90845700643828511045617444b2422b969e2e145a2866d09f618545bb41aba20a068411b88810f5a18440d541a1a3d60d8c11b83a50f5a1754308861504562ed45f081a1179908ae2fc81db00320bc41cb822b104a21844368907187a316c21a850b0ce10e5e00c866b26a60e5c430898108e90e5e05784f113450bc6178892d072d0e968828363046e106482a83250f5a184430a839717910e8629b8bc4872f076c1788909108e110c62f42f18c460bc42d385af18b50d8e11b801906c6220456b4363846e00643d6861106c62c948828b2b00320dee59181a116090d8e00c8b2b06a700642d58b22862300642888b04846f00644bd897506c614048f58237120e0d4c4378863003225ec1b085f9092e21042d685af0622137423d86651a450d8e4ba83598c0221dc00c897b120e03a421c8873112e4c9427e4353841e21ea178ce81257e0bc219ecaeb0a222bd2178c40911ee16d4176c84118210a8e14885e2853b0eec3bc425587fe0f1c19c845884030ef41d0419d80324862040c63d061901ce1ff819c8033085431e80190bba0064040863d0a7e01cc40a8d3d04020a7412a827a853b01cc00c8081102a34f4882869d077618f429f820119221ebc200842b040e1ae42be888d18d23f2c06f839705221fa445a4201803202041008073003218f429f820d1002020440a8d3d040e1ae4882869d085618cc062829d0c22155c23185cb082e4b042ac429d8c4634c433888410336218443681f901be170c2934255853a042a039c07301020064100c27b0177208c08540738102006466d91050c6618f429f820d00e6200434e81a119a618442ab85cb08ca13d42cb407399ce00660398255017620341ac801920a60a8c1b187ed0e9e29743c785d71a6a1f2c16585b30402342a00cc07305da18541ac80bb101a09543ea8631003212144bf42ed86b202ec406825500e6081c369842f041a0ebc176833d1a690bb631188410ce221840cd886d03f2037c2e1900a81db0ec417640bb84aa01cc04080bb06b21a2463c810b0fda1d3c52e878f19a61f2c08282cb0b660bc466240bb86b2095403987d501da2d5430a820d16c6081c26c83530c6200643698bbd1296334c05d88410a562184376886d11ea0dec2cf898b0c4103b612a835900e608345b180ed129e334c10386d3177a2104430886d134e0dee0cd81bd03ee10d464e40ed84aa01cc076833d8c221d3449d855708624252076c0ed06b233341068b630e5a095410386d3020a29fc430886d19d6079c0cd85c31ad903b61ac872d041a333412a807316c6081c369833d14fe21844368bbd03f2037c0768d6d0c221d3485c893a86b3095419083dd0f0a01cc1e9835901ea1acc3e4435984aa01cc176c5bb0dbd0956040894104aa322c8f5810a84ab02044a0807304aa0bb418fc3b11a290bb617691eb18bd0bb61068b8505da16ec61142ed885a0ca45b683bb112909560408cda80e718f4299808105da0c7c40983d3142209543878d090b6601cc699431f8c7a14cc04082ed07a6284412a870f198a16cc0398cd285db14544098d3e8187101c17740818c7a0e9404082150bb9020610a83a503a2020406187ed06b1030e8298c7881030e940e88359129e1cb410386d30102153415a80c3101a33041998032818716b46624081874a0d640e8894f040e) (ReplayFast.packedGroup 6 0x1402786d3080e18f42ee81d1015e4d4c4338863111e22dc069880d045e0cd439d832705661b8c62283d91276030c31c83bd1cea3272069c40719d60cdc11780e504a902762d3894081031adc1da404f806600140e88081084a4c441b0829f009e2f0c0e980190696034c03e8335045e10f440680330c7a00142ee81d10e7e1a5c311829f0faa432c1de8c9d01c233344cc809d016613ec2368c4501be0fba070c73f0d2e1bb407a814b21b61fcc86b850f0d6609f2069c361053e013c15f8cea818700140198cd3101a34d2040c1f10c7a0014040407d800a00cc00c8828800b083c069800512922d14002807d006619f420c836101a625241b38e6316fe030c00c822f01c203645bb92031f8e0ef42d3870516b62e12070c07d0066001433e8e6304b22e143418426800b01f420c80d30882030c00c818b1cc6082422f8949064a001406c819d1736307c070886110da0d841b38033003206840f3873d0336037c2d381b718450686070817910ce213406c83610c6a306c058839d02622d6c5fe8435077a19c47e38fb5033609a45a1849f1fa50676061818b129201f4731800501c2219444f8867111e1024057819d02f208bc39d82b30dc60f6465d8fe4833b030c057818b129201f47318419000a0384433888f109a0d841b38d130a6e207c117873b026233dc7e386e305163f943898fcd0e7e263a002c07d0412398c0198005033a307c42085a710c2308c43686830f1216840cd8b9b03ce16cc607419d80fa10648ec86e3018602bc49e9352831701f420c80c30066062c1b9819d12921baa0cec49710ca227c433888f0162102419a822f0e760acc37183d926623f94308873107960de40bc8d30831700cc8ec8c910dc61bac057896b26a5034e061807d00660064069867d1cc608245bf818b169e2cdc5bb84fb0b4e14045a2418b80fa00cc069867d0412030c20c8c9123b22d54376818b169e2cdc4838873112e2d14074843b080e0cac14884db069a0d3c38282f3087e052c96d418b80662e52069c0c300fa106400c80d31cc608240c581a1033a06ac2438b9a83572104430886d120e121c5f8419d80661c0c62c8d13092e2184436819c834300cc0d081ab0b4e2f943e78ba1178a2f54148843b048e2d6c5da41aba6a6218443689070b4e06ac39e81e718be037c0cd81b78b42394c4be85d508d506ae0198c6c83434d4c430886d00661c0c62c819d9d022f320c5c07d01a608247318419003232448ec8b550dda062c60f85a7184623d41a28b5b08be1684214819b0ce20b120c5c07d0832476437180d31cc6030c18a8c590b4e16cc627868318bd034e061807d083200cc2b380d306e6125c430886d120e05ae104868081a700cc8ec8c910dc60c5437540c3841e01f40198019056e398c0c58ad701a625240b5819d163a169c5928b5b01862c120cec03300320adc03e841904122b6c56b8e6303162104430886d000a47642d38b250d061e243e4863f0ca216840cd867103ce10d458440d3803200cc03e82b715ae398c0c580d3090e05ae00c8ae481a705ac00c803300fa0adc1048adb1cc6062c42088610812073c59787cf15e6034c582418b80322c8a0b5c29f003201f41a28e7080fb083c0198875081200644b3823d041225cc311818b12921bf49a9886110da06741b6870101b205ac1ad82af086a17840fb863103361c4c4c5807d05de277a03ec07d0cea4a8a0b5c033003208f40b589df0b4e2d6c2f0416b806608f4104818b0032259c4a486fd033a1c04389836d0a6e4d4c433884d015e0d840b588210b5a06ec11f8335045e1b1c6cd8131081a3f1c22e828b051e0b3c4c78fcc833b00cc00c89670316252437e935310ce2134430886d015e25cc311819d06b60abc21a85e103f2037c4b181bb0a724d420cec033047a062c0ce89df16b6169c410419d806600644b3823d12921bf49a98867111e02bc0b588210b5a06ec1c686e30e75062e01989730c4617e400c8967139e3a044378863092e4d4c412884106da1bf405489df0a0216b446781ba82bf2b7c5ff414da3820d7a071c14b19e501ce1dd807281c3125c9a982ec81a70a446a4405b82961f22019c03300b6034c570845104f2010c3a587ca81a700cc069805b018f006431e80d7043900ce8f580330406016c01980d308a22b8400c80e10a02031c40985a719a619d413c40c781a61b64282805b0066184c0a68019005233a4635833108560eec22c88b710c6210424b835d03aa230a019d1eb0065020600c821c8067034c286801901c214040198813188a020406386dc8067034c286801901c21404014863d19d231ac1988033061a0532070d1eb00b6057c30980d3029a03743838ae10ed61b8400c802915ba03844098c4501c6080c36c40e199d231ac1dd80e1103222fa0afc0d30a1a057c36e91eb01a61b8400c802900b62b740ce85e107a61c1c083818a833b10d41a781cf01a60abc019886f19d21a94622418b860231120afc08101a7082410780d2820f241c07484390eed039e0968f3b03e9034e0698019082a096c19d850106c2057c083805b0032140407385a70e522f32073c05b06760c9400c850101ce4c7439487070316241c074886f10e6218c44b884105ee092c655415f910e016a069d1eb00b6221c02d815f0832096c1928e6301ce19fc06982591709)) (q (ReplayFast.packedGroup 6 0x32345ec80f5061a32d207ac0050c4e10bc3e681a30b460b944488f771a5231843b5816f089e3d6c3fe82a10a5903ce00282170549039e07382170a7d03b695f8da281cf001410b808481cb09043c04037800a084401b40e18a12195a06ec2bb2479035e7b0914502463f62069c11d205103360d8811f024e3c7a063c7b30f6e451a061c84f15ed02f66a78ce7100e354205dc811100633aa059cd53101633a2018c00500622ca204ec005165102264038be480fb05bc2b74079866210b46f28eb2809f0844019c005036900b600280368053492c64140278e36113c6a54019883603f42a88355252e4c2411c4009969e492c62a4005800a009c00480290da602f40e88019101a414c3f68d352382027200cc009005200140e88c790fda334c01386d3017a00642d3814c8053009c0028029005a00cc0d68e27175500a603c8033009e163452e874f0f3e0d4400c8009006601e4027874f0052254c1af879f0e561fb42c691eb0199013e013800501b900ce0138009000a034c286402d804e002431e853f035a1ae2014c027001200140698bba804f002400280190c7a07c401381d10bba00a42e3905280530014013800918f218f42ee81d11c4e00ca013d1eb00f2009c014802d009e07c40048005003218f406b83b1110e16ec07683bf089203341af404f801200144cc858d18f100b601380290a6e14c40f88009000a006431e82eb118608748cc86e10c6e47ac26c82e70a4a1c1c016402980f207c400480190c7a00a42e3804e804f01e40f88009003218f405d85c7004e022405d800900fa1b648f58009000a0b9c08581990b4e02a40cb835c80fb01f400488c3004e022400280b2804f006404480bb00f2002401380c3267a0dbc1d940c380120014173810b0b4e334c0cb80a913ad02ce05880b28177002400282eb00f207c4063408980f2002400c8029009e0c1c3a78953031e0d7a03ec0790012001400c807d0b1a00a40448027083a185c0c681ef015202ce0cc80c28113006403e800900f216340148005016610748cc8617031a1b840f780a9011102ce00c807d001201e42c686d901661b8428080090b4e16b46698625198902ce00c807d001201e42c68029000a02bc044c4f1018501f603c8009000a0ec41754079801218f429f800504f61fb41bb85a7017500ce00c8afe805b0cac083402780323d24004c03300fa01e410487ed0032009c0048260804f00cc03e802d0b1a01e4044820914ba4ed42eb85d30e9e389c013844104ee0c943e582cb07422cdc5cd8aa71b95009e016803300fa001401385b8805b01e4016816a811301e400c820915b501e6019807d00f24ed452e874f0b1a175c070886b0b721f2c165902d006601f403c8a5d0b1a0224070886b0e9e00b42dc87cb0596104c220845f064a389c9da85d70ba6175431180e5172a2d145bb843d01662a9c23640e58c46394c297819b01be372c0739203182d0386019807d00f2022400282e70216163471387ed0b4e2dfc4908d12811301f403c808900660064713802d10d6163452e8b1d276a175c2e9874f0f960b2c3118b2f0ada10f4430886d15e214ba044c03300fa006408587ed031d01e6016807d00661fb400c80790dd6193c2804079805a01f40198019056e083c33e86230faa104c002935310c221b448382e711560cd403c85310252185424091d90fd61b8c3a3845b05560a3c1eb856303f20b7c06f82af0a36256a03cc02d00320adc03e80050066083c33e935310c221b448382e7066a22ac209844108be188c3ea8dcb01be01e44ad808905be10d40fb819b0c6225f438c8114811306f41fd407980fa00cc3f6864e805b00cc03e8413088a00b40a48079088a14f433f85b880f301e4629810f263a08a497d85c480f347ac0198019068a0522019c03300f208244b9407980fa01e4019823d0032002417d80e50a0101e600c807d0066259c311823d08261bf4070844109d209dc10789df10ea2c64430886d0b6606ec07a85e1011216741ad843503f207dc06f819b04e203cc72981cb01b225f42f385e903223c3c184830300f220d207ac07d006608f427480e58b4e277a070c01900fa00cc4b3800502160b9c2da820f10e900ce019820901ca25d2019c07d01c2006407a80090bc2111403e8413000a25ec435845f05ce0c9448380e910e621c444b88a3006608ec1aa8413263a089c38389950386092207ac35901cb01f4070c4450c6e09e412b88bc80fb01f40028209175503765d580d381ba1c6c05e407d8032038428085a701a601f43d2800505d10386027807d041e0394070886110da034c002841911561e9464c873d03ce037c0cd80f50c62262c2d08e5303d61754235852e81cb47ac07240f585d2169c64540e5841e013c00282e7120e21bc43180e1800a2d5c9a98bf680fb001443e91eb01a6001400c807d0a02169c2d782e880fb013c00282e7120e21bc431887d01a601f49a9888116ad034e002829b01a61054070833b04b50386002829b02f6013c00c867f0bc20b9c48380e9065e21cc4388897114600cc443800518e9034e002829b0186001414d807d009e06fc41640c3a3d60b9a03ec00517ed013e002801915f900ce0d18312800b00140198019009e1cb4004894103a218f42ee894f0b4e030a027c033000a013c369807d04060eba03ec07d0066) (q (ReplayFast.packedGroup 6 0x3242a1808f122a43ec00a408f8172004426a808d000a000407d80c90cba091404d87f7091e061c2ad808f016f0f7c5df409b8a8600442e9809382721d8a008c005000203ec064820d0a8602140ac8215020a03cc3188011002a024c29f401581923c242a1817f122a0052049c54309b219744bc87890ece00547ab8d3904d61f1a00ac0c9016e1392008c215010a14fc000820d042a03cc2ae86310efe166a002c00101f6032410685430172024c008821502b2039c04d40018a8605dc00284cb0172032407d815b0a8600140a28177042a03fc082813f08363c24103808508fe214c00a838300021dc40d7816902aa2e3c0b080fd08a618dc2814161883642044c784d082ab032407d80050836150c09f817708fa19a477886c909a1001606480fb0a8604fc20d800502aa014c15482d682ab085405c80c902b603fc0828543027e106c7848853002a0e0c10380f1166a03ac1f184530585001605c80c901f6056c082854302ee085400280ff0836136404285130baa183c29981ed186600545e58161025e06040aa84b103f105de05c80c901f604e40adc54302b2071c26a90ed179504fe05c8191030a1354121815881f704fc07d4107810a14ca07dc3410a8602143b186370a6502de07884668137021404d836507c614ca04dc0ff0a3e04fc04280fb01be07d405b809b0a6502de10381e5020a06d421c8085020e08340dd84110c0a03242a184d909ca144c37186f70de217542e9815b10de218c05b81e105a205bc0bc85330a7e3bc4508891482b7037c39e8da303e6065c0f7819b0a76169204dc1f5040e07942be81b5087208340dd820f0192021408386370fae026c16d86e30d32140c05b886f1b4607bc2ae85c5056102de208860510c624bc0f088410fc205bc0e887310711026e0fa8085020e08340dd84110c0a06d421c87cd02260a7c27181d301e2483c008815b03de189c2aa8da310de21cc43188af112e07840f1809b02ee02dc41e88ad102e1b5c149824d05f905f620d8eed1de217120bcc1bb02de0744079817903ea183c9ad417b835646fc430886d01ea10bc042853f0a6607c40f580e70c4e0abc7bb90fd126105362628047091d01f63de8208805300a40a68baa8053062c63c81cd0456322c03e8c9502fa325c0148c8502f605262ab860b0faa18ac3ce84630b9617bc36d853b21a100a60e6817d192e182c03e8c950456322c315822915fa05245ab818b18f2100c21785ff031a32648828c750786192c298821b186a0cc4074845911fa22dc5fb8863192200a210dc18b00fa06348f58c98831b32544058c7882fb01f464a818b102231e203ec1cd04522bf40a48b57031631e403e886f10c6492c113407d839a08ac645818b18f201f45fb817d1932079c0cd898b021e086a0bec18b18f208a457e822b191610bc99e88cd123230d203ec22915fa062c63c814916ae07341158c8b129a320c9258861112610bc03e8c99267a008c61a8707031901f61148afd031631e40a48b57039a08ac645894d1906492c19b886511ce219c46e884d0162180c31581e7100e066c64b860b20321dbc4758c850a623204238817d026213dc371807b0b9a1f9c0e5873100f908ae1148afd031631e4217814916ae0734313822b193208bc1ea8da3055e07dc61a80df18ea066c223894d1906492c433884d101632544b6823517ee201c64b860b11d6207c6404235986a111c0e68295100e325c4fd810f05562e2a117c18b18f208a457e814916ae21bc431924b190625340e6422b8c4e08a457e818b18f205245ab81cd0c5e08ac43788632496320c96f814916ae21bc431924b190615040e6422b84522bf474085bc8453085c0e64227929a320a10dc807192d0016002821a807f001401f4085800a021210ec0050609060e0028182841f00144184209800a3132101c0051a89080600285be83fb00142e041f9800a33d20fac00519a107be0028cd883d7001469b41e5800a2ee20eac00517b1074e0028a4883a3001463b41cd800a32320dfc005184d06ee0028b60836f001463041b5800a310a0d6c0051a2d06ae0028b8883430014694419d800a32d20ccc0051a85065e0028ce4831f0014589418d81d213f20c5c005043232320bdc80b193105ae07291bc829b00141058c8c829300141088c8c82670e4c2c882811c2902f65c98811172102ee05e80b3817602ca04fc09f02663072094c2951b9e472a091c969167d047634788fe820f001410b8ce281db1f643ed801a80131b140048279088a03b410b8b0c81db03b43628279088a002445986c3020e097419682170692395c58240ed8d8a0024083821715e5002647886c506fe0024362810701da04744af8b9c823b03b408e80090d8a041c2a588eb04f2175430684450f562d246208c3f18922dd42b240ed823a0024362854b0866048c07488eb04f2175430684450f5633346748cdb16c603b42b2412392be2eea08ec6c5001222cc4af8c9c822b1efc3fc40098d8a041c19c88b3022a30ec1e08545116630ec215854b176e0fcc3068c6b0012101449341158d8a041c19c811308aa0d2445986c304ba15141f98e57197e0dfc4984107820e042a087c60b0a45042e2278ffe820f1df499c40fd87ba190a07ac00519bd03ce0028cdf01cf001410b80851a8a00140798217010a039c1038b891a6e) (ReplayFast.packedGroup 6 0x49a205cc30d0a6502260448be2816b2f8404ec81117c5024e10b8000804706b40858217012600a466680231a2a02d404e8105195102760118d15016a33341e0809c816b333468e880b1a4202d407585ab1a2502d60d680930052112c23480b88047007466680231a3a04e468e81ad012600a41088b77199a1db40758d130bfe204468f860b083e0fcc064820b0eea478c2988747178a3154074833111fa031460b4023835a024c014933f016a008c69040b5835a024c07f802881270d8405a8093035902d601481ad042e02d40798d1c816b02d468a81ad04162f1400e83ff0792202c03c8d2123d6315205ac1ad016a04540798d1d079206b422a821116ee0ffc2178459116e218c4208d1301d6243c09cc80b1a4104560798d1d035a007419b8331182e315408a8d21089e1ed405c411590163472079c09d077603cc6544105835a22cc69080ff91de201c68f40f3835a22cc69080f3005223bc0858d1f100e3332079c1ad078e024a04ec1ad013a00a407f8d1f0c16082c5e2810b199a10bc07980fb0422085c6898b77003a21040828863195222dc0de8b1b027103ce0798115195103ce0d6821116ee3454085820b178a027401480f316f2344a08ac10b199a027401481ad01fe347c1058bc5042e00741088b77085e182c4598d21022a344c420886110c621b445b81e71636066c09cc05b182d0456217894f1276305c37180af066e1a8a07fc1ad0432027401481ad199a03fc459821119522ddc07981051a2503fe07f8ccc813b06b41088b7702160274666410b843206b207fc8071a4102760d688ef1a3e100c10b820b003a2f1421780ff08b222d445b886d10c6357c60b81ad04162f144778d1f100e34844598165013a32a2082c1ad0b4621044e28d1f10c61cc445b92f9182e1b9408240f3999a2ddc1e080ff01e5041610b801c81ff06b410b8339003903ce215840308b222d40828d1501e603fc5e2410590da06b415780b4820710ac49540ff835a085c00e86070aae2b5401480fb1a3e1f344038d21267a28c462a819b093503ee80c81c312a903ce10581ac81d733346548d1d01d600a44088d1f035a082c5e2880b0a2234840a48d1481d7333468e87ed0173204468f40b584162f1204ec2af1a29026e10681aa81030214101401d803a2b6c105809c803b027410c8b0d003a2cbc040880b1655020605a8b2d009e2b5c00e8b2f0f9e2c34217809b013a020458283bb123a2c9405c90191646271439880eb25f22b92075c3bb069e18e42ff8553073201ca05cc0b5165a026c00e8b2f01022c1458683bb123a2c940278ad70c5210bc0cd81c303ee25544378c931645020605a8b2d009e2b5c586809b01022c8c4a782b515ca07a458e4081813a02d4596860b009e2b5c00e8b2f01362104430886d03ce066c02d804f15ae2c3404d8e070409016e29186530cce1e2c040805a816b0074597880716190076586809b013a18bc00e8b25016a2cac459933d0f0a08445828ad7077603ac05c8b2d00ba434459140b9813a0c841ee83e70c160a5c06291e2816b00745928b0d013602740278ad710222cb4882814906f5007604e862f161a026c0278ad701722cac40883c90a2216ac5968b051646182c06d8b4b003a1e443258ae501d6040c1538b1d067e094c05a80a081d72b94586842f01e6027205cc04f15ae0274317809b11662c144488b790ed62c8c3fe810b07ba2bcc41d82e50f9a2cb204dc09b01722cbc0758028817302e4595809d04322c3407f809d00520864586842f04222b5c07d80b91656182c20f877523c61d6c3a3875f16462c142d583c3164a031457280f395ba2db407940c5818a250a07fc811165903ee07d809b81362c3207dc09d0052032459680b910222caa064c60b11c902e601481cf013a23bc596809b161a10141088ad70c0a201c59788b3160a03244378863145a02e4592862701f61f143e5878300120a1a07dc92f013a23bc59687310eaa1f845918555126a13ac079c94d163902e604e88ef165a026c586880701722cba011c3ab004503ae04e880710162cb44778b2a8193026c58682af164a02744088b2b01734cfc01187850f921f1434885c48137086404e40938432333202ec4550b4620444038cc1197a0174498408f837e023c1058b9a811f024c601808f168a308c0df821715ca02e404d8bfa8173100c0df82af10de218c47b894d182d026e5728c03085e06fc4598c31013630bc0df88ef00520ce412a8917116e307c43182b5092e305a04dc8071805024e10c81be811f013c10981be811b0d541c29300803704c458f81dc802b1b545e24011968a469c5bb4001810a085429f8215010a14cc00a80870836083400080850fae18dc508816504f20f9c1f583750c360234008818523f21584482801a8023106c043827907ce0dd41f58165142218dc3eb8ef102fa0e1c00d87f90022137c0e585ef02a604e4876408d8836021c13c83e706ea284431b808d02fa04541c3408d817223ec0c884910cb61b2a043c75313621f1200ac20d042a02140798203035603d40148811033214cc508910507a6254c0ce870f0b460e440d040118c6e05c426f8578800b267492c40018172004400a80c901f6001404680010cc2091404385430125021e26a80870cd21984365808d0ba61fdc24780eb25a209f200ac00501f6)))) (q (q (ReplayFast.packedGroup 6 0x44c0028041012a1c844b440a3814641040c8903e8147061c0cb903c8097012c81c81b1207d012e0c681972075001601681d10422044c19281b702b20a54103854112d24eec1ee804b01460d7c002819d012d001636792ff12ae001414640a39bc21b3c26088db0d2223ca025c32503a200b41088159040e06dc14a81130a8225a49dd83dd099a07f431686490096028c97b86f501aa0c742978ba525a203dc35e857f0413166c04b819d06bd035628e923d0555028e02c802d0422044c4b4899d25a20a0a025c32503a206dc0ac8295005a0844089896927760fb41ee84cd0c5a0b6402580d5014617bc5d293b9172d081e0e8802d042206dc1928159022625342948719052a18b44b482072776054c1ee876f000a1b2c428828c840f01340e642019e42063479141fd852a1424053896907ba4eea0fcc1f91fee06347f941f9832e06c47f741d39fe206c47fd41d1843200b20e6c62d0ec6249492741bb933e339a0dbc339066a300a0dac6d111520b6a0d3cf95031a3e2204bc33919a501a6254800080bf000c7a0805f219d000e95081b50006433c03480970376234204bc1b5036e000a034c069219e071c0d392c3012d06ee90081d0827b06fc8ed81cc80d3000c26384c321a6433c86690cb00fa412c09e8003098e434c86587bd0986433486786a700fa412c0e2908303a201a40dd413d8b22071484140038002433c0cb90d3031a43345d8814d0c1e064400184ff027a2514715854f03a606d40bc41d38c5635e20dac1d303f1017e0cc81fd00be1644103908280bf017c0da8200840f38fc85d8273219506d60fe81b525d643620dac05f21961edc0da42038a8a00020a8c0e702a108068698d550d4e07440ddd209037506d60e888ed248206d20fed0db0f5208720fcc1c72105069e35586b121ae069c85d40c98ce616440644019888e00620fac60b0175075e0ec81d70be5026e023809a83df3fd42c88fbe83db164c7de406b808e122c303806a83d743dc0c690ee83d305ec8ca41e588360b720f1cfb90b223f6a0f0d155031a45620eec19722a107560ac801c82db05b40c3817b225a455413290ee83a7164486741d1893a08020e7c49d08ed073624e8472837f12740fe41bb893a12620dbc49d092506d624e8494806f12dc01b41b1896a00da041c083006d06be29a8036835b16dc01b41ab897a00da0d0c5b1006d06762d48036833312b401b4197895600da0c8c4a7006d063e2518036831b128401b418b897e00da0c3c4bb006d038e22380e282b7056c08e401f803e157a0a6c693029900c64778030830b106c32041838116132a0bfc693045905f61af8e630bc100861af80210bc1042e1d4900681f3000419083eb0a3218cc3c287d70966254c08582ff09ae03e20bdc4b1006d024e1a18093069105e61af93310bc105de2c8858f214905a62a2890d11d5059684f859322b50586325800082bf182400040eb8bde034e3168000819b03340d880d31ec1035e06b80eb1991056e35982cb0846250c39287ea82b30ce41978c4482ab15dc23041538512134c01b408589da008a018c085006103ae09381211fc5030626880eb006d02e616a8036810311c401b40199d86006201bc037198a086410a8080806f00044a680010182041c00e81531946008c01b80b91a0e20446844037806e00040aa80db1a15055601b8d0b0172341c083815500021154225846900521abc6278c0d07920ab20a9c403085602e468383c302a60cc422c88b710c6492c011415382aa313a05cc147027e2dbc0aa800102a622cc651810708aa1abc6278b150046492c43188b700e6320447780b882ab47ac0a9cd0b006f00dc22a88c6806f000401b8147929a000209fc211000100de01b880b1a0d041e10b800081f31f1413187c881eb02c401140378416085c5e080370039039e2ea901681a33eac2c88fa4806f008c01b88ef005210bc5b7924b10c622dc12a40c184222dba05cc20b042225345b7842d042e008c5e0801d249603a4430886d1d6607cc46485e08137123446f848a810300b40c7405d908224cc2fe403f805204fc6a787391a6100060c180f501720674000802d003a01740db83c1020e081c0ea842b0102024c0df840f007e0214192820d08b206ac060853e80bb060c171802d003a00040498342800300b405c819d030603d42158107003a0214040840500ba00a410681ab0002081c0ea853f013639bc060c0b9033a22d445b886d10c60abc8df81eb02de051a04dc18301ea0074040820d035600040db8405017206741e08e570496247c962913d1bba3adc8a188b72296451c7b08863095e3f245164001840e060c042853f030608340ea805d0052020407a81070fae00042278333037e0304761829501f2034418c87111c7a4cf43318caf02f500060c180f5036e0ca4000405d8306026c07a80b906c2020408381db01ce18cc408805d033206843c287f912a61d043a885c4800300040df41078306041a05cc02d003a021410a80b8820f00b4083801c828b164484d413f8e6a1cdc69940f38faa03ca09cc02301622d8a057d20302be02bc5af411596c62e544038b928217181c4ae40138fd6478c0098982820b10841b440ff808e4ac2019c20b040e00ca075c0eb097a12ec2538f8c81e71f5c05d40eb846612fc256919a81931b048bc40c587ba) (q (ReplayFast.packedGroup 6 0x2073c0e700010826465800081f703ec000414982920002004c0090001081e3b78000821f043c00042018ebe00020ffc775000107f638f800083eb19dc00041e18e4200020eec3b7000107464ac8000837b229c00041b58d1a00020d7c3f3000106ae7d18000830b3fa40004181a5f2000206dc0db000105de935800082eb18ac000416d8c0e00020b3c549000105962a0800082c7191c00041578c1a0002099c60b000104ae1d6838f1c7e04ca090c3a30001046e0448bba8173133c05c40f391d6000203bc0f300ee454206ec11b00be0374514411b83fe0a140ab40f380ee00dc7b240dd84ce09fc7a840a383164562046c699057900ae0cf82db0d3223fa00cc41b003202343ed82cd01e5004e0de8001020e0864090812b01461e640b186cf002600ac05d82190c92150431887a701ba108c97b91e312861c8c4c440dd868e01d2015c0010432041c015834b014600042a08649024205943d3801302c61b3c03a402b82ca000410c80a302c603cc32481bd025618c400c842302ce478c2cf87931285004e0de80010146058c10c80f30c921504083879902420c9406e811b0176111c0158869052a108c00940dd864a000405186490a82041c0de812b043218c456e802b02ca108c97b91e312861c8c06e4165837a00040b182190f3202ea0b1c1bd02561e3462e88370f89030e061833118d504e6078801c82571e6c2d0412980064584140914c824f468c0d891908147000410c86310146192a090c1bd0b29046e0db801c822706ac0c8817b1ef90436086817b03624572086d153030e4552084c575212103f60bb816480a313fc0288573179d03c60d7802281af0864000403f871200fa06ac1070039033e0678f7f03324612067c037031a3e2a066c0bd16c502de8f58c46815b462c0cc8f84815302a40cb818b1f1d02a67cf8199233d02960528f8f031a3e0a052c03703324622051d105013e07d4000409f8f1a06f44604077833206347b1407583c206c40ee40718c5621b4469873c805b17d42c9858f2161007e00484d0800b056403a802d014618b43b78071021a042403b876b042200cc0028113064a024400f81b706be029414a862706722d8c64e8ce9086a0abc0d18b710c0a21bc0148863125e214c0c24075814600140388075064a027a00fc091003e17ca051c02d0a8a0012038c02d00660014089854500e2071c961835f06720c940db8159014a327429481750e0e10dc6754077805a00142a280a3064a071c03b809f813e0602051c02d0c5a00142a2876f0152044c2d0835f0066029405180df067214a467582b9193902a64428158814700cc052802d04220ce464e8ceb19d22d8c0d18df10ee621bc36690b6813f00b40028959005a25340028531014602a4048802d042200cc08f81250226056404b80a5015a027c11281c7003e3eec1af81a306723272056c1c9200615a42b59031019e40da054c02d04220014089832500e202a406b40a3805a084409281270a62001408980a300e201d4054826d1e1502a6933804d11d1028e0028091005a0844019811f0a62044c0ac80a5014618b4787876f0be6007c1af8339004632745b18ce90cb237c2051c02d0422027c29880a3023e09b405481c9200102a608f8531012e09b405185690ad6408c0679026814f1f2c8de817f0d19029619c8bba80e30c9406680a300e209b478d811f1eb1028e0168211014501de0e380770b01028e05186bb0a51028e0168113064a4b8496889bb001a0732038c32500f60a140664027a07a16448044005804e001419280711376028c0b180c081470c94002802703a206dc03880a302b20a5418d83e707ba113c07e82d70152054c05380a50df202ea054c1d102b206dc14a8325000a009c03880a3063603f4016925901520fdc4ce40a983a2056419281b7052a0014013807101460c6c1f383dd05ae1b3c05291ff005902963d080f10d52404a051c0c106fa23ca038c1d102b206dc14a8027000a00b4089832500e202a405283e707ba0c5c07e82d71152011422681c901460e1c08f8117079a074c390848a814b0c9408981b702b201c414a92e3204a2fe402381b502d901c614a8c0125c201c416d82d7012a108c02391ff1339009e1928005015a00b40e88113014a009c8ff81b702b20a5432480d50152300497082db016e0b5c4ce83dd0789035614a862d0a424b8c1ee869b0252035497b40a9852a0c7418d8bf90ffd009e01681d1000a02940138097024202a408d812a8153065c0c680a882573df40d88f8c824306dc08983251bc20df436586b7033a0d7c2d0811b1d4215a40c681c31e65046e09080f7806e06647f740a99f0204847f940a5864a150405281b702b21a6414a80a707ba108c4ce88ff1c25029619284a922060b6c0db4027800a07440168325004e18b48ff81b702b20a5405292e307ce0f7407e82d70d3602ac2268b530df50296052811b014a06640908faa814b012408b820080933c440c68f12804f001401691ff03a206dc0ac829501be14c4016821100660c940138339027204aa002c02d03a208440198113064a02a400280df03fa03644b49373014a009c0248531025501260028113005a074410881fd24ce0124026862d01ee054c073929f1bc208220fec94d005904ae19c8083177604ac67540f780824092002c02d0422) (ReplayFast.packedGroup 6 0x12c03781f9013204ec279805080fb019c0b380b90362065c14090eb180203c2035c1c7027501965f08bbb10162f9202fc0b51775016608380d7012607540014053820e0252023c16d02d500be0698208804f132c06740078df6253c37f4003838e016408380470a6200bc26480d700020d7c07e801d0066024404581d700be04ac01380070005009e140814500c9001e3d08845028e1a840bb841b020e14c409f819f026a062401384e11e1e36cc003805280bf041c01780d7038e000402f835e80b3011c0178191030e4562023c02f0392016403e8203008d017e8ac859121450166023810701ae130c0e380010bf60d7a023c03b02ca00bc8ae819722ad00ee02c803b0392011c035848b0ae212348818001038e07241c4805f01ae041c1af802f125219d409480c706e2325202cc10701ae000409c403b80ea00be08380d7024a00bc01d80a5013500ee0e380fd028217ea017c4c7005e071c2fd402f898a071c0ae84c5023e15a401e84c70122041c027802f0cf6073c4629201037e1a3c0c287bb0f620212017c15d007a15a42fd80fd0d6a041c36487a5005e04f409a84ef03c500be2b484e302be061401785df0a26016402f803b027905768a885912139029626280a50d9d04e61af81c701f90496000835e823f041c06b81c900020d7c0e3892880fb454c8ae914500fa41aa086c7cb021a09f40228a610eaa06cc1018074821b1f2c13e804514c21a7c3aa810d028e0af2086c4c90219046609987a6822b035c08a411781ae0d2c90181e282173ebc0cb8faa81df0cc463640858d261a448b7868f010a4602068c6b305b603bc34a81390e39009e085802703de047c0684027822e0494013410b8bf6078c08c810a82a7054c2c781ec82a73f042c88ff882a3035c0a6c10706bd03be16d80ef044504ee85981b1215504e614c81e4826b499c0e640a983d216540e280b8814b051c02383b900c746d41cd848c80c301840c580371d7501866be81b11ae1014e069852480a301840ae813508f1002e6f08051033202a40298063014a05b40b381bd02f2164c85a800b10be44cc1399174815301440cc90f904fe45d2052c69302ca1222028c0a9014a41fc78b8d8302ce002c7bc816300a23cdc09f816522063d341b5801d004600a4659920280a301440bf40c58d660b2c08e810f0d9e14840b440a3818a066405140c59eca065c7b440ad818a0634056412781a60582065c6ff0df60b041e24035819600d2089c1130b1e164485741138fba42aa067c113019d038e1e383c118e1031605680371f2100b60a68139005a41fc35986b50d9e377c29881070066035c1a58127037a05f417d894f0f420314283899c818b041c1a58093052a1acc35a8ddf0d6e199c32e8325194203141ef832301c6037c09d8f95003a046c2c58afb26de10bc64e41278d661974093414d8d9e04e435b86b5020e069c00081c701ae0d7c1da80c9029a067413381a50d2a12e465583c119a5053684c8591226904e635b86b5033244d41399178824f07d4244402d8d66041c01681f5027100b635a8107233a06640c68f9d232605342c286cf037a05f4037802c8197032c0c6916a8197063c0934035806a45ca050c175019616640ec82e0806b06c48b34001806a041c02381c90002071c05080348003000481281e08143130c0a840878d9e01c602186ca806b00d409081c7006a394c2ea8175098e058201ac1c70b420fd401a406780ce061c038406780ce06440bd918680cf021c8c740358392050c0e3801307e2394c2ea81e9027e041c0ba858702c2054c2718123032a02840cb8ff3225a45ac85680350442019c0ae839504ce06a4877885b17f2207404c804a832b06342b481b1216645cc7fb9131072a2c040588b5882a7071c72985d502ea05840b28022814302848c34017801e005c04a4143828606340d89078828741dc0cb9072824f065c8b340f1832e02868b382752255027e3dd80a0811b03c406a4087831a466a038c19703624612036c5ff03be15ba02ec17503d206d40e18195128e4a8a01fc1c902a500e60ba8211020e00740ba820700e200e402e813f0e0202340368c5701e2054c0e4802324ee049c5c880b103a60b4c01f406d80da021a046c68f023a1bec36d8d38810f394c0e380c080db1794038803900ba34e411881c7011a01b40904039807206aa038c05d02ea051c0ee82070285017601980d702ea081c07c811b01f205d4103805d1aa601740ba820701ae33a40ba820701aa017410980e702c2057c10a809f087a08342018459197e008c1dd924b0052218404388ff00e1085621e862902ea22d4436893703ce066c2cf876b042e1fd2109c05d02ea081c09f8b9280bb084c10a821903ba1b8c06a880701ae051c669802300ba246c2b28029188a218499f8087055601c210cc13f042a201c06b8b62842f1c1c038421581f205d410386e3027e07740b085d702be2e5469a805d0052021c47f8d38842703e40ba82070066035c08d420d81aa05d406b8161013e00120f4c5570419049e093818703d108460af816080db1a3c036420f820e0d2a04dc19102f64542021c69100861f12000c09b000105460a88000803f007c000406b80d60002053c0a70001083694f8000839b0734000407180e20002105c8f1000100be017800082d305a400040218042))) (q (ReplayFast.packedGroup 6 0x263c9c980ce800b007c1018033110e47ac91f8004803f035c00d814d033a334a00dc0d7006600640a38085027e036400e8001003500660a3820302d2039c3459293139200e40984017828e039405340098066035c00b820303a201bc00c80dd003e00243618027026d00ae022814c804f00ac01380f302ae080c0a3809102d201045d6830f023a0342015c0d700fa016200fc1210033080c05f820300de03cc362817702d2003c006804d020a07440798203028e05a45d6830f0055005e00c814701ae007c3e487c50086005c0428cb702fe46d44a78755016a008c018811b022a072c675819b03ce21bc431813b025a31ea00bc019002e007c3e4804301ae1b2c50886b3015a020c0d387f319d5005e00f814701ae005c4a78cd30046071c00080810226053200bc01f005a051c06b813f002e03d409781c70002054c0a6402d8f92010c4798dde803f007c0a38037000200b46808034806f051c0168043000200d2016c0850cea32da00fc147003e02144a78675045a00b41c581cb006e029c0238947007900de0a380850cea12340e0878b029603b426f88db079e00f4069401f9bc202e200dc0f700910066019813f0032284400d801f00e21f2200fc0090f91006e00c85bb003647ac443803704060014936801e806f00642dd801b142203e40a3808500e200d2002c88701f2051c1018009000a134c3e5803701aa072a002c00923d6221c06b80050126043201bc4a5007d006e07c814703a200b401a814703a2035c016895701f205348f58887008600c43e28171244a1b8c2c1816f03a21f143b5814712ae023401180570136050c59b80b1026a006c43388dd006e13e202bc05510de218c09a81b880ab04ac1578c3a80631d044a385c51bbd00b644380f9005a05fc5d88eaf236900b644380f90f921f2c33a857b196e3abc2464019828e00644a781d10112008c08a808d085e180c058813510c2219c43688dd005a11bc27b85c903ee066c07f8062805b10bc0e8894f01ae00b4018814d055e03bc02a8057039201d42c183cf0769015e0e8894f0062015402181470396064c46d80d7029a05b41e780b7076a1adc1c880ed02a6137c09280ea80ab074401a403183a2051c00080a700ba0184072402d8336070c6b281e9029900660a380d700ae021400c803100de060408780c7017a01b40a680950d6a03140528097179a10bc02d819b038e070c6b280ad00ee21b4049814f059200b445a8f0f00aa1fcc0808c8700e632b202dc10f0d6a016c07180c8814b015c0a380190062035c0428181021e031c05e806d033a053204ac0a50f9101b6333814701ae2d6c000898b0f122e7c4bb80b90bd203c4260800500ee024c18580ae8063015c0a380d70046045409b81350806218c45b819d029a2d6c04a4019811a035c01880890046045409b842f0c0602c409a808110c2219c431886d109a237445b84f909ee17242e6813903ee066c201806d0032025608180ee80db030c088807b039605bc03687df18d5015e0a380d7040601bc0448023022a04d4430886d012a055402b842f1b46037c0b4405981ae024c12f80590155055607985db0bb2080c073806f01ae21a401c80ef055e053204ac20300de022406b8137023e081401440398406000401c9293012a1c4c36288f480af05340008057026209ba077c8a5197d030e07788070185048e011866f1805045e091808e813304cc0d780f3013102fe093815f005e02fa06ac1c11d09034e069815480a7014c06a410781aa041c08b4017820e005a0b1c93f01a903d607a80d482c306dc06a40cb8196035204bc09701a905760dd80d48107020c06a4021820e00820add20301a9006e00d80d48207040c06a407980f20352061c1070185056612a80d48293246c06a407f80fe03520a2c4cd01a9050e4d080d48283041c2f0413d905e035209dc49701a904e674080d4826b492c06a4131820e323a097c107183904b62b280d482573acc06a412991ee0352092c10724c9048e19b80d481d303a406a411f86720352058c0b101a9036608380d8822304c406a4109825a0352082c107022103f6083834681470cc406a40038006028a077c0ef01a901060838041026902a6054803481eb03d408a40a782da029a02bc20300ad006606b801880b704cc02d409b8806026a078c5d502b503960b680e481bb080c0c140678992019a067c43d0c39032e22a81b6818f04cc42c40bd82661ab205bc725021102d60ab8104815f1a5c06540ab825e037200ec107015e0072052c7890069026e1ff86bf00622cc204cc14901f21b3c00081fd0171025610184d08117041c06b91eb068e2b7409f80d900063c34101808783323f6a042d1c308c21f2a003c0d301561a64003870c80fb056406a4005800a0352035c10700d6007203ac6b7010d01be099812680d730c419b8cea80a703a405b4051817a2d92027c0d719d5012e0a38022807b012c0cb803c809735f40cc8ece807b062c6ba403580ce00f40b3804f01ae02e401a845716c6059c00e8165004602c409181f8808b068c64e403d817200d40e4807d0286019c03a80d702ce0d7c0ce803d031a164485681c7017100f605c8167230e00f40f5836b008a21e442a877b00d501161b5821f053e083a01ed187007a02e46008173008a44c48cf820f17f2014c1108685058e) (q (ReplayFast.packedGroup 5 0x1c217800900161eec0118b6d1861002e40580068013001c405806a800b000410581db000a051c06c400580060034001814101ae30140028069004604a4430886d025602ec0058015188900160a387008003035c0078147001200140f88011004633a4622812d02922184675886d025600040a04011828e0024005400f800e051c004800501ae06840d681410026002c0118ce919a63274622812d086a03a4430886d03e6066c2ca400b800647ac05d400981ae082c00280230162001c00187d5034206b40a88cd30d9e002c04f4005800a002421181ff01b6003c02a80990041001600491eb002e023400880a30009005e004800f002b07c48f58001028204ac008c007102231aa007c86f10c604d4011400183a247ac1018169026200041374009800e1154059842f0012008c3f681350052218c45b81588013001c0998023101602f409380f3016204d469a86e30a62219c0408588800f001c0a8800f04060674004400f80de003a004c009000634c2007c0070006050406b813f00a202ec0a391eb004600cc02f800f10c221b40958c68801f02c400480031a6248ec0968cec800f001c001800d840603cc5d680010461001e00186cf028e002400380c10772019a003c13f0066035c0a3808d0012000c00080b90232038424580bb0046017c028800f001a47ac058815d020a042c00380528017155c0b681bd1ca602a402680a08013051c06b80030012047c67340098006002409f8b908013000c0e88ce70046023404180b1026a2c7c088400782c603a4634400581d2058c01140038012001400181d1028e035c00b80fb014e25e40a2870107221c4c07e400381ae05840088147005e04fc06b801d0116053401981d1000e083c001400781ae023409f8023002a037c00e80d9000e0444425886307020d5c21e8018800f035c03d80f7000e24ec091800a803304fc01180d9109221b46b2819b020d005600e81091096218c1ab813d070100460a38023022e051c09f80d903a2056c012803b010e3c32002c009028e035c002813f0036080c07985f10066008c00c8117041e035c0a6815b00de1c0406c8fdd1fbe36846d2808f074e139c00a80111da6155431392ce803700240a3813f01b2001404680850096056c00f80270196044400d808100023c42013c009028e04fc025815b010a036407b402581ae083a00fc147011a04fc025815b010a036400280d7029a045c0ce801b01ee044200dc84b10c604d45bf400581ae051c00f80f302ae0074101806f0e0217c400d814d0066001408a811b004a2184436893702563114389804f03ce1cf40cd802b01be111c294896d0e0e) (ReplayFast.packedGroup 3 0xcc00080d717760004001813f166d000e00181650009000e0008023016204d443188b700122ed400080070006027400280db0115002600380010806000c21583c308b247ac0a140038002035c0018064800b035c000800300de017a000c007027e1eec00080d700122d8c4058b95013247ac0a88b4f01d201e41e883fd03f60012004c00301990016100870480030004002814701ae0234004800b000e10bc3dd91eb004601fc5b6816301d22fc2005c08d03b6036400e800b23d603f40458fdc801747ac03f4009801205840ed801d011a008c6018a7f10ce213404181108013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37596 : (runProg 6 (evenMask 217) (s37596,get4 s37596 0) p37596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z7040,(R u1 Z3 1)⟩,⟨Z776,Z4410,Z776,Z776⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z154,Z3503,Z7307,Z154⟩,⟨(R u20 Z1004 20),Z4651,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1753,(R (R Z5613 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z6470,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3765,Z7540,Z334⟩,⟨Z1177,Z4842,Z1177,Z1177⟩,⟨Z1953,(R (R Z5779 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2784 u120 120),Z6692,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z485 u12 12),Z4146,(R Z7724 u92 92),(R Z485 u12 12)⟩,⟨Z1353,Z5175,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,Z6842,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R Z7096 u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5493,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6274,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7335,(R u65 Z226 65)⟩,⟨Z1096,Z4683,Z1096,Z1096⟩,⟨(R u44 Z1820 44),Z5666,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2558 113),(R Z6510 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3850,(R Z7580 u92 92),Z365⟩,⟨Z1199,Z4883,Z1199,Z1199⟩,⟨(R u103 Z2013 103),(R (R Z5813 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2895 49),Z6738,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z529,Z4186,(R Z7789 u99 99),Z529⟩,⟨Z1382,(R (R Z5231 u56 56) u120 120),Z1382,Z1382⟩,⟨(R (R Z2239 u99 99) u108 108),Z6053,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3049,Z6875,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7146,(R u65 Z62 65)⟩,⟨(R Z931 u84 84),Z4518,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6378,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩⟩,⟨⟨Z285,Z3633,(R Z7492 u99 99),Z285⟩,⟨Z1125,(R (R Z4711 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1856,(R (R Z5704 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2649 u56 56),Z6552,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3979,(R Z7633 u92 92),(R u80 Z388 80)⟩,⟨Z1241,Z5096,Z1241,Z1241⟩,⟨(R u103 Z2058 103),(R (R Z5859 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2975,Z6794,Z2975,Z2975⟩⟩,⟨⟨Z564,Z4250,Z564,Z564⟩,⟨(R u20 Z1418 20),(R (R Z5273 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6086,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6930,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,Z7217,(R u1 Z99 1)⟩,⟨(R Z986 u84 84),Z4565,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3689,(R Z7514 u92 92),Z302⟩,⟨Z1147,Z4803,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5744,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6608,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4031,Z7675,(R u65 Z434 65)⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨Z2994,(R Z6818 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z694 u16 16),Z4359,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z6982 u92 92),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3270 64),Z7060,(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z809 76) 80),Z4419,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6240,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3527,(R Z7311 u99 99),Z174⟩,⟨(R u20 Z1008 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1759,Z5638,Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3799,Z7544,(R u103 Z342 103)⟩,⟨Z1181,Z4848,Z1181,Z1181⟩,⟨Z1963,(R (R Z5784 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2802,Z6713,Z2802,Z2802⟩⟩,⟨⟨Z495,Z4162,(R Z7736 u99 99),Z495⟩,⟨(R Z1357 u92 92),(R (R Z5183 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2193 44),Z6018,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3033,Z6846,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R Z7107 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3589,(R Z7351 u92 92),Z247⟩,⟨Z1107,(R (R Z4694 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1825,(R (R Z5676 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z6518 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3861,(R Z7586 u92 92),(R Z374 u16 16)⟩,⟨Z1203,(R (R Z4894 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5843 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2933 113),Z6750,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4202,Z7844,(R Z536 u12 12)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R u44 Z2244 44),(R Z6057 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6889,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7202,(R u65 Z66 65)⟩,⟨Z936,Z4533,Z936,Z936⟩,⟨(R u93 Z1591 93),Z5540,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),Z6402,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z289,Z3641,Z7498,Z289⟩,⟨Z1134,(R (R Z4716 u56 56) u120 120),Z1134,Z1134⟩,⟨(R (R Z1865 u99 99) u108 108),Z5715,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6564,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z392,Z4002,(R Z7638 u92 92),Z392⟩,⟨(R (R Z1252 u84 84) u120 120),Z5104,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2065 103),Z5866,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2982,Z6798,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4316,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1426,Z5292,Z1426,Z1426⟩,⟨(R u45 Z2303 45),Z6113,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z6950 u99 99),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R Z7229 u99 99),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z4594,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5581 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3715,(R Z7520 u92 92),Z308⟩,⟨Z1155,Z4812,Z1155,Z1155⟩,⟨Z1930,(R (R Z5748 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2754,Z6620,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4036 u56 56) u120 120),(R Z7689 u92 92),(R u65 Z447 65)⟩,⟨Z1316,Z5147,Z1316,Z1316⟩,⟨(R u44 Z2151 44),Z5982,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2998,Z6823,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z711 80),Z4367,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1490 93),Z5420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),(R Z6988 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),Z7085,(R u65 Z21 65)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4444,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1510 29),Z5474,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6248,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3533,Z7318,(R u76 Z182 76)⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z6486,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3816,Z7568,Z347⟩,⟨Z1186,Z4862,Z1186,Z1186⟩,⟨Z1971,Z5797,Z1971,Z1971⟩,⟨Z2828,Z6721,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z499 76),Z4170,Z7745,(R u76 Z499 76)⟩,⟨Z1362,(R (R Z5187 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2198 44),Z6030,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3038,(R Z6852 u99 99),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R Z7118 u92 92),(R u1 Z38 1)⟩,⟨(R u20 Z897 20),Z4496,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1557 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z262,Z3595,(R Z7362 u99 99),Z262⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨(R u44 Z1829 44),(R (R Z5694 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2591 49),(R Z6528 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z7599 u99 99),(R Z379 u16 16)⟩,⟨Z1209,Z5060,Z1209,Z1209⟩,⟨Z2030,(R (R Z5847 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2946,Z6754,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z542 76),Z4226,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1408 u92 92),Z5252,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2250 44),Z6064,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6903,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R Z7206 u99 99),(R u65 Z70 65)⟩,⟨Z962,(R (R Z4538 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1595 93),Z5553,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R Z6408 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z293,Z3647,Z7504,Z293⟩,⟨Z1139,Z4730,Z1139,Z1139⟩,⟨(R (R Z1869 u99 99) u108 108),Z5733,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6580 u99 99),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z4011,(R Z7643 u99 99),(R u80 Z396 80)⟩,⟨(R u29 Z1260 29),Z5114,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2082 u120 120),(R (R Z5870 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2986,Z6806,Z2986,Z2986⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4333,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z5297,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6959,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z7242 u92 92),(R u65 Z117 65)⟩,⟨(R u20 Z996 20),(R (R Z4606 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1723,Z5591,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R Z6451 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3729,Z7526,(R Z322 u39 39)⟩,⟨Z1167,Z4820,Z1167,Z1167⟩,⟨Z1940,(R (R Z5757 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2770,Z6658,Z2770,Z2770⟩⟩,⟨⟨Z465,Z4046,(R (R Z7697 u92 92) u99 99),Z465⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨Z2170,Z5990,Z2170,Z2170⟩,⟨Z3009,(R Z6829 u92 92),Z3009,Z3009⟩⟩,⟨⟨Z724,Z4386,Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z6190 u92 92),Z2329,Z2329⟩,⟨Z3211,Z6993,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7091,(R u65 Z25 65)⟩,⟨(R u80 (R u76 Z822 76) 80),(R (R Z4455 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1530 93),Z5478,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6256,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,Z7330,(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5649 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z6498 u92 92) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3824,Z7575,Z357⟩,⟨Z1195,Z4869,Z1195,Z1195⟩,⟨Z1975,Z5808,Z1975,Z1975⟩,⟨(R u103 Z2832 103),Z6734,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z510,(R (R Z4175 u56 56) u120 120),Z7761,Z510⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2231,Z6036,Z2231,Z2231⟩,⟨Z3044,Z6858,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R Z7128 u99 99),(R u1 Z42 1)⟩,⟨Z926,Z4502,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6367 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z276,Z3616,Z7390,Z276⟩,⟨Z1119,Z4704,Z1119,Z1119⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6540,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3881,Z7609,(R u80 Z384 80)⟩,⟨(R u20 Z1218 20),Z5071,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2048,Z5854,Z2048,Z2048⟩,⟨Z2965,Z6761,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4239 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨(R u44 Z2259 44),Z6072,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6920,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3422,Z7212,(R u1 Z89 1)⟩,⟨Z982,Z4550,Z982,Z982⟩,⟨(R Z1627 u16 16),(R (R Z5568 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2502 49),(R Z6416 u99 99),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z297,Z3665,Z7509,Z297⟩,⟨Z1143,Z4765,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5738,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6588 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z402,Z4022,(R Z7654 u99 99),Z402⟩,⟨(R u93 Z1287 93),Z5131,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5958,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6810,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6971 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3493,(R Z7259 u99 99),(R Z139 u99 99)⟩,⟨(R u20 Z1000 20),Z4615,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1737,(R (R Z5604 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z6458 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3735,(R Z7534 u99 99),Z329⟩,⟨Z1172,Z4828,Z1172,Z1172⟩,⟨Z1947,Z5771,Z1947,Z1947⟩,⟨Z2780,Z6678,Z2780,Z2780⟩⟩,⟨⟨Z478,Z4134,(R (R Z7703 u92 92) u99 99),Z478⟩,⟨Z1332,Z5162,Z1332,Z1332⟩,⟨Z2180,Z5998,Z2180,Z2180⟩,⟨Z3023,(R Z6834 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R Z748 u16 16),Z4402,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),Z5449,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6204,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u128 128),(R Z7007 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3265 64),(R Z7042 u92 92),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z804 76) 80),Z4414,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6218,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3505,Z7308,(R u20 Z160 20)⟩,⟨(R u20 Z1005 20),Z4652,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1755,(R (R Z5621 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6472,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3773,Z7541,(R u103 Z335 103)⟩,⟨Z1178,Z4843,Z1178,Z1178⟩,⟨Z1956,Z5780,Z1956,Z1956⟩,⟨Z2785,Z6694,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z486 76),Z4147,(R Z7725 u92 92),(R u76 Z486 76)⟩,⟨(R Z1354 u92 92),Z5178,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2186 u108 108),Z6012,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,Z6843,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7097,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6280,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7337,(R u65 Z227 65)⟩,⟨Z1098,Z4687,Z1098,Z1098⟩,⟨Z1821,(R (R Z5668 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2575,(R Z6512 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z366,Z3854,(R Z7582 u92 92),Z366⟩,⟨Z1200,(R (R Z4885 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z5814,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2921 113),(R Z6739 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4187,Z7805,Z531⟩,⟨Z1383,Z5232,Z1383,Z1383⟩,⟨(R (R Z2240 u99 99) u108 108),Z6054,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3051,Z6876,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7165,(R u65 Z63 65)⟩,⟨(R Z932 u84 84),Z4526,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u44 Z2446 44),Z6382,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z286,Z3635,Z7493,Z286⟩,⟨Z1128,(R (R Z4712 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1857,Z5710,Z1857,Z1857⟩,⟨Z2662,Z6554,Z2662,Z2662⟩⟩,⟨⟨Z389,Z3990,(R (R Z7634 u92 92) u99 99),Z389⟩,⟨(R (R Z1249 u84 84) u120 120),Z5097,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2060 103),(R (R Z5863 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2976,(R Z6795 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4251,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1420,Z5274,Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6946,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,Z7219,(R u1 Z100 1)⟩,⟨Z988,Z4568,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5578,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z303,Z3690,(R Z7516 u92 92),Z303⟩,⟨Z1148,Z4804,Z1148,Z1148⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨Z2734,Z6610,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4032,Z7680,(R u65 Z440 65)⟩,⟨Z1309,(R (R Z5144 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z2995,Z6819,Z2995,Z2995⟩⟩,⟨⟨(R Z695 u16 16),Z4362,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3201,(R Z6984 u92 92),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3271 64),Z7082,(R u1 Z18 1)⟩,⟨(R u80 (R u76 Z810 76) 80),Z4422,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1507 29),Z5466,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6242,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3528,Z7312,(R u76 Z176 76)⟩,⟨(R u20 Z1009 20),(R (R Z4660 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1760,(R (R Z5639 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z6480,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3810,Z7558,(R u103 Z344 103)⟩,⟨Z1182,Z4849,Z1182,Z1182⟩,⟨Z1966,(R (R Z5785 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2805,Z6718,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z496 76),Z4163,(R Z7737 u99 99),(R u76 Z496 76)⟩,⟨Z1358,Z5184,Z1358,Z1358⟩,⟨(R u44 Z2194 44),Z6020,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3034,(R Z6848 u99 99),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R Z7109 u99 99),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5502,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6354,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z249,Z3591,(R Z7353 u99 99),Z249⟩,⟨Z1108,(R (R Z4695 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u44 Z1826 44),(R (R Z5689 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),(R Z6520 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3866,(R Z7588 u99 99),(R Z375 u16 16)⟩,⟨Z1204,(R (R Z4898 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u103 Z2027 103),Z5844,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2934 113),Z6751,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4206,Z7849,(R Z537 u12 12)⟩,⟨Z1404,(R (R Z5243 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u44 Z2245 44),(R Z6058 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u64 Z3059 64),(R Z6892 u99 99),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z7203,(R u65 Z67 65)⟩,⟨(R u20 Z941 20),Z4534,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1592 93),Z5541,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6404,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z290,Z3642,(R Z7501 u92 92),Z290⟩,⟨Z1135,(R (R Z4718 u56 56) u120 120),Z1135,Z1135⟩,⟨(R (R Z1866 u99 99) u108 108),Z5718,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6570 u99 99),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z393 80),Z4006,(R Z7639 u92 92),(R u80 Z393 80)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5109,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2067,Z5867,Z2067,Z2067⟩,⟨Z2983,Z6800,Z2983,Z2983⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4318,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u20 Z1428 20),Z5293,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2304 45),Z6115,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6951,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z7230,(R u1 Z104 1)⟩,⟨(R u20 Z993 20),Z4599,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5582 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3719,(R Z7522 u99 99),Z314⟩,⟨Z1158,Z4814,Z1158,Z1158⟩,⟨Z1934,(R (R Z5749 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2757 u56 56),Z6624,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R Z7691 u92 92),(R u65 Z452 65)⟩,⟨Z1321,Z5148,Z1321,Z1321⟩,⟨(R u44 Z2152 44),Z5984,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6824,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z712 80),Z4370,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),(R Z6989 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3280 64),(R Z7086 u99 99),(R u65 Z22 65)⟩,⟨(R u80 Z818 80),Z4450,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1527 93),Z5475,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R Z6250 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3536,Z7320,(R u76 Z185 76)⟩,⟨(R u29 Z1057 29),Z4670,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),Z5646,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z6488,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3817,Z7570,Z353⟩,⟨Z1187,Z4863,Z1187,Z1187⟩,⟨Z1972,(R (R Z5798 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u103 Z2829 103),(R Z6722 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z500 76),Z4171,Z7746,(R u76 Z500 76)⟩,⟨Z1366,(R (R Z5188 u56 56) u120 120),Z1366,Z1366⟩,⟨(R u44 Z2199 44),Z6032,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3041,(R Z6853 u99 99),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7120 u92 92),(R u1 Z39 1)⟩,⟨Z900,(R (R Z4498 u56 56) u120 120),Z900,Z900⟩,⟨(R u29 Z1564 29),Z5516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6362,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z263,Z3613,(R Z7364 u99 99),Z263⟩,⟨Z1116,Z4701,Z1116,Z1116⟩,⟨Z1830,Z5695,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z6534 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3878,(R Z7600 u99 99),Z380⟩,⟨(R u20 Z1212 20),Z5062,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2041,(R (R Z5848 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2947,(R Z6755 u99 99),Z2947,Z2947⟩⟩,⟨⟨(R u76 Z543 76),Z4234,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1409 u92 92),Z5253,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2253 44),(R Z6066 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3066 44),Z6905,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,Z7207,(R u65 Z71 65)⟩,⟨Z979,(R (R Z4539 u56 56) u120 120),Z979,Z979⟩,⟨Z1604,Z5554,Z1604,Z1604⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z294,Z3649,Z7506,Z294⟩,⟨Z1140,Z4731,Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R (R Z5734 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,(R Z6582 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z397 80),Z4012,Z7644,(R u80 Z397 80)⟩,⟨(R u29 Z1261 29),Z5120,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2083,(R (R Z5871 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2987,(R Z6807 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),Z5298,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6126 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6960 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7248 u99 99),(R u65 Z125 65)⟩,⟨(R u20 Z997 20),(R (R Z4607 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2517 113),(R Z6452 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3730,Z7528,(R Z323 u39 39)⟩,⟨Z1169,(R (R Z4822 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1943,Z5768,Z1943,Z1943⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨Z466,Z4047,(R (R Z7699 u92 92) u99 99),Z466⟩,⟨Z1328,Z5159,Z1328,Z1328⟩,⟨Z2171,Z5992,Z2171,Z2171⟩,⟨Z3018,(R (R Z6830 u92 92) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z745 u16 16),Z4387,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),Z5434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z6192 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3216 64),Z6995,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7092,(R u65 Z26 65)⟩,⟨(R u80 Z823 80),(R (R Z4456 u56 56) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),Z5480,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,Z6264,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z201 1),Z3563,(R Z7332 u92 92),(R u1 Z201 1)⟩,⟨(R u93 Z1082 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5658,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z6500 u92 92) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3830,Z7576,Z359⟩,⟨Z1196,Z4870,Z1196,Z1196⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨(R u103 Z2833 103),Z6735,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z512,(R (R Z4176 u56 56) u120 120),(R Z7770 u99 99),Z512⟩,⟨Z1374,(R (R Z5218 u56 56) u120 120),Z1374,Z1374⟩,⟨(R (R Z2236 u99 99) u108 108),Z6046,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3045,Z6860,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7131,(R u1 Z43 1)⟩,⟨Z927,Z4506,Z927,Z927⟩,⟨(R u29 Z1568 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),(R Z6368 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z277,Z3617,Z7489,Z277⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨(R u44 Z1835 44),Z5701,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2614 113),Z6546,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,Z3884,Z7624,Z385⟩,⟨Z1229,Z5072,Z1229,Z1229⟩,⟨(R Z2052 u39 39),Z5855,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2970,Z6766,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4240 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1414,(R (R Z5264 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6078,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R Z6921 u92 92),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3424,Z7213,(R u1 Z90 1)⟩,⟨(R Z983 u84 84),Z4551,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1640 80),Z5569,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2505 49),Z6418,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3671,Z7510,Z298⟩,⟨Z1144,(R (R Z4780 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R Z6592 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4027,(R Z7658 u99 99),Z406⟩,⟨(R u93 Z1292 93),Z5133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5962,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6812,Z2991,Z2991⟩⟩,⟨⟨Z671,(R (R Z4354 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1483 29),Z5304,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6973 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7269,Z141⟩,⟨(R u20 Z1001 20),Z4618,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1749,Z5606,Z1749,Z1749⟩,⟨Z2522,(R Z6460 u99 99),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),Z3741,(R Z7535 u99 99),(R u103 Z330 103)⟩,⟨Z1173,Z4831,Z1173,Z1173⟩,⟨Z1948,Z5772,Z1948,Z1948⟩,⟨(R Z2781 u120 120),Z6680,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4135,(R Z7706 u92 92),(R Z481 u12 12)⟩,⟨Z1341,Z5172,Z1341,Z1341⟩,⟨Z2182,Z6000,Z2182,Z2182⟩,⟨Z3024,(R Z6836 u92 92),Z3024,Z3024⟩⟩,⟨⟨Z750,Z4404,Z750,Z750⟩,⟨(R u93 Z1499 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3259 u128 128),Z7010,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),Z7054,(R u1 Z5 1)⟩,⟨(R u80 Z805 80),Z4415,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6220,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3506,(R Z7309 u92 92),(R Z163 u12 12)⟩,⟨(R u20 Z1006 20),Z4654,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1756,(R (R Z5634 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6474,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3793,Z7542,(R u103 Z336 103)⟩,⟨Z1179,(R (R Z4845 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1957,Z5782,Z1957,Z1957⟩,⟨(R Z2786 u120 120),Z6696,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4154,(R Z7733 u99 99),(R u76 Z488 76)⟩,⟨(R Z1355 u92 92),(R (R Z5179 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2188 u108 108),Z6014,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3031,Z6844,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7101,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5498,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3577,Z7341,(R u65 Z232 65)⟩,⟨Z1101,Z4691,Z1101,Z1101⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6514 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3855,(R Z7583 u92 92),Z369⟩,⟨Z1201,(R (R Z4890 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5839 u56 56) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2927 113),Z6740,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4194,Z7810,(R Z533 u12 12)⟩,⟨Z1386,Z5235,Z1386,Z1386⟩,⟨(R Z2241 u99 99),Z6055,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3052,Z6885,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,Z7174,(R u65 Z64 65)⟩,⟨(R Z933 u84 84),Z4528,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6386,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z287,Z3637,Z7495,Z287⟩,⟨Z1132,(R (R Z4714 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1860,(R (R Z5713 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2668,Z6556,Z2668,Z2668⟩⟩,⟨⟨(R u80 Z390 80),Z3994,(R Z7635 u92 92),(R u80 Z390 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5098 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2061 103),(R (R Z5864 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2978,Z6796,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),Z4252,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u20 Z1422 20),(R (R Z5281 u56 56) u120 120),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2299 45),Z6096,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6947,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7221,(R u1 Z101 1)⟩,⟨(R u20 Z990 20),(R (R Z4575 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z305,Z3691,(R Z7517 u92 92),Z305⟩,⟨Z1149,(R (R Z4809 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1925,Z5746,Z1925,Z1925⟩,⟨Z2743,Z6612,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4034 u56 56) u120 120),Z7685,(R u65 Z441 65)⟩,⟨Z1310,Z5145,Z1310,Z1310⟩,⟨(R u44 Z2140 44),Z5978,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2996,(R Z6820 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z696,Z4363,Z696,Z696⟩,⟨(R u93 Z1488 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6170,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3202,(R Z6986 u92 92),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3274 64),Z7083,(R u65 Z19 65)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4426,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6244,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3530,Z7314,(R u76 Z178 76)⟩,⟨(R u20 Z1012 20),Z4663,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1761,(R (R Z5643 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z6482,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3811,Z7559,(R u103 Z345 103)⟩,⟨Z1183,(R (R Z4855 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1967,Z5786,Z1967,Z1967⟩,⟨(R (R Z2810 u39 39) u56 56),Z6719,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z497 76),Z4164,(R Z7739 u99 99),(R u76 Z497 76)⟩,⟨(R Z1359 u92 92),Z5185,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2196 44),Z6022,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3035,(R Z6850 u99 99),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7110,(R u1 Z36 1)⟩,⟨Z883,Z4492,Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6356,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z255,Z3593,Z7356,Z255⟩,⟨Z1111,(R (R Z4696 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u44 Z1827 44),Z5692,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2589 49),(R Z6524 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3868,Z7591,(R Z377 u16 16)⟩,⟨(R u20 Z1206 20),(R (R Z4899 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5845,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u113 Z2939 113),Z6752,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4210,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1406,Z5244,Z1406,Z1406⟩,⟨(R u44 Z2247 44),(R Z6060 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3060 44),Z6893,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,(R Z7204 u92 92),(R u65 Z68 65)⟩,⟨(R u20 Z942 20),Z4536,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1593 93),Z5545,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6405 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3644,Z7502,Z291⟩,⟨Z1136,(R (R Z4719 u56 56) u120 120),Z1136,Z1136⟩,⟨(R Z1867 u99 99),(R (R Z5721 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2678 u84 84),(R Z6572 u99 99),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u80 Z394 80),Z4009,(R Z7640 u92 92),(R u80 Z394 80)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z2069,Z5868,Z2069,Z2069⟩,⟨Z2984,Z6801,Z2984,Z2984⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4322,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1431 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2306 45),Z6118,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6953,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R Z7238 u92 92),(R u65 Z115 65)⟩,⟨(R u20 Z994 20),Z4602,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5583 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6449 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3725,Z7523,Z317⟩,⟨Z1160,Z4815,Z1160,Z1160⟩,⟨Z1936,Z5750,Z1936,Z1936⟩,⟨Z2768,Z6654,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4042,(R Z7692 u92 92),Z455⟩,⟨Z1322,Z5150,Z1322,Z1322⟩,⟨Z2156,(R Z5986 u92 92),Z2156,Z2156⟩,⟨Z3000,Z6825,Z3000,Z3000⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),(R Z6990 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3283 64),Z7087,(R u65 Z23 65)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4452,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1528 93),Z5476,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6252 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3538,(R Z7323 u99 99),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),Z4674,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),(R (R Z5647 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6494 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3818,Z7572,Z354⟩,⟨Z1193,(R (R Z4864 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1973,(R (R Z5803 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u103 Z2830 103),Z6723,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z501 76),Z4172,Z7756,(R u76 Z501 76)⟩,⟨Z1368,(R (R Z5189 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z3042,(R Z6854 u99 99),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R Z7122 u92 92),(R u1 Z40 1)⟩,⟨Z901,(R (R Z4499 u56 56) u120 120),Z901,Z901⟩,⟨(R u29 Z1565 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R Z6365 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3614,(R Z7365 u99 99),Z267⟩,⟨Z1117,Z4702,Z1117,Z1117⟩,⟨(R u44 Z1832 44),(R (R Z5698 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),(R Z6536 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3879,(R Z7603 u99 99),(R u80 Z381 80)⟩,⟨(R u20 Z1213 20),Z5068,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2043,(R (R Z5849 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2959,Z6756,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z544 76),Z4236,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1410 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2254 44),(R Z6068 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3067,(R Z6906 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z87,Z3417,Z7209,Z87⟩,⟨Z980,(R (R Z4540 u56 56) u120 120),Z980,Z980⟩,⟨Z1606,(R (R Z5555 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6412,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z295,Z3651,Z7507,Z295⟩,⟨Z1141,Z4758,Z1141,Z1141⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6584 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,Z4014,Z7646,Z398⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2988,Z6808,Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6132,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6961,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z7249,(R u65 Z126 65)⟩,⟨(R u20 Z998 20),(R (R Z4608 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1735,(R (R Z5594 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6454,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3732,(R Z7531 u99 99),(R Z324 u39 39)⟩,⟨Z1170,Z4823,Z1170,Z1170⟩,⟨Z1945,Z5769,Z1945,Z1945⟩,⟨Z2778,Z6668,Z2778,Z2778⟩⟩,⟨⟨Z476,Z4122,(R (R Z7700 u92 92) u99 99),Z476⟩,⟨Z1329,Z5160,Z1329,Z1329⟩,⟨Z2172,(R Z5994 u99 99),Z2172,Z2172⟩,⟨Z3020,(R Z6831 u92 92),Z3020,Z3020⟩⟩,⟨⟨(R Z746 u16 16),Z4394,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),Z5438,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z6198 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7001 u99 99),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7093,(R u65 Z27 65)⟩,⟨(R u80 Z827 80),Z4459,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1532 93),Z5489,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z207 1),Z3564,Z7333,(R u1 Z207 1)⟩,⟨(R u93 Z1083 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R (R Z5659 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z6502 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3843,(R Z7578 u92 92),Z360⟩,⟨Z1197,(R (R Z4872 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2006 103),(R (R Z5811 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2835 u120 120),Z6736,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z524,Z4179,(R Z7774 u99 99),Z524⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R (R Z2237 u99 99) u108 108),Z6050,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3046,Z6861,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z7137 u99 99),(R u1 Z44 1)⟩,⟨Z928,Z4510,Z928,Z928⟩,⟨(R u29 Z1569 29),Z5529,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6370,Z2435,Z2435⟩⟩,⟨⟨Z281,Z3620,(R Z7490 u92 92),Z281⟩,⟨Z1122,Z4708,Z1122,Z1122⟩,⟨(R u44 Z1836 44),(R (R Z5702 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),Z6548,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3885,Z7625,Z386⟩,⟨Z1230,Z5091,Z1230,Z1230⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5857 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2972,(R Z6770 u99 99),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z548 76),Z4246,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u20 Z1415 20),Z5267,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6082,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3072 44),(R Z6923 u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z7215,(R u1 Z91 1)⟩,⟨(R Z984 u84 84),Z4553,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1646 80),Z5572,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2506 113),Z6420,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3675,(R Z7512 u92 92),Z299⟩,⟨Z1145,Z4799,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5741,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6596 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,Z7661,(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5964,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6813,Z2992,Z2992⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4356 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6150,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z6974,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3496,Z7284,(R u20 Z147 20)⟩,⟨(R u20 Z1002 20),Z4619,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1750,Z5608,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6462,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3756,(R Z7536 u99 99),Z332⟩,⟨Z1174,(R (R Z4834 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1950,(R (R Z5775 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2782 u120 120),Z6682,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z482 u12 12),Z4138,(R Z7707 u92 92),(R Z482 u12 12)⟩,⟨Z1342,Z5173,Z1342,Z1342⟩,⟨(R Z2183 u108 108),Z6006,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,(R Z6839 u99 99),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4406 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),Z7029,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3268 64),Z7056,(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z808 76) 80),Z4418,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1505 29),Z5463,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6238,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3512,Z7310,(R u76 Z172 76)⟩,⟨(R u20 Z1007 20),(R (R Z4658 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1757,Z5637,Z1757,Z1757⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,Z7543,(R u103 Z341 103)⟩,⟨Z1180,Z4846,Z1180,Z1180⟩,⟨Z1962,(R (R Z5783 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z489 76),Z4155,(R Z7735 u99 99),(R u76 Z489 76)⟩,⟨(R Z1356 u92 92),Z5180,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨Z3032,Z6845,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7104,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1552,(R (R Z5499 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3586,(R (R Z7344 u92 92) u99 99),Z244⟩,⟨Z1102,(R (R Z4693 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u44 Z1823 44),Z5670,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),(R Z6516 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z372,Z3856,(R Z7585 u92 92),Z372⟩,⟨(R u20 Z1202 20),Z4891,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5840,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2928 113),Z6742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4198,Z7835,(R Z534 u12 12)⟩,⟨Z1401,Z5240,Z1401,Z1401⟩,⟨(R u44 Z2243 44),Z6056,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3055 44),Z6887,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7176,(R u65 Z65 65)⟩,⟨Z934,Z4530,Z934,Z934⟩,⟨(R u93 Z1590 93),Z5539,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z6396,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z288,Z3639,Z7496,Z288⟩,⟨Z1133,(R (R Z4715 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1863,Z5714,Z1863,Z1863⟩,⟨(R Z2675 u120 120),Z6560,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z391,Z3998,(R Z7637 u92 92),Z391⟩,⟨(R Z1251 u120 120),Z5099,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2063 103),(R (R Z5865 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2979,(R Z6797 u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4314,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u20 Z1424 20),Z5282,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2300 45),Z6108,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6948 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R Z7227 u92 92),(R u1 Z102 1)⟩,⟨(R u20 Z991 20),(R (R Z4576 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z306,Z3710,(R Z7519 u92 92),Z306⟩,⟨Z1154,Z4810,Z1154,Z1154⟩,⟨Z1927,(R (R Z5747 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2753,Z6616,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4035 u56 56) u120 120),(R (R Z7688 u92 92) u99 99),(R u65 Z446 65)⟩,⟨Z1315,Z5146,Z1315,Z1315⟩,⟨(R u44 Z2150 44),Z5980,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z6821,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z708 80),Z4366,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),Z5312,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),(R Z6987 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),(R Z7084 u92 92),(R u65 Z20 65)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4434,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1509 29),Z5472,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6246,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z180,Z3531,Z7317,Z180⟩,⟨Z1042,Z4664,Z1042,Z1042⟩,⟨Z1762,Z5644,Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6484,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R Z7567 u92 92),(R u103 Z346 103)⟩,⟨Z1184,Z4859,Z1184,Z1184⟩,⟨Z1969,Z5787,Z1969,Z1969⟩,⟨(R u103 Z2827 103),(R Z6720 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4167,Z7742,(R u76 Z498 76)⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z6024,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3037,(R Z6851 u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z7112,(R u1 Z37 1)⟩,⟨(R u20 Z894 20),Z4494,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z6358 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z261,Z3594,Z7360,Z261⟩,⟨Z1113,Z4698,Z1113,Z1113⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6526 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3874,(R Z7597 u99 99),(R Z378 u16 16)⟩,⟨(R u20 Z1207 20),(R (R Z4900 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5846,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2942,(R Z6753 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z541 76),Z4218,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1407 u92 92),Z5248,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2248 44),Z6062,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3062 44),Z6895,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3401,Z7205,(R u65 Z69 65)⟩,⟨Z954,(R (R Z4537 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1594 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R Z6406 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z292,Z3645,(R Z7503 u99 99),Z292⟩,⟨Z1137,(R (R Z4720 u56 56) u120 120),Z1137,Z1137⟩,⟨(R (R Z1868 u99 99) u108 108),Z5724,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6578 u99 99),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z395,Z4010,(R Z7641 u92 92),Z395⟩,⟨(R u29 Z1255 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,(R (R Z5869 u56 56) u120 120),Z2071,Z2071⟩,⟨Z2985,Z6803,Z2985,Z2985⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1436 u12 12),Z5295,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2307 45),Z6120,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6956,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z7240 u92 92),(R u65 Z116 65)⟩,⟨(R u20 Z995 20),Z4604,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z6450 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3726,Z7525,Z321⟩,⟨Z1164,Z4817,Z1164,Z1164⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨Z2769,Z6656,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4043,(R Z7694 u92 92),Z459⟩,⟨Z1323,(R (R Z5153 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2161,(R Z5988 u92 92),Z2161,Z2161⟩,⟨Z3006,Z6826,Z3006,Z3006⟩⟩,⟨⟨Z722,Z4378,Z722,Z722⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6188,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z6992 u99 99),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7089,(R u65 Z24 65)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R Z4454 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6254,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3540,Z7324,Z194⟩,⟨(R u93 Z1076 93),Z4676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R (R Z5648 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6496 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3823,Z7573,Z356⟩,⟨Z1194,Z4865,Z1194,Z1194⟩,⟨Z1974,(R (R Z5807 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2831,Z6726,Z2831,Z2831⟩⟩,⟨⟨Z504,(R (R Z4174 u56 56) u120 120),Z7760,Z504⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨Z2215,Z6035,Z2215,Z2215⟩,⟨Z3043,Z6857,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R Z7125 u92 92),(R u1 Z41 1)⟩,⟨Z908,(R (R Z4500 u56 56) u120 120),Z908,Z908⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6366 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z270,Z3615,Z7375,Z270⟩,⟨Z1118,Z4703,Z1118,Z1118⟩,⟨(R u44 Z1833 44),Z5699,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2605 113),Z6538,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3880,Z7606,Z382⟩,⟨Z1215,(R (R Z5069 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2045,(R (R Z5853 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2962,Z6759,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4238 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1411 u92 92),Z5255,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2256 44),Z6070,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3068 44),Z6918,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z7210,Z88⟩,⟨Z981,Z4547,Z981,Z981⟩,⟨(R u64 Z1624 64),Z5567,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2498 49),(R Z6414 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z296,Z3661,Z7508,Z296⟩,⟨Z1142,(R (R Z4764 u56 56) u120 120),Z1142,Z1142⟩,⟨(R Z1894 u39 39),Z5736,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),(R Z6586 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 Z399 80),Z4016,(R Z7652 u99 99),(R u80 Z399 80)⟩,⟨(R u93 Z1286 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,(R Z6809 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4342,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5300,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6136 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6968,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7251,(R u65 Z128 65)⟩,⟨(R u20 Z999 20),Z4611,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6456,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3733,(R Z7533 u99 99),(R Z325 u39 39)⟩,⟨Z1171,Z4824,Z1171,Z1171⟩,⟨Z1946,(R (R Z5770 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨Z477,Z4130,(R (R Z7702 u92 92) u99 99),Z477⟩,⟨Z1330,(R (R Z5161 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2179,(R Z5996 u99 99),Z2179,Z2179⟩,⟨Z3022,(R Z6833 u92 92),Z3022,Z3022⟩⟩,⟨⟨(R Z747 u16 16),Z4399,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z6200 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3254,(R Z7003 u99 99),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7095,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R Z7334 u99 99),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4680 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1819,Z5665,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6504 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3847,(R (R Z7579 u92 92) u99 99),Z363⟩,⟨Z1198,Z4873,Z1198,Z1198⟩,⟨(R u103 Z2011 103),(R (R Z5812 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2893,(R Z6737 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z525,Z4183,(R Z7782 u99 99),Z525⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6052,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3047,Z6869,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R Z7139 u99 99),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),Z4514,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z5533,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 Z2440 44),Z6372,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z283,Z3632,Z7491,Z283⟩,⟨Z1124,(R (R Z4710 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u44 Z1838 44),(R (R Z5703 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z387 80),Z3978,Z7630,(R u80 Z387 80)⟩,⟨Z1235,Z5093,Z1235,Z1235⟩,⟨(R u103 Z2057 103),(R (R Z5858 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2973,Z6793,Z2973,Z2973⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨Z1417,Z5272,Z1417,Z1417⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6084,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3080,Z6924,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,(R Z7216 u92 92),(R u1 Z92 1)⟩,⟨(R Z985 u84 84),Z4556,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5573 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3679,(R (R Z7513 u92 92) u99 99),Z300⟩,⟨Z1146,Z4802,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5743 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6606,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z4030,Z7674,Z429⟩,⟨Z1304,Z5139,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5966,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2993,Z6815,Z2993,Z2993⟩⟩,⟨⟨(R Z693 u16 16),Z4358,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),Z5306,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6154,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),Z6977,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3498,Z7285,(R u20 Z153 20)⟩,⟨(R u20 Z1003 20),Z4650,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1751,Z5610,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6464,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3763,(R Z7537 u99 99),(R u103 Z333 103)⟩,⟨Z1175,Z4839,Z1175,Z1175⟩,⟨Z1951,Z5776,Z1951,Z1951⟩,⟨(R Z2783 u120 120),Z6684,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4142,(R Z7709 u92 92),(R Z483 u12 12)⟩,⟨Z1343,(R (R Z5174 u56 56) u120 120),Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6008,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,Z6840,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4408 u56 56) u120 120),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6214,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3261 u128 128),Z7039,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37596 ok37596)
