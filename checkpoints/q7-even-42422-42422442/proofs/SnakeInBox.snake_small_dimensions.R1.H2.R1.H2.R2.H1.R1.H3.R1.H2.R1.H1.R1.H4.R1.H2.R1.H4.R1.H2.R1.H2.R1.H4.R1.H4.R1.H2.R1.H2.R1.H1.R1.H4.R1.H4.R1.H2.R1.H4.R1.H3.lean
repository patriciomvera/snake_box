import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s19226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923975952810030) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 140747555733526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027382921) (lf 3408145)) (node (node (lf 22541666230281) (lf 1130504671472320532) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 828752498369429540) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3318163)) (node (node (lf 1225023080250834952) (lf 1130517868833275972) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 65424767508503) (lf 15369543845) (lf 116559508168744)) (node (node (lf 48929945346069) (lf 8707601867903835865096) (lf 48929945346069) (lf 48929945346069)) (lf 4362575917) (lf 16443662549) (lf 1008905282778464280))) (node (node (node (lf 1597579) (lf 1130480481410842632) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 140748495257636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 936861435992506508) (lf 3309863)) (node (node (lf 13624254603) (lf 1130522263792844822) (lf 13624254603) (lf 13624254603)) (node (lf 1433773) (lf 9076689904751377694788) (lf 1433773) (lf 1433773)) (lf 1827027) (lf 3195253)) (node (node (lf 86321931657363) (lf 138002668781648) (lf 86321931657363) (lf 86321931657363)) (lf 9076626847213796245654) (lf 15503777959) (lf 123156980588590)) (node (node (lf 119307280490633) (lf 101164465455116) (lf 119307280490633) (lf 119307280490633)) (lf 4228309039) (lf 16577650871) (lf 15034122396))) (node (node (node (lf 10000343173) (lf 1130538755527983112) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 12348883000) (lf 11342766217) (lf 11342766217)) (lf 1843409) (lf 3211577)) (node (node (lf 112711552966797) (lf 1269864) (lf 112711552966797) (lf 112711552966797)) (lf 12148170899) (lf 140752589668560) (lf 123154966536208)) (node (node (lf 7822122132367603810436) (lf 1130537662861443182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416639157) (lf 15906726093) (lf 123158390112320)) (node (node (lf 1302559) (lf 114358739402766) (lf 1302559) (lf 1302559)) (lf 11806492703664705601592) (lf 140753864687800) (lf 116561924046878))) (node (node (node (lf 4764917767) (lf 1130484879860072462) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 130855843250256) (lf 59926403964965) (lf 59926403964965)) (lf 1761367) (lf 3227973)) (node (node (lf 96217938911371) (lf 1130533259983028262) (lf 96217938911371) (lf 96217938911371)) (lf 101716973740197) (lf 1990819) (lf 15033720988)) (node (node (lf 100615985504407) (lf 6789077433839769534472) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371881738282) (lf 1958097) (lf 1008900884195016720)) (node (node (lf 1368227) (lf 82473304375316) (lf 1368227) (lf 1368227)) (lf 1459221259480481796) (lf 3195139) (lf 963886879764824104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923976355463220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7305793441184017317910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564237449) (lf 3277079)) (node (node (lf 9740061028098951421956) (lf 1130522263658627092) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594852390) (lf 9445804912619148918820) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15101272279) (lf 3309923)) (node (node (lf 14026940559) (lf 1130534361507938372) (lf 14026940559) (lf 14026940559)) (lf 93696104730989123407855638) (lf 7047274567) (lf 123156576927779)) (node (node (lf 48929945329673) (lf 747672311913824264) (lf 48929945329673) (lf 48929945329673)) (lf 499757) (lf 16443416757) (lf 123159530635288))) (node (node (node (lf 1089541) (lf 10402988040) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 114360350015526) (lf 57727112241189) (lf 57727112241189)) (lf 7449747527) (lf 3375405)) (node (node (lf 1155085) (lf 1130537656955863062) (lf 1155085) (lf 1155085)) (lf 1433745) (lf 1728715) (lf 3449251)) (node (node (lf 117108525670547) (lf 1130538760359821392) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558581) (lf 1621353597059760168) (lf 864790095440904244)) (node (node (lf 972878684850667668) (lf 9396092940) (lf 972878684850667668) (lf 972878684850667668)) (lf 516143) (lf 16577896633) (lf 1008898686111252510))) (node (node (node (lf 11074117765) (lf 1130485979237498892) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 140749837434936) (lf 12416524425) (lf 12416524425)) (lf 14295916691) (lf 3440955)) (node (node (lf 7527046286980976582794) (lf 15973179502) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8929043885775664726162) (lf 106994141370981130044981282) (lf 774708756306296856)) (node (node (lf 7822230220957885309060) (lf 1153059509691744372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416639129) (lf 15906480301) (lf 15034056771)) (node (node (lf 1288063580368977934) (lf 134149948997646) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 12953575609) (lf 1711438234930479164) (lf 1008923974879068190))) (node (node (node (lf 11208302727) (lf 1130494775464869902) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 15838576744) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426780905495) (lf 3162439)) (node (node (lf 783705509597364358) (lf 1153059504457252902) (lf 783705509597364358) (lf 783705509597364358)) (lf 134702859460757) (lf 7852597349) (lf 774708756708950046)) (node (node (lf 118209782161559) (lf 101164197019656) (lf 118209782161559) (lf 118209782161559)) (lf 2056381) (lf 2105553) (lf 1008906381753237520)) (node (node (lf 29140078370853) (lf 107762072190996) (lf 29140078370853) (lf 29140078370853)) (lf 125908377247941) (lf 3318163) (lf 7084360466799689891884)))) (node (node (node (node (lf 1335429) (lf 1008923976489680950) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 108862657576996) (lf 100616656707719) (lf 100616656707719)) (lf 118760544960648) (lf 3440927)) (node (node (lf 10268778631) (lf 1130538756333289492) (lf 10268778631) (lf 10268778631)) (node (lf 11745452175) (lf 1062940778773151782) (lf 11745452175) (lf 11745452175)) (lf 14564384921) (lf 3260777)) (node (node (lf 14026940553) (lf 1130517868967493702) (lf 14026940553) (lf 14026940553)) (lf 101717107957927) (lf 7986798663) (lf 810742501865848876)) (node (node (lf 10330573028832560988180) (lf 8781478916191355863048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12685058205) (lf 7986896951) (lf 123156577878056))) (node (node (node (lf 4630585349) (lf 1130511267736879112) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 130853024677926) (lf 31338833158153) (lf 31338833158153)) (lf 183623811121166) (lf 3457327)) (node (node (lf 86321394720907) (lf 11141341222) (lf 86321394720907) (lf 86321394720907)) (lf 1581225) (lf 1126021966727823514) (lf 3416479)) (node (node (lf 117108525703317) (lf 1130538760896692312) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 7449976939) (lf 123158390014004)) (node (node (lf 1302683) (lf 82472901722126) (lf 1302683) (lf 1302683)) (lf 12953575583) (lf 17248985305) (lf 954858789117739038))) (node (node (node (lf 13221798021) (lf 1130504670935449612) (lf 13221798021) (lf 13221798021)) (node (lf 7181017131) (lf 114362497499206) (lf 7181017131) (lf 7181017131)) (lf 134704738771141) (lf 3375425)) (node (node (lf 1140973575) (lf 16846340214) (lf 1140973575) (lf 1140973575)) (lf 64324987412517) (lf 1925351) (lf 123158389784600)) (node (node (lf 47830836387863) (lf 6051171642093026263048) (lf 47830836387863) (lf 47830836387863)) (lf 12416622745) (lf 909415) (lf 15034122435)) (node (node (lf 999903581552459926) (lf 6789140487533087719438) (lf 999903581552459926) (lf 999903581552459926)) (lf 565315) (lf 210014640652350) (lf 1008901985317273640))) (node (node (node (lf 13355835527) (lf 1130517865209397262) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 130857722298476) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 135804250415303) (lf 3457359)) (node (node (lf 1187857) (lf 1130522266074546232) (lf 1187857) (lf 1187857)) (lf 9002857885867424759956) (lf 7315693637) (lf 123155906060318)) (node (node (lf 118208171532423) (lf 9127657480) (lf 118208171532423) (lf 118208171532423)) (lf 1466539) (lf 16577896691) (lf 1008923973939544080)) (node (node (lf 88255274414894044026257412) (lf 129752305074196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15503909063) (lf 3514795) (lf 123158993928236)))) (node (node (node (node (lf 1335431) (lf 1008923977160769600) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 129753378816036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13758980235) (lf 3326245)) (node (node (lf 6198790635083801870468) (lf 1130504671606538262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452239) (lf 7969876246530466807864) (lf 16040452239) (lf 16040452239)) (lf 1843417) (lf 3244397)) (node (node (lf 12013707411) (lf 1130534361642156102) (lf 12013707411) (lf 12013707411)) (lf 135801968320663) (lf 16040911047) (lf 123158389948460)) (node (node (lf 119307280507029) (lf 78074720927756) (lf 119307280507029) (lf 119307280507029)) (lf 4362592311) (lf 16577880279) (lf 123157383184436))) (node (node (node (lf 2483200005) (lf 137997836943368) (lf 2483200005) (lf 2483200005)) (node (lf 10920724715757726105608) (lf 107764488110136) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15101206733) (lf 3359031)) (node (node (lf 95118293082253) (lf 16845946950) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 141302345441489) (lf 3473791)) (node (node (lf 99516339626117) (lf 138005219033192) (lf 99516339626117) (lf 99516339626117)) (lf 31339638497305) (lf 1941613) (lf 123158390030390)) (node (node (lf 86321998758028) (lf 91268994875406) (lf 86321998758028) (lf 86321998758028)) (lf 864796144030826654) (lf 140753999134936) (lf 954863187164315678))) (node (node (node (lf 2617319431) (lf 1130533258238197772) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 135253218738246) (lf 15772016811) (lf 15772016811)) (lf 1098997070630109380) (lf 3506497)) (node (node (lf 3154370575) (lf 1130512369261789222) (lf 3154370575) (lf 3154370575)) (lf 64324987297813) (lf 1990891) (lf 98966986522676)) (node (node (lf 87421443301523) (lf 81372987424776) (lf 87421443301523) (lf 87421443301523)) (lf 516157) (lf 131407344877742) (lf 123155772473360)) (node (node (lf 319523) (lf 747675610448707598) (lf 319523) (lf 319523)) (lf 1663171) (lf 2105537) (lf 1008911880922071080))) (node (node (node (lf 1122313) (lf 1130537656418992142) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 6789149506826970382372) (lf 15906218149) (lf 15906218149)) (lf 8191327264458147414166) (lf 3473751)) (node (node (lf 44531361882121) (lf 1130537659237564472) (lf 44531361882121) (lf 44531361882121)) (lf 1499191) (lf 6778560549) (lf 819747502097350696)) (node (node (lf 7896026202252887867526) (lf 140746616209416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2056347) (lf 2007157) (lf 6420223625954293252120)) (node (node (lf 6641602578041397330052) (lf 91269531746326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14027382981) (lf 3293449) (lf 1008906383766503470))))) (node (node (node (node (node (lf 155653) (lf 1008906384169156660) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 7305658333195195957270) (lf 1368103) (lf 1368103)) (lf 14564253833) (lf 3457297)) (node (node (lf 9740061023700435124228) (lf 1130511268542185492) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 9445561718239270469668) (lf 61026049810471) (lf 61026049810471)) (lf 189121973370904) (lf 3514795)) (node (node (lf 79724190736521) (lf 1130522266879852612) (lf 79724190736521) (lf 79724190736521)) (lf 65424633159703) (lf 1892455) (lf 963862685005709347)) (node (node (lf 31337759301641) (lf 9445471630853560107016) (lf 31337759301641) (lf 31337759301641)) (lf 532541) (lf 16443662517) (lf 1008906382290108440))) (node (node (node (lf 1335443) (lf 1130481580922486792) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 101166210285606) (lf 1384489) (lf 1384489)) (lf 1062963875027697804) (lf 3326247)) (node (node (lf 11476787339) (lf 137998776467478) (lf 11476787339) (lf 11476787339)) (lf 12953444521) (lf 1827019) (lf 3277173)) (node (node (lf 99516071190675) (lf 1130533262801600592) (lf 99516071190675) (lf 99516071190675)) (lf 9076653869361651826838) (lf 1108016365720617126) (lf 123156979802158)) (node (node (lf 119309428007049) (lf 107761535320076) (lf 119309428007049) (lf 119309428007049)) (lf 4228309023) (lf 1112522164304265398) (lf 123159664885846))) (node (node (node (lf 11074084997) (lf 1153059502443986952) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 129754720993336) (lf 12416524453) (lf 12416524453)) (lf 1712273) (lf 3277113)) (node (node (lf 6346382602072256233604) (lf 2056296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16308936883) (lf 140752589619408) (lf 123158389719056)) (node (node (lf 7822230220957885309074) (lf 1130538762373087342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106115288719513) (lf 15906726061) (lf 14228750499)) (node (node (lf 157232243326990) (lf 9530310670) (lf 157232243326990) (lf 157232243326990)) (lf 1441222253865320508) (lf 2056435) (lf 123158993813534))) (node (node (node (lf 4765048839) (lf 1130485979371716622) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 134154378182736) (lf 59926403964941) (lf 59926403964941)) (lf 65426915254343) (lf 3260741)) (node (node (lf 96217938911367) (lf 1130534359494672422) (lf 96217938911367) (lf 96217938911367)) (lf 134702322573477) (lf 8929278100447367282850) (lf 15033663555)) (node (node (lf 118208171548823) (lf 7305586267904576503816) (lf 118208171548823) (lf 118208171548823)) (lf 1564861) (lf 17248919761) (lf 954858788178214928)) (node (node (lf 1400995) (lf 90169885884436) (lf 1400995) (lf 1400995)) (lf 14295867589) (lf 3219847) (lf 123159530766376)))) (node (node (node (node (lf 1106053) (lf 1008911881861595190) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 91270471270436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14564335753) (lf 3424537)) (node (node (lf 84122371432583) (lf 1130533258775068692) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 828753597881057318) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 123709622509721) (lf 3342691)) (node (node (lf 9731940489) (lf 1130537660042870852) (lf 9731940489) (lf 9731940489)) (lf 93696104703966975552176150) (lf 7047274535) (lf 123156577935400)) (node (node (lf 48932092846101) (lf 8707610875103090622472) (lf 48932092846101) (lf 48932092846101)) (lf 12953559221) (lf 1103514964915290292) (lf 1008923974476415000))) (node (node (node (lf 872488965) (lf 16845438984) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 118758396592166) (lf 31338833174537) (lf 31338833174537)) (lf 5436399631) (lf 3391789)) (node (node (lf 24740152582155) (lf 1130538756467507222) (lf 24740152582155) (lf 24740152582155)) (lf 1417385) (lf 2056403) (lf 3187075)) (node (node (lf 117110136283283) (lf 1153059507275825232) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 1621353597059760168) (lf 112162266964020)) (node (node (lf 972878684850667656) (lf 134149814779916) (lf 972878684850667656) (lf 972878684850667656)) (lf 516127) (lf 17249001689) (lf 954857689606094878))) (node (node (node (lf 13221601413) (lf 10403020812) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 114362363281476) (lf 828755251310133384) (lf 828755251310133384)) (lf 16309215443) (lf 3473723)) (node (node (lf 7527046286980976582788) (lf 16846274670) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1482805) (lf 1892581) (lf 112161126023192)) (node (node (lf 1237015) (lf 76974940848136) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 1067481769849749676) (lf 15034056899)) (node (node (lf 105014031999119) (lf 135249460641806) (lf 105014031999119) (lf 105014031999119)) (lf 12953559225) (lf 8658018415) (lf 918828893258219560))) (node (node (node (lf 13355786375) (lf 1130504671069667342) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 15972810856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1540295949653041222) (lf 3260743)) (node (node (lf 783713206245908618) (lf 1130511270958104632) (lf 783713206245908618) (lf 783713206245908618)) (lf 134702322458773) (lf 7047258181) (lf 783715955963707422)) (node (node (lf 100615985488019) (lf 108860778528776) (lf 100615985488019) (lf 100615985488019)) (lf 1564851) (lf 140753462198480) (lf 1008911879311458320)) (node (node (lf 55528894341157) (lf 114359142055956) (lf 55528894341157) (lf 55528894341157)) (lf 8412670172895966150788) (lf 3350935) (lf 1008905284120641580)))) (node (node (node (node (lf 1597573) (lf 116561924325440) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 114360215797796) (lf 127005875314855) (lf 127005875314855)) (lf 118761216065672) (lf 3473695)) (node (node (lf 10268778629) (lf 10403102742) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 1153012772662738982) (lf 12819226791) (lf 12819226791)) (lf 1777877) (lf 3309929)) (node (node (lf 1543675923) (lf 1130522267014070342) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 7986798631) (lf 864785697394393132)) (node (node (lf 10330573028832560988168) (lf 9445561702846107680776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12684992669) (lf 7986798679) (lf 123156846313516))) (node (node (node (lf 1409392645) (lf 1130512367248523272) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 134151559610406) (lf 57728185999397) (lf 57728185999397)) (lf 183625824387086) (lf 3506479)) (node (node (lf 95118293049483) (lf 16845684774) (lf 95118293049483) (lf 95118293049483)) (lf 1384593) (lf 15101321431) (lf 3359103)) (node (node (lf 99516071190661) (lf 138004547862632) (lf 99516071190661) (lf 99516071190661)) (lf 31339772715033) (lf 16040943819) (lf 864791194952532022)) (node (node (lf 1269907) (lf 6789077437138304417806) (lf 1269907) (lf 1269907)) (lf 12819292335) (lf 17248985273) (lf 1008901984646184990))) (node (node (node (lf 1105927) (lf 1130512367516958732) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 13288407110) (lf 11611234443) (lf 11611234443)) (lf 119311307415701) (lf 3408193)) (node (node (lf 25840603766799) (lf 17181925504) (lf 25840603766799) (lf 25840603766799)) (lf 31339638464533) (lf 1990887) (lf 89620802142238)) (node (node (lf 47832447000599) (lf 6789041405042750504968) (lf 47832447000599) (lf 47832447000599)) (lf 12953526425) (lf 909359) (lf 123159664312355)) (node (node (lf 999903581552459918) (lf 738668411193950222) (lf 999903581552459918) (lf 999903581552459918)) (lf 581699) (lf 2105473) (lf 954862088323760168))) (node (node (node (lf 11208417415) (lf 137998239596558) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 134156257230956) (lf 11611234469) (lf 11611234469)) (lf 135804250415255) (lf 3244369)) (node (node (lf 9346855575561) (lf 138001058168888) (lf 9346855575561) (lf 9346855575561)) (lf 9002839869819446395028) (lf 7315693605) (lf 774711505823563816)) (node (node (lf 118209782210711) (lf 129751499767816) (lf 118209782210711) (lf 118209782210711)) (lf 2056371) (lf 16443662547) (lf 123155772538904)) (node (node (lf 99517413531813) (lf 134150351650836) (lf 99517413531813) (lf 99517413531813)) (lf 14430036103) (lf 3547567) (lf 123159530799148)))) (node (node (node (node (lf 1597575) (lf 15034122444) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 130852890460196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 114912724033677) (lf 3162407)) (node (node (lf 1006739467) (lf 1130511268676403222) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1153022668267388984) (lf 96218744414351) (lf 96218744414351)) (lf 15101272217) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1130537660177088582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7010591510958326464662) (lf 16040911015) (lf 810743601377476654)) (node (node (lf 101715094462601) (lf 81373255860236) (lf 101715094462601) (lf 101715094462601)) (lf 4362592303) (lf 16577880247) (lf 123157517402166))) (node (node (node (lf 4630683653) (lf 1130533257969762312) (lf 4630683653) (lf 4630683653)) (node (lf 11342766245) (lf 108863999754296) (lf 11342766245) (lf 11342766245)) (lf 1712333) (lf 3424567)) (node (node (lf 112710479126669) (lf 13959913552) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 1153045214564909264) (lf 3506559)) (node (node (lf 117108525670533) (lf 140754333728872) (lf 117108525670533) (lf 117108525670533)) (lf 35737953443865) (lf 7315742765) (lf 112163072270400)) (node (node (lf 103364630364308) (lf 101164599672846) (lf 103364630364308) (lf 103364630364308)) (lf 1581121) (lf 140753999134904) (lf 1008906382692761630))) (node (node (node (lf 4764803079) (lf 1130534357749841932) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 140750776959046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 972894631594852500) (lf 3522881)) (node (node (lf 87420906365067) (lf 1130517866820010022) (lf 87420906365067) (lf 87420906365067)) (lf 93089501971846011145191444) (lf 1925315) (lf 100066498150454)) (node (node (lf 100615582834835) (lf 82472499068936) (lf 100615582834835) (lf 100615582834835)) (lf 499755) (lf 1958125) (lf 954849992085061648)) (node (node (lf 352291) (lf 8707610878401625505806) (lf 352291) (lf 352291)) (lf 1728707) (lf 17248821441) (lf 116561924128808))) (node (node (node (lf 13745036271623) (lf 1130538755930636302) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992653) (lf 747687705076613156) (lf 12684992653) (lf 12684992653)) (lf 9076798002144061571222) (lf 3490135)) (node (node (lf 1224988445433233416) (lf 1130538758749208632) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 31339772796967) (lf 16443613413) (lf 864783498371137576)) (node (node (lf 7896026205551422750854) (lf 6125057697579801018376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227824150015983770) (lf 7852679221) (lf 1008898685708599320)) (node (node (lf 8412526040113757855906) (lf 101165136543766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14564253893) (lf 3326217) (lf 1008911881324724270))))) (node (node (node (node (node (lf 286727) (lf 1008911881727377460) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 7305739397988488773654) (lf 30239724216359) (lf 30239724216359)) (lf 14564335813) (lf 3490065)) (node (node (lf 9740061028098481635332) (lf 1130512368053829652) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 1062939679261524004) (lf 61026049777679) (lf 61026049777679)) (lf 14564384981) (lf 3162467)) (node (node (lf 9731956877) (lf 138001863475268) (lf 9731956877) (lf 9731956877)) (lf 93694038668630720082395158) (lf 7449944167) (lf 963862690173468712)) (node (node (lf 48929945346057) (lf 6789149491433807593480) (lf 48929945346057) (lf 48929945346057)) (lf 4094074925) (lf 16443547861) (lf 1008911879848329240))) (node (node (node (lf 1597587) (lf 1130484879457419272) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 107763280150566) (lf 31338833174565) (lf 31338833174565)) (lf 1062962225558880396) (lf 3375401)) (node (node (lf 13624270987) (lf 1130533258909286422) (lf 13624270987) (lf 13624270987)) (lf 1433769) (lf 2056415) (lf 3309941)) (node (node (lf 117108257235091) (lf 1130534362313244752) (lf 117108257235091) (lf 117108257235091)) (lf 9076653868811560468630) (lf 197919140266084) (lf 123158389964846)) (node (node (lf 828746454143238280) (lf 114358605185036) (lf 828746454143238280) (lf 828746454143238280)) (lf 516151) (lf 17249001717) (lf 918826693563842590))) (node (node (node (lf 13221568645) (lf 1130481581190922252) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 130854232637496) (lf 11342749833) (lf 11342749833)) (lf 14430150867) (lf 3359035)) (node (node (lf 7526974222789667537028) (lf 15838961772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12282388627) (lf 843877) (lf 89620667891736)) (node (node (lf 7822230218758660702340) (lf 1153059509289091182) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953526455) (lf 15906676941) (lf 15034056739)) (node (node (lf 157234323775510) (lf 129751902421006) (lf 157234323775510) (lf 157234323775510)) (lf 1441222253865320504) (lf 2056427) (lf 963886879093735454))) (node (node (node (lf 9597689991) (lf 10403037198) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 14496366680) (lf 33538124849165) (lf 33538124849165)) (lf 48934106488855) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 1130537658029604902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101716973625493) (lf 1876069) (lf 15033983132)) (node (node (lf 100615582834823) (lf 90169080578056) (lf 100615582834823) (lf 100615582834823)) (lf 1548467) (lf 2105581) (lf 1008901983706660880)) (node (node (lf 1466531) (lf 91269397528596) (lf 1466531) (lf 1466531)) (lf 13758931077) (lf 3285391) (lf 1008923975550156840)))) (node (node (node (node (lf 1138821) (lf 123158994010166) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 101166076067876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118761216065732) (lf 3359007)) (node (node (lf 9731907719) (lf 1130534358286712852) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 9445561719338782097446) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1777879) (lf 3178857)) (node (node (lf 114908697043081) (lf 1130538759554515012) (lf 114908697043081) (lf 114908697043081)) (lf 93696104730989123407757334) (lf 7986864231) (lf 123156577148968)) (node (node (lf 48932092846089) (lf 9445480638052814864392) (lf 48932092846089) (lf 48932092846089)) (lf 12953559197) (lf 2023543) (lf 116558837022750))) (node (node (node (lf 1409359877) (lf 1130494775062216712) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 11140923430) (lf 57728185999399) (lf 57728185999399)) (lf 7449747471) (lf 3359023)) (node (node (lf 24740152582149) (lf 11007123492) (lf 24740152582149) (lf 24740152582149)) (lf 1581229) (lf 2056395) (lf 3219847)) (node (node (lf 86321931657349) (lf 138003205652568) (lf 86321931657349) (lf 86321931657349)) (lf 31339772813337) (lf 197919140266024) (lf 123157383241780)) (node (node (lf 972878684850651272) (lf 140746884644876) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575607) (lf 17249001657) (lf 1008900885134540830))) (node (node (node (lf 11074183301) (lf 16845471756) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 13154189380) (lf 3154485291) (lf 3154485291)) (lf 14430134419) (lf 3506491)) (node (node (lf 1171471) (lf 16375832692) (lf 1171471) (lf 1171471)) (lf 31339638579237) (lf 1876163) (lf 123156242300952)) (node (node (lf 47830433718291) (lf 5534662808028219293704) (lf 47830433718291) (lf 47830433718291)) (lf 12953526453) (lf 1957999) (lf 15034122403)) (node (node (lf 855771350710796430) (lf 140747018862606) (lf 855771350710796430) (lf 855771350710796430)) (lf 17248559289) (lf 210015311806526) (lf 1008900885805629480))) (node (node (node (lf 10134610055) (lf 1130511268139532302) (lf 10134610055) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 16375513192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1540279456911376406) (lf 3293511)) (node (node (lf 783713206245908614) (lf 1130512370469748792) (lf 783713206245908614) (lf 783713206245908614)) (lf 6936804533563976614036) (lf 7047258149) (lf 864780749256523806)) (node (node (lf 118208171532435) (lf 114358336749576) (lf 118208171532435) (lf 118208171532435)) (lf 1564843) (lf 7986913395) (lf 123158993698832)) (node (node (lf 88255274378863047984037892) (lf 118757188632596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 3449251) (lf 1008906383632285740)))) (node (node (node (node (lf 1138823) (lf 123158994092096) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 118758262374436) (lf 100617059360903) (lf 100617059360903)) (lf 118761216049288) (lf 3490079)) (node (node (lf 92919001391241) (lf 16845553686) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 8781713119864653971494) (lf 11745419407) (lf 11745419407)) (lf 14564368537) (lf 3342697)) (node (node (lf 1234013787166769171) (lf 138001997692998) (lf 1234013787166769171) (lf 1234013787166769171)) (lf 101717107859607) (lf 6912794663) (lf 123156846370860)) (node (node (lf 10330573028832560971784) (lf 1062924286098735112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 864795044384964764) (lf 7986798647) (lf 112161864253486))) (node (node (node (lf 2483134469) (lf 1130517864806744072) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 135251071254566) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 3391797)) (node (node (lf 112710479093899) (lf 16845832248) (lf 112710479093899) (lf 112710479093899)) (lf 1581201) (lf 15101321375) (lf 3383707)) (node (node (lf 117108257235077) (lf 138004682096744) (lf 117108257235077) (lf 117108257235077)) (lf 35737953542185) (lf 16040943787) (lf 123157517459510)) (node (node (lf 1269899) (lf 675618016410648590) (lf 1269899) (lf 1269899)) (lf 12819292319) (lf 16443449529) (lf 954862087652671518))) (node (node (node (lf 1006706695) (lf 1130517865075179532) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 129755660517446) (lf 15772000427) (lf 15772000427)) (lf 134704738771093) (lf 3440961)) (node (node (lf 2080514063) (lf 1130504672680280102) (lf 2080514063) (lf 2080514063)) (lf 64325255864357) (lf 1892547) (lf 92369916756008)) (node (node (lf 47832447049751) (lf 639585920856735752) (lf 47832447049751) (lf 47832447049751)) (lf 12416524441) (lf 16040943791) (lf 123159664312387)) (node (node (lf 8191210140077751713934) (lf 8707601871202370748430) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1614019) (lf 1056833) (lf 1008905283852206120))) (node (node (node (lf 13355901063) (lf 1130533258372415502) (lf 13355901063) (lf 13355901063)) (node (lf 11611234445) (lf 135255768875116) (lf 11611234445) (lf 11611234445)) (lf 135804116066455) (lf 3359063)) (node (node (lf 44531361898509) (lf 1130533261190987832) (lf 44531361898509) (lf 44531361898509)) (lf 9002857884217955877012) (lf 7852564549) (lf 783718705078321192)) (node (node (lf 6715326495144419672198) (lf 130851011411976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1400987) (lf 16577880275) (lf 954849992621932568)) (node (node (lf 99517413499013) (lf 140747421515796) (lf 99517413499013) (lf 99517413499013)) (lf 15503777927) (lf 3178761) (lf 1008923975818592300)))) (node (node (node (node (lf 1204363) (lf 123159665279062) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 134151425392676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 130305886822541) (lf 3211559)) (node (node (lf 9597722763) (lf 1130512368188047382) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9445795916415010439224) (lf 131403384938639) (lf 131403384938639)) (lf 15101272217) (lf 3482023)) (node (node (lf 1220629) (lf 1130538759688732742) (lf 1220629) (lf 1220629)) (lf 9076653869361651925158) (lf 16577781959) (lf 112161864310830)) (node (node (lf 119307280507017) (lf 90169349013516) (lf 119307280507017) (lf 119307280507017)) (lf 4362592287) (lf 16577781975) (lf 123158188490816))) (node (node (node (lf 4630814725) (lf 1130534357481406472) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 114361557975096) (lf 101716168335525) (lf 101716168335525)) (lf 15101206733) (lf 3506487)) (node (node (lf 95118293049477) (lf 16846028880) (lf 95118293049477) (lf 95118293049477)) (lf 7717953587) (lf 123709958062288) (lf 3539327)) (node (node (lf 117110136348821) (lf 1130534364192292972) (lf 117110136348821) (lf 117110136348821)) (lf 11511025036863824265240) (lf 7315693613) (lf 123158188548160)) (node (node (lf 103364630364300) (lf 107761669537806) (lf 103364630364300) (lf 103364630364300)) (lf 1441187619047702584) (lf 135256306548920) (lf 954868684722536478))) (node (node (node (lf 2617368583) (lf 1130537656284774412) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 13959495760) (lf 1417261) (lf 1417261)) (lf 1098997070630109332) (lf 3178821)) (node (node (lf 87420906365063) (lf 1130522264866586662) (lf 87420906365063) (lf 87420906365063)) (lf 93091568025198314593337380) (lf 1925283) (lf 105564056289344)) (node (node (lf 118207768879251) (lf 6051207670890045292552) (lf 118207768879251) (lf 118207768879251)) (lf 516147) (lf 17248936145) (lf 1008893187613507600)) (node (node (lf 417827) (lf 828740403741523982) (lf 417827) (lf 417827)) (lf 178127595151426) (lf 17248821441) (lf 963882481718313000))) (node (node (node (lf 22541129293831) (lf 1130485979774369812) (lf 22541129293831) (lf 22541129293831)) (node (lf 130303739076749) (lf 8707610890496253411364) (lf 130303739076749) (lf 130303739076749)) (lf 9076770979996205891734) (lf 3211609)) (node (node (lf 1225023080250851340) (lf 1153059505665212472) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 31339772698647) (lf 15906676901) (lf 112161460650019)) (node (node (lf 1253401) (lf 6789140484234552836104) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 7852564533) (lf 1008900884731887640)) (node (node (lf 8412490009117514285188) (lf 108861718052886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277897) (lf 3326221) (lf 123158993944622))))) (node (node (node (node (node (lf 548871) (lf 123158993993780) (lf 548871) (lf 548871)) (node (lf 88858040197222780681601030) (lf 7674674279463350894614) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027366537) (lf 3391763)) (node (node (lf 9740061028098951421958) (lf 1130517865612050452) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11142112669538808283150) (lf 1153011673151111204) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14564384981) (lf 3195235)) (node (node (lf 9731956873) (lf 1130533261996294212) (lf 9731956873) (lf 9731956873)) (lf 93696104730989123407855654) (lf 7986815079) (lf 963877533915988008)) (node (node (lf 31337759285257) (lf 7305658325498614562824) (lf 31337759285257) (lf 31337759285257)) (lf 499765) (lf 16443547829) (lf 123158993764376))) (node (node (node (lf 7158066364012550996100) (lf 1130485978969063432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 108862791794726) (lf 22542605918217) (lf 22542605918217)) (lf 1062963875027648652) (lf 3457321)) (node (node (lf 7453250302387237781643) (lf 1130534358420930582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1581231) (lf 1826971) (lf 3252619)) (node (node (lf 99516339626131) (lf 1130537660848177232) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 1621353597059760168) (lf 819754099167117364)) (node (node (lf 972861642219094152) (lf 118756651761676) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228243487) (lf 16577896665) (lf 954855490582806558))) (node (node (node (lf 10000375941) (lf 1130484879725854732) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 134152767569976) (lf 101716168319113) (lf 101716168319113)) (lf 16309199059) (lf 3391803)) (node (node (lf 7527046280383705464964) (lf 16846258284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16308953267) (lf 942183) (lf 756694357796782104)) (node (node (lf 7822230220957683957892) (lf 1130538762775740532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416639145) (lf 15906676909) (lf 15034056867)) (node (node (lf 157234323775502) (lf 130851414065166) (lf 157234323775502) (lf 157234323775502)) (lf 1441222253865304120) (lf 8658002029) (lf 123159530684446))) (node (node (node (lf 10134560903) (lf 16845488142) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 129756868477016) (lf 59926403915789) (lf 59926403915789)) (lf 65426915254295) (lf 3342661)) (node (node (lf 711647915559436422) (lf 1130538757541249062) (lf 711647915559436422) (lf 711647915559436422)) (lf 134702591025317) (lf 7315726437) (lf 756694358199435294)) (node (node (lf 118207768879239) (lf 91268592222216) (lf 118207768879239) (lf 118207768879239)) (lf 1548459) (lf 1941713) (lf 1008905282241593360)) (node (node (lf 1351717) (lf 101165002326036) (lf 1351717) (lf 1351717)) (lf 14295801989) (lf 3293443) (lf 1008901985585709100)))) (node (node (node (node (lf 1204357) (lf 123159530881078) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 107763145932836) (lf 100617059377319) (lf 100617059377319)) (lf 114362498449544) (lf 3408159)) (node (node (lf 92919001325703) (lf 1130537656821645332) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452199) (lf 8707800042780114944038) (lf 11745452199) (lf 11745452199)) (lf 14564384921) (lf 3211625)) (node (node (lf 14026940557) (lf 1153059506470518852) (lf 14026940557) (lf 14026940557)) (lf 93696104730988573316399126) (lf 7449927719) (lf 123158389915688)) (node (node (lf 10330428896601853558792) (lf 828737105206640648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685058221) (lf 7986896983) (lf 123155906789406))) (node (node (node (lf 2483101701) (lf 1130504670667014152) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 129753513033766) (lf 57727112241161) (lf 57727112241161)) (lf 7449665551) (lf 3408175)) (node (node (lf 1206973497100812292) (lf 16845668388) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1417361) (lf 1663131) (lf 3391869)) (node (node (lf 99516339658901) (lf 1130537661385048152) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558569) (lf 197919140249640) (lf 123157382455348)) (node (node (lf 1286299) (lf 81373390077966) (lf 1286299) (lf 1286299)) (lf 12953575599) (lf 16577667257) (lf 918829992098775070))) (node (node (node (lf 13221666949) (lf 1130494775330652172) (lf 13221666949) (lf 13221666949)) (node (lf 3020251147) (lf 129755526299716) (lf 3020251147) (lf 3020251147)) (lf 134704470319301) (lf 3350935)) (node (node (lf 1140973579) (lf 16846323828) (lf 1140973579) (lf 1140973579)) (lf 31339638579221) (lf 1876131) (lf 123155503407128)) (node (node (lf 30238650343447) (lf 78074452492296) (lf 30238650343447) (lf 30238650343447)) (lf 12416622761) (lf 909419) (lf 15034122307)) (node (node (lf 999886538786652302) (lf 6125057700878335901710) (lf 999886538786652302) (lf 999886538786652302)) (lf 1153027620231151800) (lf 210015311740990) (lf 918829992769863720))) (node (node (node (lf 11208351879) (lf 1130512367651176462) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 17180917864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1540295949585793046) (lf 3359055)) (node (node (lf 783713206178758790) (lf 1130517868027969592) (lf 783713206178758790) (lf 783713206178758790)) (lf 9002857885867424759972) (lf 7852630117) (lf 123156242350110)) (node (node (lf 100615985488007) (lf 118756383326216) (lf 100615985488007) (lf 100615985488007)) (lf 2056383) (lf 7986896947) (lf 123159530569744)) (node (node (lf 88255274414891845003001860) (lf 9932963860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12027736550504384708614) (lf 3482023) (lf 1008911881190506540)))) (node (node (node (node (lf 1204359) (lf 123159530963008) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 11006705700) (lf 127005875364007) (lf 127005875364007)) (lf 15772262603) (lf 3195173)) (node (node (lf 11342651529) (lf 1130494776001740822) (lf 11342651529) (lf 11342651529)) (node (lf 16040452263) (lf 7305793459875714990136) (lf 16040452263) (lf 16040452263)) (lf 14564368537) (lf 3195245)) (node (node (lf 10134659219) (lf 1130533262130511942) (lf 10134659219) (lf 10134659219)) (lf 135802102669479) (lf 16577847527) (lf 123156845584428)) (node (node (lf 84122774184073) (lf 1152996279988322312) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 7986667575) (lf 123156980531246))) (node (node (node (lf 4630618117) (lf 1130522262853320712) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 140748629475366) (lf 57728185999369) (lf 57728185999369)) (lf 22549241872) (lf 3424565)) (node (node (lf 86321394720901) (lf 16845930564) (lf 86321394720901) (lf 86321394720901)) (lf 864786797510852752) (lf 14967038111) (lf 3441023)) (node (node (lf 117110136316053) (lf 138005084799080) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 9224444023324234301610) (lf 123157516673078)) (node (node (lf 103914386137229) (lf 90169483231246) (lf 103914386137229) (lf 103914386137229)) (lf 12819226783) (lf 17248755897) (lf 1008905283181117470))) (node (node (node (lf 1543577607) (lf 137998105378828) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 130855172161606) (lf 11745452171) (lf 11745452171)) (lf 134704470204565) (lf 3473729)) (node (node (lf 3154255887) (lf 1130511269750145062) (lf 3154255887) (lf 3154255887)) (lf 64325255864341) (lf 1892515) (lf 95668451639342)) (node (node (lf 84023517546404981246148614) (lf 8781289765007005958152) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7084382990303170461848) (lf 16040911023) (lf 1008889889078575120)) (node (node (lf 303139) (lf 6789149494732342476814) (lf 303139) (lf 303139)) (lf 1630403) (lf 2105569) (lf 1008906383363850280))) (node (node (node (lf 13356032135) (lf 1130534357884059662) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 140753863966836) (lf 11611185293) (lf 11611185293)) (lf 9076798002144061571270) (lf 3424599)) (node (node (lf 44531361898505) (lf 1130534360702631992) (lf 44531361898505) (lf 44531361898505)) (lf 9002857885867424645268) (lf 7852564517) (lf 810740302842593320)) (node (node (lf 7895918115861830975622) (lf 134149546344456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2056363) (lf 9224480056519836713138) (lf 1008893188150378520)) (node (node (lf 125906229502117) (lf 90170020102166) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575395639430) (lf 3211529) (lf 1008905284254859310)))) (node (node (node (node (lf 1335435) (lf 123159665344598) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 135250937036836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1062963875027697860) (lf 3260711)) (node (node (lf 11476770955) (lf 1130517865746268182) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9445804923614265196600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1777817) (lf 3178869)) (node (node (lf 29138736029715) (lf 1153059506604736582) (lf 29138736029715) (lf 29138736029715)) (lf 9076653869361651925142) (lf 16577781927) (lf 123156979630115)) (node (node (lf 101715094446217) (lf 91268860657676) (lf 101715094446217) (lf 101715094446217)) (lf 532543) (lf 16577781943) (lf 15034056860))) (node (node (node (lf 9463472261) (lf 1130537656016338952) (lf 9463472261) (lf 9463472261)) (node (lf 12416524455) (lf 118759604551736) (lf 12416524455) (lf 12416524455)) (lf 14027432081) (lf 3178809)) (node (node (lf 112710479093893) (lf 16846094424) (lf 112710479093893) (lf 112710479093893)) (lf 12282405043) (lf 140752589668568) (lf 123156242235408)) (node (node (lf 6641530511650192507012) (lf 1130537662727225452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 1639370194860933164) (lf 123158187761728)) (node (node (lf 846763051944411276) (lf 108861181181966) (lf 846763051944411276) (lf 846763051944411276)) (lf 11806492703664705601592) (lf 140753998905528) (lf 1008911880250982430))) (node (node (node (lf 2617434119) (lf 1130538755796418572) (lf 2617434119) (lf 2617434119)) (node (lf 24741897609229) (lf 129756331606096) (lf 24741897609229) (lf 24741897609229)) (lf 1098997070629994644) (lf 3195205)) (node (node (lf 96217938927759) (lf 137999850209318) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025198314593337364) (lf 1990851) (lf 13691543708)) (node (node (lf 87421443301511) (lf 6124994647185017716744) (lf 87421443301511) (lf 87421443301511)) (lf 417835) (lf 2105583) (lf 1008898685171728400)) (node (node (lf 1351843) (lf 1062927584633618446) (lf 1351843) (lf 1351843)) (lf 1459221259480481796) (lf 3187075) (lf 123158993895464))) (node (node (node (lf 22541666164741) (lf 1130494775867523092) (lf 22541666164741) (lf 22541666164741)) (node (lf 8707709974640019669132) (lf 9445480653445977653284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9076798002144061472918) (lf 3277145)) (node (node (lf 1225023080250851336) (lf 1130512371275055172) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 65424767508519) (lf 16443547813) (lf 112161461657640)) (node (node (lf 13745439023113) (lf 738665112659066888) (lf 13745439023113) (lf 13745439023113)) (lf 4362575925) (lf 1675403390463279156) (lf 1008901984243531800)) (node (node (lf 8412526037914533249156) (lf 118757322850326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14564335815) (lf 3375377) (lf 123159530815534))))))
set_option maxRecDepth 524288 in
private def p19226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fa332cb0d0cc92cd601d867d16672b143424b31845a188c0444b2f813200340744ad583c20c6456a421f83c2087a594c3d316511a6e285869a965b07641054b1d83b2142c58e467b83c219ea595c02d03120212594c46507dd19ee18a867a964f028425846ad89d22bda10fc51f043d1a5634a85fa8d2f1ab434b44f589ea15fa31fc22b05fe18fc0444b25803a03ba322c6b50c8a0d82591c2fd16292c860f0867a963f010404c466d80c619b258ec2fd041519b64fe866d011307640444b1b8a6214fa589c28101d119b6589866c8d0f1ab434384c88bd317a433243f78b420fda52cc09d020a03a2289c1d900b202262898a58810f021c0008088843f0c5c10f43e187a200c41f04b1984b20dea58bc03108fd2c560ec8515041527f61e9851108c60fba311c6950c45182628582fd0c1227f45874b138d021882588c66d161b2c342924b0f89ce14aa26cc5170b4613642ac4b0d8d021a4a585c7790d1911fe1e884f507c111f623e84a108fd055e222847a8007015c0ab800301092c2618186088d2b193c34a852688d3144423483ee960f2bdc02d85f98d260214191c6810bf10c86190836b064500e60eb80388c130764304469b83b20bfc116820b13fa14b20bac00f001605d2304c50b00be082a17bc69b0c110bce17b836505e519ee03b867a8fd30e0c1c487e8960b00fc04c8015018d28fe58289e7031228fa582c187031a27b2581cb03160a285c1188a40960b08d411b8a0c960725c44b4823312c92c0653b8a2105b227d257fc95912ee0b644b24afd83be01240fc4afb822e04fa574c44109322ba257cc01d016a1af257bc5090a552bd6126828a95e714041004af1813a030a577c3d50a020804093813d004e02d41f54aed87660c6a575c11702ed2ba62eb84c295732ae41454ae7822e0512572c09d01d12b8e04e80c695bf176c2614ad981d2094c04e827e95af0c2435b863b8d5218ea0dec1af0379031604e80c4888f111c2bb46a18d5a1a82565c1e304a6009a52cc2ff0415295e00c84e294ab0f4c03183ee8d471a6c3514a3583c2146c27149fd8cb61a32355c6690d5617d22bac4e30b8615d425841f183ae00d427681f093d70e6c1df49b187061722449c3d107bd1de635586688ae7170c2b9468587a213ac1ef45738ae612c201cc2d309da00e40f7467d89d614aa31fc33d0c361aac31f4617822e0502065c163096e0752064c0c9001a032a305c3b50d09178e1f184208bc30e8c0a781c487f30e9c06c81c683a30e6c56f4149836207420a1c143001e0522123c1df008613fc173824703fd088600485e30bc1015603a805480fb1aa43054007800e000433e405587ae11d428e83f6800b015c02c805b00aa03c403d807d01f20fe452889bf13fa289c029829503c20884281851b14ae001430b821883db13b40f6461781da05842a98778800b294c002800104762b62110c05314a607840028001043a088411d831914222964276850714a90fe6078805700b2015402983d707f2224c4d889f9052a148407683f7159a12dc1da81d087f30f5c07c80f100b2015402983f913d6270451486170a422b8c56649eb87f201f4078805900aa185c51a805315ca15844e346178c2e26e414c8a308c2f0a5c14a89c687f303e403e805900aa014c002800107f22704514829503c21484566821d14ba0c5418c823b0a0a28f450984ed159614ac525868f0bc6185c0f781ed05960b4c16a826713d6298c52f8117009e115c0a28565033216fa1fcc0f100b2015402983f9145a2b5c57289c295af0a544e143f980fa016402a8ad7146a03c402983f915cb2b3429083d715c703b40b983f695af01f402c805515ae0a541fcc3f9159626f2227c44f09610a6e282852c8147028c14d80e495c316242de4adf87060f0a320c6190c8119fe355868c8bcb179433f84828c871a6c3214ad9942213b452ac52b0d1e178c30b81ed04ce159c52a4a35946a0fe45124ad795ae28d60298a2d07ae2b641fb851d14692b665168475146b2b6451a4ad787f22b5a352cadd0a5517a62f486a495bb1a3c30cc6ad0c2d17ae08c837a852717ac30c40a7836a029a147c293051e0dea33ec4830cfa0f8256dc69b0cfd2ade21885ef8bde184a338cab70ce12b662838ac895af26f414a8a2495ab147c10f4ad3872606ea568c13b0252009a09ac125026a009a567c3d707ed2b360f0852104412b2e2828ac88d3306bc565466f8d6a19ba341c6a70d31197e356865e8cf7148410f46778d321a9c33046758d6a19d22f7c5ef0ce118ae358862a8bdb17b433b463d8cf61a0c31e4acb871a06f233ec65f0d5a19f2564c007000213ac1ef8ac78a562b1632f86ad0d1d2b0e0d881b501cd2b0605f81bc8c0b078c0f2837a8be317c430241d381c6074a55fc6530c6b1ac431a4abd87b20f6c2584abb872204bc1e246bd837a06e41c881448d0b06c40b081d08cb71aac30d40eb81d6005407645f38d7a0efc2f9865a8bbf177c34284c895732acc2e74ab78d3a1ae255ac28b15671ae4318c69d0c6118b635a862c9563045c0134aaf8362074a556c44508b91abe35886ae95571944306c6b50c192aa635d86158d061852359c6b50d652a9e35986b50ca10f1e0d780c1072606f20ddc1af026206ea1e2c1af03750d661e3835907892a96198839907892a8e29b83750961) (ReplayFast.packedGroup 6 0x129c15781071052212c46488c1116222ec02c822f170a307427284e9115a07ec46644a7983e159c2b284a7158620a2253c4a70982212c46088b1117608bc07c875e958701945614c238baa1f62610caab0781307e2b388bb0ab6219421688c8983b13b411a8b84843f087c23d46ab830a11943554c1b86820bc25fdc04d17f530660278afa982f016c1f74c1585d6051a609c3d507ae1042608c5070a55303e115818d01093036268854a98170e741e045e588c617944fe41fb85ce07ea2a2c5410a8a138a299c4b70b4205cc23d44b18b8a14cc25840a5814a02742588369037930260b68171004d2fee1758bfa980f093406b8bfc980b0ed425b81730291300e1da81610399300625b8163039d2ffe25b816302912ff61d4855315712a161da816f03990fc61f8840c86b702fc5a242718952128c23d426d84e20d6c136421184220c8253ec38117ed26064c08a85045e29f25fdc4ff04012fe609881b897b70e445ed4bf7849a09ba107c20f06412fd6098845a97e7059c0d54bf18aa60a2a5f7caa70b992fb605d81b897d7175c25f4ab58aa62ad42e84be985da161c5b24be78a3e086a5f2c44d02352f261a98bc897af0eac2cb8bd697c70e2c1a583ce97c301bc10c4bdf8756173a5eec63705b92f6e0978b4497b313f40fe4bd782aa174455481c897ab1914314826a979f2f3c1454bd3869a0f3a5e8c4fd03f52f3e30a8632979b08141434bcb8bb22eb25e4c38d079d2f1e05d8698978b154c2e84bc3870209ba5e0c21515d9151e00486488a87151c2a184e2977f0e7c2e64bbd8946108a5ddc211063518f631e83089773146c10d4b9b87262e6a5dbc44902352ed609782f083e707cc1774bb3888a11e25d8c205060d122e259848b097d2ebe09b82f08c0f0ae410286070c620a225d6c3ad068a0f3a5d5c3ab0b9a2aa40e34ba98aa6173a5d3c44508b12e9609e83c49747165c2e64ba1857219125cfc58d0b992e7627f81fa973702e40de4b99809a07e2501c14b0b1a0c7a4c3c3ad06860f3a4b1c6030c25257e501896300c601844af49639406261c02f89629407015c02c805b14051aae02c8515010a1aac1f74b2596fa0b543204ab180da2ac20bdc06d164a05ea002c085000a021a5cbc50b16cd2c1e0188b06853b01bc14e4b958a1614aa5b2c04903f913e627c8b64972712dc5574b918c860cf25c7c04d09fe0bac0ff4b8b80562e2a5c6c50100a20faa5c5c67b01052e2612d837a96ab00c4042467b86462d5211ec23d0cf52e1e12182e703fd2e16015850501f21a540414b83850a2d42344c68901852e060bf808496ff0b940ff4b7d85aa13dc0f74537882e14da320c64106792dee139837a958f2b1c4494b7996da1a3a149c15d023500f601e84f911260b4c333829303dd2dde28081fe96eb14040fe4b7384ee07f2335cb2908ca17962f2866a96e3019c0cd809896df010c0fc46a5807213b4352424180d2090404c4b6d8c3207ba076c29501d92dae17e8b5296d30e441e24b6789da14aa5b2c03d11252d46285822f04112c4e02c822f16551a7632d869d162a00745a8469d8a2a018c32d8b1304110a7614e869c95472a8c5a54b6189d62d82594c0611651096612c84e28a6b127c04c409f8a6a027c12d46b58d6a26da5b1c36703792d7e27385248d6b1ad45af89b696c319945a5466980be19a25afc06b142610b4567851914352d763478524968300fc5a043af875e0f3a5adc65f16b31a3c2624b5785f2082a5aac69309892d4e275820a96a30be40bc4b4f831628525a6c4e90a552d2e01b868496930d8c1924b47871a0f1259bc3b103992cc6162811a9647116c25484208c97090403486a68a5f192c330452d86920c82262c52f098a14b235ac6b514252bbe3468524958b10640534aa3958a19f235ec68f0cbe224a35ac42b14211ac605880268d5312d455746a7852e1a7628d821c8d1713ac57b40ed80da03b2344c1df15dd1a060d786bc87bf0f441ef46738a162cc231fc0590c7d182611686088c9f17145514249807e0922326c065166d11a61e9846883db018c59141d783ae07b20f7c1d703dd0f761e883dc841b0764106420783b2081a1f7c3d307dd08260ec820883a70edc0e945fd8c9e17f22fdc64f0bf5002634080088c4f1a7431346038d3a180a31bc6a90c6d179e35885e6822b1ac408a46398d6a18e2325c6a70ce5132634584c88c931a2426443618c9a0d82323c64906c1181e32583608bcf191c1b041158c0e0452004c5e700112c560318b1495e7077c57944478b86111a065c1b1019500e61198038814701bc051411b8366046a2bbc5c30aed096e0f1825a843b078410e421b83c2086a0dcc1af03712d160d781be8403077c10041ff83be07fa0fdc1df03f507f60ef81fc8433078410c43eb87aa0faa29bc5c50a6d0b260f282c883f3077c0fc41cf8362073a0eac1b103a907360d881cc95ab01cc56a4acd80ee2b3226ac02709aa0872076c1e101da058410c4b4382b2009a124c2491683042c04c420b8a160764311820a967f13ac59ec66516192cee03481e104820a5410e4b398b4216f259bc249020e026258ec06b159d0fde1eb83f6961b00ec342467f827e0074061461b8a12186c33f8af68cd308b458e461b83b20f4c30d866904160fbc17c846102f10c46188837a87bf00dc1ef427f8aca)) (q (ReplayFast.packedGroup 6 0x1f643fd880b040a0e841398be1019620642cb8adc84e7014c15587d90ff6202c10281b1071e2b345bd827304f222cc517837b0b8e0b8c5194b7b80a6202c1028a2314162bbe1198a2c95bb154c0b88ab30ba12b36029880b07421f64102817115662ea212ac233141507de02982ab0fb203c43c2808103ee2b3412a49578aa6035c4ab4acd857e26440d8838f10562dec5814991871e09042abc1f5196509563ec87fb10162ee462683330aa626420fbc05303621cf43a0838f159a0afc18e825503ee155a566c05305561fec3ec8785191e202a0dac1b510c929de318817094df019c0bc430b8c760c2a051c0a306f5296e0b78bba8443088440d4a0189020652029c2a100a527d6368833b0e1d07c627680d701f6149456e81f0860f18b431c82890b960c1a0b8c55302e10a362d08173063d014e1558053071e0a3460d87ff135b0e0c1cd85d50786164632886b317510a361c1805318ee317465883bd0ca21acc2ea8ba90ff211fc400848d04421ffa13fc5910b2a177c5774221888a30b20f9cbe7159a0864039847c82e3035c146411387320cc41e04053854207cc1a081f304fe0c9c1cf80f118ee0e0c2ea83bd0ca20aac30686b318ea29dc0b88791010225e453784e9189a28dc0ec82290a16288429282e503ea09dc34789f50c9a2dc404c89ad139a2804029806b0066026c52d811307a608820b8c77f0f061dec62c847f040a1ddc3c58a37096e08645f08171039d09fe0f98c77069e16cc193839f0ba632bc32a807d0cae189c30186510c1a1dcc3c88c9301021acc2e9838f196a0dac1b687970f36081423f82390f46079c25b82f504fe0474054818f01f6052c06681ce996b1acc1cf87970f36081423f8cb5096e1e8a65ac6390c5a2abc0a480cd02960c16143835f060907ce65a85d5057e0e7c63b838f07060f0c328860d18ea1dcc3cb81f305de31643c882730f1e0cec0d883b5116a0dea65acc770baa32d452482ab196132d663b82ab04ba32c42b2855f14862904522869789ce14fe282853116be1a3c34b853e996701041764cb199620cec19887d699631e0c197877a995b1dcc3c88cad010225a2657c359195b1dcc198879a99571eb462c87e685e712440b181a8826f162409b82f29953127c2e04ca78ffe08144074c7786a231da652c06500da069a651c383073a327a63bcabb18ed32860b383f308f9327e1e18c9d8ca218346234c778baa31da64dcc3315520712501cc331406071263bcc75073e0e0c1e186510d6631dc2e64c9783ca31ca12ac5c504aa0dea0fbc38f03ee161c1774c93992e324a257c4af01fd320e1c18c8298ef163463b4b4382be2d0a64cc0c11689325e3c780d30f2d275e10289d6992b05645db4c93838e1e3a187c28706be0c3a63ec0e318f90d6e09c835a99231fec40587d917c2323e1998c88991b034c1d381c6991726ec5f08a22991308145114c6b8ca218346354c8780e6087233bc6770a7d32160938139004d31ae3dd8c6b038d320e55583c2990315942114c7f87c6109a1bac41918a10dc61b8836706ea096263ec0e1004d0b0e161857689eb13d42344c7b85de0bc402681fc98f31fb4198877c98ef127c2de4c758b121e82639c2c1004d30fe1f18c3f08b12f3e1fc83a7179d31c60548b44974b0e445d28ac1078a074c57c8659824e009a257c5f10cb1012e257804b084531be52e8a13045228a2636c9b9136e08a44e14c65878a31940de42598c0a09641bd4c6b81aa1eea634c39d07321eea62ec39b18b9319e1ce8c4698cb011c0634c63837a0f140238ae298c308144dc4c5f936e270c11a8229129e31344dc4c5d87321fe262dc3d507ae103262cc0d3038d315e0aa81c898ab035c06a87b298a730842f04c5182922abc03680e885c30e3c1708b7a989f00740bc4b1d882a2c742064c4d80d20862625c3e3083d117e1f1849508bd312609e8b449877124c61d4bf5892a2fd2623c0d5038d3116306865107792dce0248b7298870e445d24c4182aa071261fc4a9083d30f609b845e98770f8c22f421789c6155c10b831c8aaf166c2cf84e28aab15542ab84e28d13014434444a78a16129a052c1af0149303e02c8c0e95f3003457c4c1b8b12306a608c50516bd2ed62748c1097470e445da4005805600120f9c38f03e52e0e02c8b82807700ec449447f874a2e8a0fdc4ff03f511a601d847e80c301842344c3987621aa2560c1af1581074e0d881d2986f0e340dd4b7580a22dd2579c05115e530d61e281bd013a2b4260dc2bf027a306a619c3ab0b9930c621e84ba985f0e041de4c2d827a162422e40b981722f6a615c0bb17f130a60e3896301fd309e0a881c4984b05841da831a85f70bec1434af789d60d7657b830d80621af2185c30d06ba0c2a5a8c05916a1307e2758665162d13e632f84f8983b08b45a94c1580ce045c0cb817897b3090c1784b8787c610525c2c62304112b0e17e820a94af006c52b427d809209f2464c04d119117a602888c8836b01bc0da44f58bd213d20dac1b503620a540724aa3832e026213ec4fd04fa07f225ec4990979232613c8bd89183115c60a48bb853203aa025c4af035e06d406480c30096107a458c493082514be2878229154507fe5c381ff05ca1172260c52f1125129e273822f0a5103be0da81b1183e129c14a806f01dd129e2b38c1f0ab6) (q (ReplayFast.packedGroup 6 0x1c9463b85d50efe1ff46218a4915f22b041e28331056e049c3fc8027057e0d861da8a5a8437086c62c430592a609a662187fe81fb254c62187c700a607cc4a98c430ffe0ea4134824d01a6316430986030c620a2c2a6805318861ffc06983a904d209341c881bd015203f421a856b0a72272a143c5d5102909a63f783830c662aac6554253827a155a10dc61506c107ce143895303e6094c1c88139060a09a41588953072204e402983cf0f521ecc1b583ad18f61eec26582050666086c511426992a60e441e784fb12a60e441d48287049a07cc1b582ef18b2079c30783890c5609a42b8c0a90d3113ee4a98391027207cc1298287060a0ac44a983910fa202041e7836b075a0bc43fc811d029e1784199861100fa063a182c9890efd0a1e029895303e6094c3be87e7072204e43d683a701a632ac30986110c6218ec14382b1074e1f3418287ed057e0bbc46482f0850f014c4a98391027207cc129877d0562014c3f387ad074e32ac308863b0c2618c406989530722255c3e680a901020c1461487ed086a0afc1778b75084e1fc2129cba306d62f8a0f9c953072204e40f985890f8d07ce1588953072204e44b182530a7226440298985139e02a462480d3049a0ea427d81f3057e0eb41fc86130c620a1c101831d047e15c42d0859f103615045a28a5715d507ce069824d07523164309863103e60a1a4e7c0d3049a0ea44e5c38904de18a430681c69323254c1c880531396258c4a983910272014c4c2877d0562255a129c9530722094c0548c4902721f1c4e78963049a254c4c882b101a60ea41fc86130c0618c4145854d0ad610d407f808108761f7a4e7c25300a6254c1c889cb815231243f94305829e081419983049323014c4c2839102722642129c2b100a6254c4c28963072204e402983a91322255c12689cb0f52020462a80fb04a6112a4e5c0d307f2184c301863101fa0a2c21a854d0ad5255e1d487ad0f9a034c655808112ad2646029877d13131ddc12680d30aa62f3a4c2c391025e2f6c5f1836b05622fa24b1c9530722258c0548c490ffd25ee30683ab188d258e15887d112a60e4409c87b307562aec3bf80810f663154623895792c603ea4a9c9530f3a1e5c029879312ab1754603495387161e5c029879312a60ec41dc83ce92a71e5c1d480530f2609343c78c590c2618c42254633873e17541e145f1849a09a22abc487155914d6032809888fb0934225c3a901ae2fc21dcc5d3180d05ce25b817303a90bee30786130bce18c417d421d843a0c7a1c7c98512f608cc4c441f78956116a0fac0d701f907ce65387e2839708a451141718fb21e144e5880a82730ec41e740a387560afc18e823f0b1a052c64d40538542028c02982ad027205c4189834f0ff61f645dc8be1189a11f4040895682e30aac09c820300a60ab43fd80a3072e05c43df899118b105c63ec82030ff60ed44058be717c20864626807301ae07da09cc1cb069e072c02982ad0ff6028c3ec81f3076a202c10283510f0a2b3402983510f3a04e4326817083e70d041dc41cb85560ab402980a308960ed440587fb0fb20814511853500a61f6405183b51016081451183330f0a0e5c0e5819713f20c0456e41cb80a61f6405183b51016081451183330f0a0dac1c780f105da07d406b89b9039607ca225c053055a1fec051839706d603c43df83b901a6316430986150556180c35d87d908961e1404085f10642155c29a89688be316345e2444b80a6112c2f8812f0f3917c624f81ac8897014c03c80fb01522f6c3ce417181460ed402987d90f0a0204405820504ba0b2c22580d7139e05c44ec444b871e0b9464c88148587112c2cc8583058516560698c6088fb0d443c240a38542028a170c49108f908fe15f831a83e305240368aae82730e3c09c80bd1689072604c81b500822d120dfcae5039906d601f80988147028c0df8053069a0d0411f87d90ff603c410c8be100e607343df80d310ce06d41708c5e837f028c1a081be82e30e840b88add0c6616542f881f0837f25544a980a300a60d343fd880b040a03c41a887850102259c0df87bf165e034c4dc41bf837e2dc4033800d001e07240bc4b2f80ca0394006864c959b02044b34955869e028a4a9c0a300a60d343ec495192a2254c119895494ef23f449d82371085087628f806f0439272e040833312d107de0fb8c8b0602272a4fdc06515c926d6199814f02eb27ec4b4817500ce02624c8ca770c2525364a682310456282a4a6c967044a259229ac535045a08ac4b84535945a08dc4b340a3855a028a129c5f10c6507ce0d480650a69072625b8c50837f0734065c065165d028e155805301961efc05181c903e60afc3ce838f035e04bc1768277037d07ce3fd80d30fb2202c626821917c201cc0fb8155103212440f941f7929a26cc11b89b48393014c06587fb0f7e034c1d381f710160afc18e831b0b1a052c0e486150d762f120fbc05305561f643fd820501961efc06980f101d626e2051c7fb0f7e034c3ec838f01e21e1404081f7040606d412982bf132220ac051894e84a71f644058333191507de3c2838f03ee0afc18d85571056253c414837b00da094c0724557871e019c2ab809883ef1f643fd880b19223182065c0530ff607dc06582bf02c20b8e612831f04061634139c3a915b9032e0fb80530556) (ReplayFast.packedGroup 6 0x18ba0f9c2b9065207ca4b8c1530e71258e162831e8cb3196432849618b1a0d1c18e495397ba191a0b9c3b502e518de31b86468c5f15e42ab444b8c5e112a33fc0470cfd1ce61d2859715ae11fa366c079140108766018161043a3092223c2c70b02111a32cc60d00a50fc62c685be878710ec63f435b8462274a1a7cbc10952178a17ac399078104fe020813e85870e8c62042918baa2012110c05116ed07ce1de8abf05b9072e0e58803066a202a0e5c32b065e20120e4c00f002e02620c9c58509c505d60e58a4082e30e0413540fd97b20bd2029c3ab038d0116022834106b60b0c07880fd02ea064c1c88c49008a0d3c0e4805307120e7c2ea86330ca21acc11087350e72272c40681f312f205c42e78569085a25b2110c053071201141a786330cae180c32886b30baa0e7c1c8817508fe088425b81bd0b9e1f940548081158908860298389008a0d3c31986510d6617540ba80fd03a608840408a070e16258a110c17501fa0edc55780f1072201141a781c9036220ac148822086b70b0c0c98c29008a31240298389064e05d40d880fd0da21b343c18c2d07320f043c38651174a1acc25b847f0f150b0e0c98c431852205a0c9cc2918921dcc3ce8c29008a0d3c624805307120c9c07e8175076e0e7c2ea863312e2195c32a86b30c0601f43cd847f0dc21b944c8879f0f4612dc16185cf155e052456280cd01c2052c60480a901fe064c21a848107ca109c1f8854480a701141a08c2900a61fbc3f6839918ee0e0c0ba8045064e2fa41e086510cae0d3c3598603139e0d6c3c941c9876e0f0a0b8c3b70016038c0e68b71129d011607e8171057e05d45dd8c29076e06c40788c49008a0e4432c82a503922f944a9896112d2281c04089638e1e07ca4b0c9f5067607cc3ef465981fa05c415f8175008a2eec6148658808b312407e8171057e05d45dd80f112c21dcc15287910baa0cec040804492c330a43ce404592d21e7c52481b5013201142b28569084d05c607e82a502e1254e36881f30f0d19663a0873d03e620520b8cc49185203f40ba828101e2316432c839102e229242af85690aca291451e8a4314823044346865b085a26ec07182950392288c5a8896882e305d40d880fd076e31246148c59116a19641c8860501e230b42ea880b13f205c40e480e300ce258232cc053185231640ba80fd01e21e7c21d8a3d18be26ec071879d0baa29242b28cad13b20264022842687870724071806703990a3e64e83bc842b2d9402182ec82eb05d41a0865901fa0a9461480fd02ea0ecc15f8053157a258c07e82bf0766310c02983c307122bac1c881af01fa0ecc15f80f10146254c10a8651039218cc4fc882b051d2bae2ea8816957b1e3c1e1897112ae254a4b8c3890ca218cc3ce49578baa1e721e1c7ef17d20e0c1ce83c312a6194232ccc2902ea31dc39e874101fa0ecc15f879d035e0e445d18aeb163105d65d58175064e014c32c87ed101631a46358c2e8cb305d41938bab0cb22af462187c7064e0e8c4ab8971185d2af602987ef0f5a0e0c63483bd12e32af432846598f362eac5f880530cb225c43c746598cb21eb25d5c34d02e925c61d189710c1a19443b9879d066230ba0bac17512c61e3a0bac0fd054a05d232cc3a30fde19643be8be90706314a4dacaab0bc105d60298c29189226d41c48bab072205d4405839f193a18ca0bacc59071203c41d181751492157c2b48a45147a25c406a84290c1a26ec51d865100e20f040e4817097571e6c6248c2918b203f402980d513760a5451181d9136a05d452485651486290429e853b1756328c39f827e98bf03c407a80f7134227644b4417598b203c46168c23029e02040ba4c599962202c3c283330fb13156039829e936b1fb4078877d0f9a273c4da4c4995762fc4614c2a701f92fc663b879c97cb03c4008873d0d9a1814385809906760204417498d845a26324c4c83f0b8e20ea148c3b707220a444c44ac5820210b407d422188fe20742468220931326241bd4a078fbe02043c3435b81fa014c38c871508fe1fd43f8835b17ca30a4604825784ae02d45624a0587320ef24d9c2610b9125860788bf102a625844d9881506b610ec04c8a0700d610ac5024c2d8baa1e12614c391019a31f407d812718e12fc607e8741103220545f2c3b7096e075407180e106b62624013812717c92fa62ea87ee97c312142228bc187c6116a5ddc16f17812626160837303ca0d6c4c48c7c977317cc2e74b7b8baa1d025b2c2ed09f607f2597c5970ba12c6615f85870b06085a575c5c516312b762228485159b0f8c22c4abd8c1a25c2556c16f02d6009a4b8c3a3188d259e4b889670452259252dc00b01d1280e006809893231dcc040879081fb03f44c8834f01e2014c15b49f98f0a02043ec49d9836a00fc00a80c2939f1df404087cc93971e0c04087d693230d3407e435b87220d6a32ccc790fdd0ee61c083c2860b184403e819083e7310c1c881af15762b0457c865916d103f607e8305077207ca146c3b5051926260d78abc84a71624129498589f62d9417641f3860a014c1d480fd0ba617640f987ee92c7310c3e34955980e1fba4a9c3ab0c1a1acc50144fb85da13fc17841f38b22074207ec0fd12a6014c0f984fb12aa255e621881689f7310c3f940fd81fa014c0f98953072206bc07887fb0e42)))) (q (q (ReplayFast.packedGroup 6 0x22d400182f707f631dc28c84a50a02077c1ea85c5095a0de42ba807509ce140c002829b116500162738c770a06239c4a1893100b206345878b850d260a14191887b1626001404388910602217a17bc4e7044622d463b85030006236414d891d0a2e246417b868d0d26196c1918b8310de01b417e8913031a2c4c0028087110a214c180c0f104ee027434442fd8b4e16ac64442f798ee140c587429b8c46144a001c2450446170c1b783730636000c41788d511e6226402c850b053623ec17b88eb0cfa1a4c17e832311da2d5428e81850b4611c447842fd8a16016434686930cb61de41918b1507de054c5aa42f791e6142c2e284ad06f212940ef83d50a0231dc2ba851711da23dc17b868d0ef22ca44788429080a23ba17bc245105e23cc285822305fa23e417b8279161e23d217ec50b16990bde25281df07aa171425683790a0215d44768bfb110200b435585a711e10a6e1228003105e235402c889911e6088c58486210cb60c8c34682ab176a23e45fd8881005a2e0202fc02b09ce224a001c2230006017c14d88df1146016428981830c420c8c17b8b5512090bde46f818305562bcc165863e8537000c02f82230556131434686910d26196c32183230a26225c02b830103060cf45aa82cb15e6235a0f6c0590d35017e1228839105a209c02f869a80070914111800303da20e441688271082142c334851d0cb631dc346867d106107b61eb85c5095a0de425281df03da225c4738057030614742ba8c7709fe235c17b88e483db01640f685030a3a0a6c49c41ed80b20f5c2e285c303be31dc27184e509fe0bf42858059158614ac44d88a903da1a3a17ec8a3120a24dc0c182f7806202142fb81ed8cbe2c5a014c4710b45000e1b9836f06360914111802918ee257c0f68003107220b45b58830800707b400185f483db170c45188ab113a226c63a85a308c20fbc585868a80070bf40c1800303da19a448a40038b86187c31082f70646000c04284610062168c48645f591be225c46c88d7030613ac5834029848a257c11185030052237c416889711b2239c28b88e3109217d419187790d262ca45a688dd0b4e2392424c183000a02144278031005a09dc46b887f17f623945a684290d1a236c3bc840516522372014c503048a257c11180290a2e24e4420829b915619a40c186210cb60c8c3468005010a2d3442f802d128e09dc5fd88908053132c122895f044600a417e882711462274453842f10c60a6c34786930cbe0c8c214889f0212322c44d8051191e32440028849013a09dc20d80c6992306340c388a108a621f2647c05107d6106c2028849114206340024c8b89d60f82644c91f0b8e246a014c2230a062cb432d868d0c420c8c30f864309960a6c15582450446131441c8183067a0214165802904010a6e451829b114d321e2ea8bee990b147423a85a298ff22e403188b298f714642ac4c79832e2b9a63bc5c50b86077c1ea850109c513be27783dc98eb142428588d8898313ac274890a886f13c4260843698e72c445944c71871a2d12635c2e515f92e162858b8498d3259c11a822f1415028e2ea80a28bc312d41d88148860b053c2f0832d060931860248277047607f42658c8698bf02ec2134c578df21bec19486f694ab09dc5ba45158a2a2952629ca0d1446089c4b44bef873e2fbc3194c4f8952116225dc4a109752b7e24e8ade92e30ae44b846598cb20d624e8c1e914250d6e1ad89d095f306bc57c4c498746315a09cc38d027131060928c9497530ea45d44c1b8722306a30dc0630c35181e1d086068d3b01b434e4c2d85ca2da2072c58907ce039422e413786a204da26ac1e109a90a4e091829298530e746134c0d802a002c0614c0b8a42138a545cad508ed2a0600e800f018d29ee64283c48c670e0c31949a589fa152a149c44d05250bbe1c88c9705e20bbc0ef8c8493330e0c60542c183be0784125429385820a4a0bac4cb181904ae0ba8a0c81cb04ac013400d801a002c072498f937628f407a89a092ff25fc4c789a501e625b24c7c0f501ee252a4bfc9c1133203e44a7438f92fe29ec4c78229046a0e3a53dc97f046e08b41c7498f92fa08bc53c497f92fe263c1128231071d263e5458227131d25fe5408a7b045625fa5f8c391035e1814639837a97d302ec0de4bb187422ec2257c4af06b1160600a8c4e828f005c0058146832716040c94289849a0a225f2cb7517a22f8e57e842697bb32746174bd995fa2e645a24951940e254427141cb83961f5c3ea83290fb12eee05e812d1689280e0328a0301cd296e0068a5a9773066c0a44a6f839229ba5d7c0430131277600e801701c9254652b802101c90d6e4a8823706b527464e889dd046a25425d5c01f01cd2e9610c8c4d00e606922c8c591077d2afe0968abe974717cc23f4ba18b122eba39cc1550e712e1e0b3806503550d2e1a5812f17b62f8c1b5898496ef00fc0d24b6587263262597c3c7100d2bae1d28b2e95af0cac64442df896e055a137c37f05bd02ae12780ab04dd2afe05f81b88c9f0dfc1c087ea896312c432745438b3216742a145758a3a15d21bac4a306e92af612683850bcd0b4631585e705a209aa503c01f00320392500c01d002e03a2184c32d061127e61d08ba093b30ae416e49d3873e2ee24e7c3a5165e165c0a98ad69397124c5c3462f823a) (ReplayFast.packedGroup 6 0x2ca4217889b01da21b2086c8c30a122cfa003c0071185017e033804300060da40cb8baf0c2e04340de40078982142401d8c73000e00ec26084810956116402f88b3045a22d202fc5090086000c02f823b02220bfc59e887c8477010c001817a80bf05ec44d40558ad216e2003c03b0a1201a40038043000608ec33540078076130402a80690086000c02f817b1156226c003823b82fa110c04c400788c6001c2f2417b82222dc202fc03b090213042de80558a1200ec001851f15aa0154594864b167605ea02ac509162100ee45f8055081600ec461830100be29dc2b385c70475017e01d88c309d2017c24c805508160c04001836906de210c1e78c2280bf1424295868f0cbe0f8445b4055881600ec46184e90602017c2d5890d00aa0d74420405591f608dc20588408077017c01d892d126e169c49c403b80be00ec2758055098100ee186868f0cbe00ec467805f0b4e234201dc003120624bc5c7803b11110c3628485248603017c46885af07da24b42848903125a13ac00184ab088610441238459125e0bfc180888885ff010c172819f048707240a2405f87da017c17f892d0486104217fc05f0a22102c18c830d05fe20e2186c05f063216d418689370b6e24ec2e3856712650c3628884eb061a149218cc5b5121616dc48785c7021d0c06332846885ff13ac17ec52505d71a3c32f83dc8537171c49d41878d1e304202fc58d00be15a42df405f91860bf402f829b046e102c2b48561030e210a14dc56911fa172c2b088f680bf144433e868f0cbe017c2058c8b105d017e288867d0d1a1de403084eb048a1a3c32f805f0b96234c288867d0d1e197c346877900c213ac122805f08160f4c001856309720a6c33e868f09d6000c41d82eb0b6220fa14dc5110cfa1a343bc868f09d60f4c60b858f0a9e0a6a02fc05f05fe157446542ff8ac2251202fc5d300060da4220840b0baa1f641d785670ac224f445388e3107a318402f885a85fb15a448785cb05ef158448442eb8a6215b414dc7090d0d091603186728487010c48184eb0a2212ac1238459125e1494347868d0cbe1de42348061111222841728c78809b01345bf423b91ea08dc41d41998456144a0c6c90f162e25220c3c5cb1079060e00184ad084209f420f417b914e10bc4314175800612b42f48a550845043e2b38906821315a442140298b861474014405780ae060c5aa40fd8b8a170c1eb8c0a811311cc04440038476000a044c5c30a3e0c642d140559206169c48640038486000a016cb5b162d00162e28c7a8007230c45a8003048a088c002802d105a20c428584eb00aa0004563406d809209dc02dc10515c5015612280551066142c11185c300b61a3432d8089165a210417c8c8480b713ac28582230a4d015612282230d1613ac03186731082142c347868d0cbe196c3bc8209165a0fbc14082f908c2136441e842f104601b452c83df104100b60028223005a2bdc45b402d800a22d4001822303be00b446b80590d3623fc2e1890d005611d428e84e516ae168a016c8b50006088c275802d00b6322c32f868f0a562e5463a805511cd016e27585070a561a3c346865f0cb6144c58b88e4805b13ac111802d0a0e016a016c4ff09d617142e181df005a0f5c271850300b70c34295402d89d600c446c891d172a1a4c1918c0f0b4e244a015c5c5095a0de4252890d11fe0f5c2ba4005916a001408480fd005a00ac22b8186805b001407e85c107da09142b484128057016c111802b11ba21fc33d8b2a805705d402d8c77044600ac0bd802d1112221c33688910a2e10a4446402b82ea31dc028818d005a00ac444810f04ee106c3368ae31122218428b842f1119063602d817a830f0fb42808051048a0fac21d841282eb06340c3888881fb0014084805b0a0222d400182230b8603f40ba819911ca11442c582eb053621fa0cccc770a2e239c281850100a212b42748b4d0ada1a3c350819907d6101446d842b10d20a640368a590ab6108a0ccc4530afe0b5c43f417591c610a420288da81fb001463b800302ea145c23985a704460da41b9819901f900ae015802d108d066663b8503022e066420282f7124a249c21784e910e201b430d42f785ee1a345a6842912810bde32d8b1508560be4214817900da21da0bac0050212016c1f68c770a0622d4001822306d20dcc291817505ee251c5a6868d0ef20fbc230856112520aac159842b15e621ec17881990d390bde28085c308a2162c1758891053700b40c3817b8bf213120bac05b0d3504260028245116a000c4168063021205d42d3869b108105d663b8245107e13a403184050ce620d442084290a2e20f2084c063048a31dc281822306d212941b788370cda210428b883d085e1314411868d00da196c3bc8b1504120fbc17c828108c210a452c817b106a042462881bd0d3a00740d6817503db15a42e0417580a22302002c50107aa091445a85c5095a0de425281df000a20b4419857510820bfc0ba83fb106e16f463b8503048a088c155856515e62fec41d82cb104a2c3c0c58b910d2103f607e82ab15e505d6252850103be0f542e284ad06f215d41fd85be800b31dc111800503da236448b805904f205d42b3841d1222214c07c8b8a83db001445a850107aa17142568379094a077c2ba83fb010e15942df408791c207b453a40058446)) (q (ReplayFast.packedGroup 6 0x23d2016c007005610d40c1823700be23d42d7806314e9001e00388b9005610d40c1802d0216010c02f883a8087010c0878187127a13ac03580030d4e01544704187805610d4122410f87ae17142e181df120e242427e851909c5010e01584350306010c062c05f120d010e282802b09d61494347865f169601ac02183d7086a060c00181df00be0da442c80c5085a21d2085c02d005610d40c180ed80be24ca016c02d118622dc20180ed00d6077c07e84ff00062c842908acf1672000c25284ab047a087a076c4e700aa22ca02dc8e50abe171c47440558a160bf2016c02d000620e441e883109ce016c41c850b105a01dc353402d805a20e4418850501da208402a8b4a81db00ac21a818300da10b441140c5820602740628099004e00ee09083c4805b00b403580430056000c01d84cb080603b44818c110d222b6c085809902fa2b3c23084828217041c216886c81db00b428284e700b70f7402ac65f01d900ee0168043000607f412e8696805b010c2988003120a13c401681fd16e6097402d8856805b13fc20189370056241427880430a9a14e421a8183000612ac22c84ef0cc2198c2e3856b0d061a8c58d825d03f20b2c2bf856d0bb22fbc409402b918600ec01582f7005600ec016805480c3019c5514055800e01542008561107900b6015803b005a001c02ac561123100b6015803b00c2000c01680c90ac22504018805511c62ccc253405596420c5c4a18507183d00de1178059170900b6015803b0ac223dc11b83d7000617142e181df005a13fc5c784e3111a140c59a402d805a2502015c03b00aa0434085850500c200dc0c3865f021e0184273800703be063411b85290d1a196c645890b09fe03f4015819911ad063600188eb11f22c345c78880821f00ec02a810f0af207b2087c03b07fe0432076c4e716b900de03084e716ba20c403084e70a72000c32f83df10422dcc27f803680ab0434085850500c2139c001810f0d1e1a3432f865b019203b402a8831107e0f7c2348821031a209202ac0c90cbe0184273800300aa2e0c46b88e507be11a4427887f031b09dc635405580c2197c064805509ce23940c6828116a1032600185c309fe2e3c064418d921621e41ef807114b2217202ac65f0af201542d685c7031901562bc83ff00a9043e5af8060821b001c45c410b80c2001c001840111fe3044347865f161a22145c7891b0b8e15a448f40ed800612942558521164201dc11e8317159e0ffc23d40618ace231a02bc057114900ee0c1803b00be248a01dc00712222484030825d1202000c01d88db00ee03b4353892481db13ac29f403b80c2240449084eb01da1a3c32f83df007503b62858524819316d407640619202001c488892109d6060c001836906e6077c0308855021a248c1ef865f0d1e032449384ff171e07ec5ce80fd042a236c25388348193240427583df0cbe1a3c1e88579021623bc6088925019208dc11688350c96236a086c5c51349042e48084eb07be197c34785c7125616b449480638a0e1492030c9211202000c0248afd03fa0b2c27f892700c20b94031888680c32484001804903fa13fc493827d1246240427583d103060184064c0c90b8e24ac08585ab1251042e5da856d0a0e1a343e5853b0dfa177a064c4ab08b21f6a031c4eb08d213d432f84c716b90186001804903fa2bf41b4837311de13ec11b8835021e042c086403b84ee2152003c03b000e22f202dc67707bd00ee03082090076001c0c183ed0b8a09fc02d842b00c601b4427822f045a20840d1885080c7000c4348845045e08b413b882310d62bf40858c2d0191016e42b804904ee016c215887280c308240fb803b0006171421582790abe09fc11d8933127621cc46f84f107be0a64031865d0ef2145423085590a2e24e403089fd114624b40ce85b50b8e24da0cec8df06de0dcc479831d045620e4083819d14dd08ee11d81f684ff0a5c28d855884f3001c122c18300bd08ee2848b60841310a446541f783ee241202fc5c500bd068e021864d034610320fbc007120200ec00184a506de10a4215890910da0a7446b822d045e23ac41880430c9a041c5dc88ba82f71de432d8b150b2e145202fc4fd02f500ee01d80070306124c02f417b84f2152a087c27702162c12086c12f01910426214893c80bf000c3ed403b800e0fb420640078006170c01d8481000e230c284805f09fe2e3c0fb858b05960b9c45b84eb15ee19f459a868d0d222204412865b0ef2190c0218b2910fa04244488ad510fe018c10582090a2a0be4140846109b2154c44641098a122ca443e806709020fb41e985c50b861294255858d08c6091423b87070e0621fc2218a35013222340be854f04fe0cf202fc8c30a12001c01d83ed09820434295868d0ef22ca444d890b090212ac22c800306d20dcc208804300be220c0bd810911d5043646184c10076120425584590a12001c1f680030822043402f810f166a223a087c2eb0d590436284848107da129425584790fc2119445482eb1699042617882d70fa5001e01d848107da001c20840ed85ce07dc2c5403793120422003c0030086001c27f8b8f048e07f446180ed09d60434440822d10fe159c3258277111622344238c11006e1af2076c0030076010c003824711861424475810f045a235c088864b04822424608868d0ef2) (q (ReplayFast.packedGroup 6 0x1812015c247047a088c05480f103c2077c12c833f06860adc1d9804b047603e4015856718d229a41338a16805707840ef802b1451012e11180f103c607940ef819f04da10ec0dc825b0db207a402588af06f5012e077804a84db1b7c5fc874284b706e41ca425981e2088c0088019013207840ef823b01f20204365843b18dd091e07882470dd208f412c86c9010207840ef82230022006404c896684b30cfc1a187110e260e741bf828e848f088c07881e1002200640f281df048a314c6128098848b0d2411180f103c2004400c81df01321b24040896680ef077c0f0807703c209061128aee80ef01dc505423d83c2077c095423b83c2077c4b3423185720c22110cc210389005600a800b096a07b406e81ce84370e340de821b078907c655781f10329087e226816d08f5086e2f080471871085e1a881a881db117460c8458811b023432840938baa03b2048c0930122009a107c4eb07fa283a08bc22d09ce1824339820b13ee287c17c8067022e305430d84751421011e04e8047002508265578363037908062688341057e134c265818c83ff15cc227858a83fb0f9405f84208027004c55841fb802629ea0fcc01305dd07de0098bf08327004c0c941f580262ab20f6c0131685076600985428347004c58c41a1802631f20cec01304b106660098370832b004c61a418d8026085a0c3c0130aa9060e0098c08826b004c09a417b802615120bac01315a102160098aca80b3004c27140278026009a017c50b00b213b4118802f02ea2cb40bd8085065a2de45ca417b89da1a520bac50b09da08c43114003800622ba087c4e701f9043627680fc82170ca417a410989da082a07ec28500ba2e1207bcabd0ca503b60e88aab191903960f4826c81bf004c05b86b081932ea455483f8818b037c601408d8d662ea2044c37f066e0f0202bc0571441021e2ec813880ef08b450b40638756086a02ac49d00a9004e574801280bf3114614402d868e083a015c227142500862d3848d02ee0c8200dc589092e30f2009c05f00ee1b0c015870f0da2020400d8013013200843a0802d066a0e0c031839f077a195403e81950902304a03bc0210e820e0c1cf807700be1b44043807d0caa0ef2043c06307ae0f54221840f0d9a103203bc02b00421d0402f89f480570aac38c80210e820acc15286c30e4a00ac5bd81d0805700843a083d907aa194c32b862b0c061d2c01580a9084a159c210402b849a0f641ea8bc30a72107c21a81f4804b093406c8bce804301dc01587310dca0e340d784db099a009400d801309be008415a82a7055a0f341e482b10d86096c38c82010e1e07a4457837b0592261c368809901022592015c0770e62018c26680250036004c01082a7055a0ac426a871904021c3c0f48a0d13c60ce44a686d1034200aa041c63705b501de16582b5005901b61c585d900b5018e3a8811d09260f541ed845a80bf127c015405b87622f4a02bc979044e28da015c05500561d2a02ac5d700a31104261404d87622e4a021c3b717fd00c61cf83c0805b1b0c0228730805710ec62d402994ae03a2003c3130621001625a84be8007001c45e8003000a08840148589005900a60018005005200ac280804d09561174016c43b171900ae0f68029800a101400380290056249a014c00508a200a2015c02b000a000c110836906e615e41788453005100ae003800518ee140c001822105ce230c016892709d2149401680070006001411082e7124e230c63b802b0a3e24a4274856d05961a3c350857e805b1014002402b8b5e000c002822105ce230c2028003000a001c11082cb124e236c49484e90ada10241fd8835122208bc2bf817b0d3d001e00280070812000c002802b18ee145c28e80310bd2042448b402b805600b40218004805700b400380050a02000c2558247005500b621a80290009001e0018005000e00c401685e9122d00b60288435000a05d41fd802d171901460038031000a14041ea80030b8a12b41bc84a503be17a448b883b11ea03f42ba80871265001e21a800507da001a018c005086a05d45c6800314aa08841ea8377095a12ac0ef803100a2124c2098107011a029c07240518062000c0028221086a05d45c68c7700a20da41b98493005a104c5d08ae10b3e16741208a6f116a225446186091165010e0018ae1044100c6002843502ea2e3400182210a020f542e284ad06f212940ef857507f62b84016c0050a02014400184ab03fd00ae026845c805305d45c6400782ea22c45c64005805610d40038079021a00142908077159e123420a4005805a04340038079005600a448288df006213c40ec80591126197433385fb0086020c11588f3019224dc02b893500aa143c00240578abe0a6a02ac873085a24d2002c90509e20f4421a8005126a14c42ef856d127216bc20a400585320012021c007005610d40c180f701f221cc0368856805300b4003804311ae142c1178059094e1a3432d8b2d05f204340038079005610d40c18003082a00a44868597091a1f72021c02d000e322c32f868f094e010c11b88d501922d7c282805b11c5010e0038b5b191500b60158435030603140158435030603b4003803100f200ac21a84150d0a199c32f85fb0d1e061c275802d00862e54470404389d600b4086800703be03f427f893f176a29d42d7808900ae) (ReplayFast.packedGroup 6 0x424536402f868e00ae0788029005600bc12286f2805f1bcc0f081df006e04ac008801f01861bcc0f0801903be253401781b50e262aec19a8710805700a403d8077109a00ac37d804b0da900ae014802b00ee268403d80f107760adc1d986d503be267442684cf0022078c00c84e1003e07dc37b833705aa1b1c4d58bf90b1501de03d802b01e2135c26781e10022078c00c84e103ca077c00f80c3035e01dc45a8a0d00961bec15b83b3033a0c740fb81b70dee279c16c8a470b4a1754524404b835e012a03bc0f100f600ac008801f018600bc37d8077056d039e328863280ef07940f083b300ee0c72017c1af03c200440f281df075a0e345a3831b0c0a018445788b3105600bc461407b805600a407881e1002207940ef801f006e030c0d7807b075a0e345a3831b0c0a01844a688b480f7004400f80c703c200640f281df056e2bb403d8a0d129a2d0461281690876039c35a407b83c2090411e403783c2077c4ce899f044a2682015c02903c2077c015899d133e00dc11489a8806f0d040f080290056267c0ef899d01e2004400c82f90dee07ac1a480990d8e252c03d820b135100ae0788011003e030c1a2802b036e0e4407786f701e607ac1a486f70df603c4008801903be026407a8aff0b6600da07ac6c70df6078417c807b01ea03e40c489e5041627ba07cca2b0416299207ac1df0b6a16dc2ea8b0081e703c4008801903be278c1a480990d8e25940c4870109262852077c01903be03bc07a80f312c903d60ef81e1141608bc50b40ef83c203d40778227145903d60f0801903be31a4079c349049103be078801100320d2404c823a806f17544bc402b81e2004400f80c3068a06bc26b84cf03c2006427081e503be0f1401582b70766067445788b3044e20ac0cf824880570d140d7802b0052135c26781e103c613840f281df0df61bd41d9819d115e22cc2ea863311a6195c2b2855f0c06231c14f88c309e6033401b80fa80570d140788281056d00a6078802b01de00a436a80fd071a0ada01ac39d17b900a60778029015203c407981c1140e00d41b180f501a60d1c4dd40f5837a1b5a01ac0ef01e203cc0e08a07006a00a405483471376263c06980f50e3a1b5c21c810c81eb077c1be8265115e22b430240f381de00d4014802b015203c400c801f01e603a407c81b118a21aa4252860506fa043436b80f501ae26ea086c0a90d321cf40f081e5073e0ef432886b30baa25842e640f98dd61b4c34c8c070baa1bb2079c363076a06f436940ef876600d401580f103c2078c00c81df003e03bc073829f0ab60a9407980d50dcd03be01580ef054a10ec37f40ef8056006426b8c05159e03bc15283b3005200ac05481e103ca1b5438286fb03721754319811d17de19542c6870100fa0c945fc814b0d8e063c0c880f908c6294207ac3470da903ce4db8267138903be15186d5071a03f201ac02b0de60d1c01a40a381a626ea01ac1e10052288c0ef8a0d005600d430c868f172e290201ac03503ae290203bc58d190d00a60148ae90e2900a619380a90022078c01181e503be01dc051802901ea043413388af06f603bc21d8a13084e03e41f1896501e6050420486c5169e278a086c0a90022078c01181e5118e0dec077843b14be109c07c83e312e603cc0a084090d8a27c40c58a6681eb22b413388c481e70044011868081df1b7c3658391071a1cac19b873a80530be4015807701de03cc07880110032026426e84d7099e13840ef801f054a043407a8029136d04360788019003e03a44e140f5815a03c427684c50d1e197c30c83df03de2df401c82cb09ba133c008802309c2152c07a81450b1627ca07ac019003e0f8c07489bc81e700ac03b8327014607840f2831b01e603e418e84d70032156c4ba842907ee25aa079c1e103be03cc07a85671452284c0178a5c81eb159c4b640f3815a078400c802303be159c5148a1314ba13b42858ac71496186c1fe8a5081df077c07a80f3021a14e40778567142504360f081df021a099c5058965142601742038a17183a283a086c1e112e628bc52f805d080e29a460e8a4e814700ac07880a301ea07840ef810d1416284c2b38561142e28640878a1a821b099c07740fd815206f436a40ef83c203bc5178a6914be13b407e856114e103be2b3855b145229740868a6081470ed41d98a07075a07840ef89b71372099c4e282b70ace156c16089c31382271c2978429137a0ff44df4077864e07840f28c2500ee1b4c07780a3047e2bb41d686d701261b72051c02b0daa07840f28c250da6077c05182ed032e092a051c1e106c60e2c05186dc81df01dc19381e103ca309407881df0db2091c12c814b032e096c18e858d04da1b4c0f081e30756071430786150d7617442a68abd0dae03bc14f426d859e0b344f1425b84b2052c1c286d301e20e5c1d981c5140e1b5c30780d3049a179c16789ae84b30e14369832701e207840f281df15da281c36b80d3049a26dc1668062848f00ac03b86d503be0784193824a81df00645d54077864e00ac03b80a9064e07840f28c2502fa02b4078801903be007c17c8b2501de259407980e7136d03be0f081e5037206f40cb8363063501de0548bdb099e13845fc858b03c207940ef8a1d04ce29cc0dc8567037a298c1b180f90636065c4bb402b80ee00aa025c3ad071a))))) (q (q (q (ReplayFast.packedGroup 6 0x26d41de401187522ae2000cae900020acc3858011000200dc083855b0ace015a008c07700ba004400082a909ba135c0f08559012e2a5203bc0110002044403b409780ba004400081e1151e10b44ed810700ed017600880c70002025c08882a909ba135c2ac805c818f004403b80110002077c08389d50452277a04bc01100ef07840ef898100ee2a44113899480ef08d4114898a80bb297c2168a7080af07840ef805c8023015c2b4855f03c2077c008805d98de025c2168c6c80af00dc00085390552137426b8559000204442b5404b87222fa201ec4990985007e1128a9280332a6c5468229150500460008107006d000e25984890095000600f85d9003e0ab4153819909ba135c26781e109c2000c4a880110002006436986db0b2a1b5a00cc199003e000c27084cf09ba0a9c26b895100220e3402e81e103be26e44db819b044a031a008c2ad05620a9c37a86e70de609341c480d30002219443386f90daa0e3430283c9191a05a44dd4003803e0ac40018ae90e15000e0cc801f055a00041d881b105620a9c0f080110032077c00186db0dbe1b5c10288b30c0a0f2c1c5838f14460264195843b15be1cb2001c3b103620784008838d027218142528003116605241138b711055007e00f8ae903321cf402b8715008a0004396873507320ca415c8c2f0ca618ac31a803d00ee1c2c1528abd0e4101de15c83290706077c0f48a21021e0b6c2e3811d01ca02a40dc405795d21cf400f82ab0baa1c2c0f080110032077c02b80990e9a2b4c01e401f95d206640f080110032077c39e801f05561c2c022802f0e5a026419a812b033e16cc3a6845f0e8d007e57485d303321c5400f8c070e41007e57481990e2a0784008801903be0a943858045000200dc396801f0e6a02640f4812b0b5a01da0cdc86510ce18120cccae90d7d065e25a843d097902361cd808d077105e65908a8a801f003c0058178821f0dfc087410d8682043202dc38b00b5007e00f8c56831f0cb44b84061808201820c6c4b7043d03e61b680f882ef0e14168416987420bea0a0c3a5060d04de1d0830e822f0ecc0c6410f873207ca086c3b3034504261c881fa81fb0ea455a40f986ee066207ac2c70aed03ce0988b6481df0e0464f401b826e2dd400d40e986520ae4137401f803e1ca41978726818f0f244dd40c381aa196204bc1e103be28c450d822914d501ee2be857b099101de0f081df143e00bc5058303033627da025c5d7186100f657486e0807310ec625403783c2077c017cc6912ce28b41138a16805703544e64029811a27aa011c597046100861a385bc803f0cac19a8732800303c40f080110032077c00f82f9005200ac01780210af2008c01b81f9018626744cf84f7044626a4262820b0d1e00045b64037805e008c01e8079004215e401580290e2200dc03b871b049a03ec2ff86010c0618b4315865705621ca453e839b0a720ee414585d30a9a1704205856a806f035c152871a804700f40108579005e00ac01480f10022008c0ef801f0596025c03d80c70072012c0748363006e05141f18ba681d307840f285a10639012e0f08011004607942428145006e0d8c18e8473063500e60788011003e077c014802f004201ec061803d0056025c00c8023009605dc1da80ef08160a940d7801903be007c0748c510d6a129416a82d900721812077c0f10022007c0ef8029005e008403d80c30046006401e802b012e012c0bb82a5076a06bc2bc801903be007c0748c51094a18142e081b70ad21ad416a82d913cd012e078802f0042077c0f081e506362bb41da804a80f7267416a89a080ef0a94015405d81ae0354375404b940e012c06a81df005e008407881e103ca2bb4503804b01ae1baa025c9bb05aa26da01ec02f058200aa01cc1b713cd00de008801f078a030a010c02b005e00dc01e83b503c2006401182c1012e0084078803d076600bc01582f900520ed41608097140e088c0f0801103be007c02e8a231416267c5158a2d137200e406389e50876012c51483fd0856289a02ec0f1007a0ecc017802b05f20ed41608a07044601dc20383fd00ba270c52e842b14a5017628584c50d1a196c58a8b2d00ba26fa03bc2f9005600f41da83b301e22ba4503822300ee142c262868d0cb62cb402e8ac9137901de0ef82f9142e270c526805d09f2187410380d30ddd012e077805d00f610342b38077009503be0f081df141628b451284f916b101ee0ef850b165a196c346852916ce083a03bc05d0211012e0f081df141a282c50b89b71432017408b403d806e00bc015802901e2078400881e303ca007c17c831d063600f4061884d10960dec4d081df133a088c00885a7134e0b044d4803913360ba40cb8afa80730b4c01c818b0c8100f601781e50056088c01480f1099e00440f1801909c2007c17c81af0582012c0fb837b0b1601dc0dc80c703c2077c1f180ef00f6288c50589e5007a2892077ca41142e293401e89ee80f7142c1f1807b15922d4a03dca39141e1a944f4407783c206dc22b899f134226a44d1850b15923072025c1e103be22bc45988c309da142c1058ac918fe0ff445b4037803e004401780f1005226ac06188cf03c228cc0ef8a1d148e2334015822303c6079417c82a5006e0ed4536837b0a1606dc35289f2806f078451981df143a088c50389c900ba) (ReplayFast.packedGroup 6 0x114404833707061f241ce828e83230a9c40087c9004a0ab43fa415f86761642029c55300a5053e0668bfc827b2ba43b840e9840202d40ba40898af216f203ec129178101362ed8bac806b16742cc805880032ba4000874e805b0ec425b82170099000657486e3000200b43608bed0e9100b657486e3000200d4378802d090201f436781bb06ca0d8c5fc8c410e922afc05a815702ea081a03ecae9008a1cbc044807d087607d2044cae90dc6000401a86f1168e1cfc19b8387005a12042ab84450a6617542bc873705722a941cc821a80fb2ba401680010dc612040fa8bc107c60d3c2248b1d081a0fd40ab407582ca055a01acae90e92000457486e3006a2fb4360403595d21b8c01a814b0d9d00d657480010dc62d9438b80450e5e00d439f838d038e2d140008ae90dc600b4240843507c62f0420a81e1081900d619b803480032ba400086f10dc604c436783d301121cdc0a780750baa1cfc153872301b2154c0e185ef086501d657486e300ea04f4098812900fa07d2044cae90dc601d40db8131027a04a4074874900fb2ba436786e30176055c06086c10e2e301c04482a50e45000657486e300ea06dc09e872f02621b3c09d8129005a1204000875503c61cdc074807d150a055c3a4407d95d20f4c066813504161c8a000c1b7027601f4000811700e20762074cae90ba617545d6873e81132ba438b872f07a61c3457e808103d22844035896480eb2ba437180750d321cfa03ac39f15d21b8c09e872f023a00b4240874901121bc40af872300ea1d5422285d50a661cdc0e886530c6a077c074407595d21d2437181310d9e04f43978337005a12041e883d307c6064462784170832060c02e807507ea2a5c50485a908ce2a820c8c43b0bc501d657486e3005a120402e807500ce10420afcae90dc604c4367813b025204d41db825702be1d5409e872f03c61cdc0bd81cc82bf12dc06381d48113175457486e302621b3c09e872f0112194430683f90e46311c15486c082af02d405f8026829710ec0d040a597da02ec55f812102bd028625b8c43088a06bc0528557078a116c0dc858506c60da41f381ff0292028406340a5896e1114094813b00fa0294063802707e6076203ec4b7088a06bc0e78aaf0412031c1b78b2680a70934008402d83f200b4574875500fa014c0fd86cf15d20ac415a870d0d820ce40f7405395d21d5403e873f00a61bc425b814b0e5e301439b8331041e1b3a0a5cae9066e0ca4367860b0e6d014e02980e680fb2ba403e86f102961cfc2ea89990ca2014e306805315d203541fc86c105521c8a0a5cae9029607ec367414b968e2ba408e807d0de21d3c09e872f060a1cdc3a483d1090e0d141f18a9880fb2ba425b807d0e7e07cc3a7407d873e087c08e84b715d217541c183c10ca21954359807d0e9e04c436781910296121c5cf8156843f2ba43a784b715d2087c0f9873e843f1114574839f0aae121c12985790a661cbc2ea83830e6e0f0415c821b8ca607d42f386350d5e2d9416e85c904c21c5a10bc0010291083e0b18491025e085a105c553175219c4219402d805a07e657486e2805b00b40fa40f382b6059406f402d805a2ba40798c2b0e9d057e0de836301ba0734104815f03f205d206ec0dd01b6009a079c0f3005907f609881bb157e082a079cae90d82083c378874f15d207f461b80f30e7e1c5c077c39d01dd083e5748abf0e9e04c40dd820b97f20d9405a8c4102ea009c1b18497040f32940e64201876e04d40e641fd95d207ec2ea873e83f72ba461b874e805b2ba401686ce833b07dc1da81cd155e05ac25180df033a05420fbc0dd150907b61c68bca805b2ba4371802d0e9d054602e81b8805b2ba401681510de1078e1d2859702a6078c19682b90c7900b65748c430e5e07d40fb873f0baa063c39b83b5005a1b045f6813b025207b40e68aaf150a05ec0fcc4a3033907b606e81ec805b2ba4621872f03ee1cfc2ea818f0e6e0ed419b839f03ea0f1c38b83d301e230bc5f786510b1a19bc33a846d029607340a480cd0946301c2188723086a0384071802d03fa0f8c24984150392009a0fbcae903ea0f1c38b8699168e2f1c05a86c100ba07dc33c8631071a2ba42ec82b1054e2eb438687230e6e035c0d1c24d034507de57483d308da11ac0a581530b1a2cdc39b806f068a0c820facae90e9107ce1c683b1032507c60bd8c1483df011439741518756054461340058bae00120e3c3ab038d07b606d805d17d9071e06a81c683d714e42b541e5857e0a320e3c3d3156e071a0f1c3d30b2e11ba0a8c6110bda05420f0c449016a02fc0358026812f106404b41df8af22b720a8c3d302a211b20ecc4b71765075e09a81d4838b2a6c4cb822b1525068e1d08bcc83430f8c24a813117ea2c8c22480b5012210520cfc43b0829067606f8b63014d066e09080de833305ec0a44103872606f2002c49d0009011e08181b480030004023401580020052048c001012106560008200832700040f841878002086a06fc00101bd004e00080128213000408441838002064a0bdc00103e905d600081ec82d300040ec410d8002043209ac0010341045e00081948223000408b410f8002061a063c0010305025e000813480ef00040bd405d800205d202cc00100b1009e000802680af00e42548bc0804b154c01240378746)) (q (ReplayFast.packedGroup 6 0x4bc0748c7106d60ac44c24095857e0e440978bdb01e6025206dcae7023206fa057c1f1015727ec59b406f80de2a1200cc0ab16de0062016cb47005a06f2041c3b5057e300c19f8161043a07dc06d405f865e053a027c59b088d00ce1aa82b680631e0c2cb878a80530e7402f401185720e1432980110c6a2762009c2b90742020a008c6510ca6191435789b280030ad415782b30552000440287d505221fac3f487f7049a004400981c102461e040fd80288027000414882af0fd60aa410f4011855e000415487f70fd20a4440282b3039600a2000c031043610fc00082af05661fbc15487fb0fb207a40198011002600c440b82a900621fec15987d9101608140e5821b087e0abc3f781e9006600440fc8001009e1e141ab818f14f220645f384b7088a121c0bc847a809f02943ce4033855e00c43f782b305521fec12683850002086c21f804f015e004e01980130f3902be1d487d903960784405404f855e00c43f782b30fb207a415487fb049a0e14000853904d618a40278817022e1e72027c7d90396202c102804e80630aa415982af070600c43e685d5044a1f9a018c5d500020aa415980310fa203dc3f181170f2100c61c18335006219443598ba9015d02ee1da8198815f0aa41c183350062194c31a81e90ffe02bc3fc81170f2d02be15c814f02562762009c3b50025013e15c8140802702ec08b8c5f17da2ef457c804f0292004c55740338c16300c0828bbc8023156c2b28bd10aa62a22000c2af0552082c15482b3055e00043e687d10baa00443d44001866a0aa415783830baa00c432886b3042e0cd42ea8383006219443598ba9066a0e7c2ea82a9055e0e0c01886530ca21acc10d843f056603c438f87b318662f7c28680010a7207e43598bdf066a0aa410d843f056607d432c40018d5e18d4315833502ee05c407285c904a2093c01980010bfa02ba095c2db0c5e200207bc7d90736072c0f780f70255086e15987df05520ad4157821b04421fac3f787e7070e089619a80288443201c15a82a9102a0cd41c280310ca21acc5d487fc843f1fdc00887b684370ad4143421797521f9a10ac3651691083e1b2811a84171fbc3fd80250f7d03965fb80e50fed081e0f487f0830b27b44f0818512b107ce0fd81f30fb107960f287ac83ff1eb40f287b683f70ce419d8804812b069404a8214814f2acc05341f995e62f8a0fac1f50fa104961628125176d07d621689d083e70cdc3ea41ef8faa0ae43eb41e583d21ea20f1c331029d078615c86070c8e172c31d8bb0826707a43eb412382661eda06dc0db012a048c0d241dd876a08720a7c39f174504ce0a78c028247048c099802683b7076c0ee8644802309342a98010824f0e445b4812701be06f20efcae90f0d07662f98bbe833b0e2c5d6411783ee067406d811702a201741b280b701be05ec5db41d7840a282a0d7c153035d05c61bf81e902e20d7c16d4021892600820eac6510c1a319a053c3a1040a0a22008c0d90021021604280a680470e94011404780ca011a0cac3b3032907161ce82208047054c011412b870227aa076c0ed0291007e095801f045a095200fca17044a28b200cc019003e08b41198a7e815707140558993045e2a320e8c0d701f9007e00f8a86831728fc4ac8969031625ba0a2c1b30bd500364ee800d0289029e01380b3014d073e2c385c0806b121c16f84870b3a00d20e3c34103c9028624680a08307106402e40ab815607120b3c417084905761db81d6806b11140c1803507d21162085c37f021504f60b3815c816702cc09e416d896e0edc557814902da04d20e1c48f194105760ae8026831b057409081a88123123c013809117e50276059810280e312440678c0102c60b840c68071004e02740814119802e002c0a240978082090a00ec01d02322e22004c0090c4100e61e1803900ae303404b413d817a009a03ec44900f903a62ec8bc881cf0c2c35b406d840a09ca031cae9027a018c036807b0f9101b6073806d103e1e8c0dd8bf906ca310440e8abf01d106de10084a102422cc2073c063135a2002067c393177503060ab8698810f0d4c043406380c60a9c40c4063903201b409e83530bb201144008809070e03043e482ad0fea09343d1804510120e344c388110572018a060c1390f4502ae11b898c80f725ec0734001800201ea054c0010d0d00260008008807b10f401e406d95d201b203cc54901822ef2036c13d00da1e2c0db88190baa011440483370706207c15087f506b2207432886530cae1acc301839f13a617342a785510b1a01e421a80ab0a720f0c05480cf158902ae35789b10af2124c2dc8565187d01e60228809066e0e0c3a980790a7a02ac067c081054a1f92055c00106b2195c3018651095e2b1406780d1015a098c322856f0576151a03cc001008a202419b83590ca61abc315881d103e0e0c3a989b1015605dc2bd857d0c92070c03c819f87c6124c0cf41c380020d7c19b83590cae180c3298635095e2b1406880ad04be002408f82da836f01b440c85d5100204f41c1878b0736011440483370b2105de3578177136106be1d08230832304d412b406d854e064440087a30f1604f415687f507121fd4126838d075201b42ec82b1101204e45d687e5064e204404081e90572081411c86450c4906860718116832304f40c888190f16) (q (ReplayFast.packedGroup 6 0x61c00785d300b6030c3fc405b801e174c15681ed056a018c0c38c070fda063c3f58c4301e9003e15a8063007607b40498581055a003c1538b470d3202bc1c68c6500b6067c06d409d8efe301c3be4093966e033415682a703da0ad4031803b030e0274049877f0062056c3be409d813a0e3459b82b5055a318c15381ed00c600ec0c387f90fda301c2e9805b0255024e05585d3019e0ad4031809d055a061c0c780f51886024a07acc070fe5033e15a8063054e061c061c18f04d21fda055c2b500c6054c04e8b37054e1a6405580cd168e0ab40c3813905620c9c05987d101020d343e887e717321fdc0f4895c8167165c2a980fd06be273a04ecb37019a0ab415381ed056a018c0c387690ec21d94126859701f9003e0f682b500c600ec1c6800f1582318c59b408f855a0f1c3ce40858ff608144054071957600ca002cabb000901b624b814680d300cc01d80630eda01a43b740338076018c248806700d20214019406982622f82019c033102d019e01d8063092202140198814808700ec0368062806700ec0318491010a00ec031849100ce01a46008bff008628041b1803300ce00ec031806900db2ffc1b18c63180101a6033803b00c612440348131088a2f0403640698f8e0e7c2ea806880db20543e185d501de1fc2034cc670c1a19441dc87f280cf0ab4002c2a1072606ec01d806300d216342d08071000a2ffc1cb8067064e0d543b7806d0baa023a036c7fb101601b43ec40678076018c03485a100e200140b48bff072e30042c6839309220bcc5c38ad90556072c5c78ca90ba6019c047c38303b101c601d8063092201c4042c4b317d501c601d806300d2168406783c7072606ec248809d00e20c9c061876e80e300ec031813d01d606340d58027011e31340e5876f010a02ca034c03b00c601c4075803b00c6033c04e813d092209c41c983c5038601a2061c085102d02ce3fd87bf10161f6406989d6810b17541ac81d50f8501a60968121010901563fd80c90f7d00ee55d80550075014e2cd80f480a3126c02840118732004201dc02b00a60a9c40285d500a600ac01d8767016601a440140b3821a0a9c3db807b100900ee01d880680d30e643db8c830585014e01582a700a617540348053070e00ac059803b018604243dd40c38056014c03480c305420e1c08280ef0fd9030e034805300561da415c83290eda00ec39c875c80d3014c2ea802b021a014c0978069018601f43e340c3854a03bc15087cd066a030a034c02b025e0a94029839f070e1d7c19a83bf0ede194424b86b300d22efa097c02b021a014c088c76d01cb01ec3e14011870e00441df408786aa1702029c81500fa205a015cae90056014c3fb80450ec9014e01580530222021c072876710061edc0698c490c2618c415682b10fd6068c3ea4111957600ac3b388050baa2cbc049cc070fd5014e0f6802b012604442c68abb100a0e6c02940938056024c60d80450edd024e3b387b701262012029c76701ae154c2e886b90c622bd459787ea805700ac002805300561ff40fe87fe80a70574029812f02aa17540858c070fd90576029812f078e1754059c10b1019014e097802b18060334059815d03fa175402987f282230d246018161076a04420aec02b01660d246018161076a0554631836505c502ce6018a010692058408180b300ca127c0d54155825e0e1c01585d502aa04243b441558baa300c06680530ec22b4c3b7412f8056021c3b5812f1016165c03387ef026f09340e8412f8056021c1da816118060d2406680670fde093407e858d022304bc18f806f06ca2b940de407592aa019e1e3881480572ba409b85d500ea125c098802b026e1f0c08587bb069204440338bf880eb1f1c015cae9005604dc03d8764805700ac09b8ae900e9019e0d681a900ce055a03ac093092e04c41c385d517f204243b4876d069201d2015c13702aa05742eb80eb0baa00aa0aec7ff026e024c0aac1370baa03243b140698b1a01a209bcae9026d01a65fc81bb026204440ab8165034e01a410a413782aa0e3461b85d9175a1f1c3b787ff101e034c09b415582aa2fe440b41558f7e1fec3b580d3026e202c1a48815102e04c424b8075822201d40d44137874e0e1c0aa82b90b2e31245eb860f0c2618442f386310c760a0c09b413382661fb20adc24d01f905661b181488283038412b4135810225f2063c15d026a095c063412f82c214b2095c07d01b70ec41c68699168e2b0406d4125824a1d6a072c2ad01c9048e194812280fb10ec0cf83e3092601f4206806b02ae178c0c1834e824b035c3d8412386fe281207bcafd173206e2073c1e9049a0e8415c832b17aa171c4a940c58b2e039a05ccc4301ed025605c8094805b0e340164083818a020a00ec1b3003904460ad8124820b0ca4082410f811a0aa43d8403582c606c422284b7006a150420b84b08073125401c410d82c20d24086812d16ee06e201dcabf007605640c8817480770edc1008149024200ec250820e806706f40ab8033170d04363058161036d042e23f8aa702150426194814e81cf039c23f4095867e0252082c155038903e608782bf06820654088807701f214da07bcaf9021103ce0ca85870b06043407c8077021e14da06fc49315990266034809881170a4c0978bdb016202dc06f813d01160692072c38b06a2) (ReplayFast.packedGroup 6 0xad415882a7055a006c01282cb001a00a400e8039002601043c780d3009900a600680250596006c15682b1056a00ac014803988762f92014c2b1055a0104012800d002600a416582a70bb20d4c01d803901ce2c0a01dcc4d043201cc5d2806d035500e60eb87ec80570104015803b00c500b629c803880530ac40068791186e1f8a009c2b10026003401483ad01d21e42014c04105620ab4012802903ca0e9c00987cd049a0b2c0f78abd089500a615880130382024a00ec3b1001e0ab415382b1056a00a2009c1e7004a010415682a70562004c1d683c902662c0c6268ad680270ab401281e9001a03a4055400d805a2d1c156802d071a0094165801b05622f640078041054e0ad408e801d0ef61df43bb80d3002601f404b800d06b5004e0f48041049a0e1c1938013068a1e0a00ec2b5005a003c01282cb054e017c00681190562025c156838d00362f64020807100a60f341e486990182036421d80d310ce00740a28541013e15aa038c02505620ce43f140538146014a02fc02d00fa006a029c7a903fe04d2016c2b1005a1e42028c67f0786050a016c02d004a07a415680aa805b0094165801b055a0a9c15882b5005a2f944c88965039204fc3d08be101961ad2016c43b0035009615a8109005a010415887d50f02020406e879901a632343098603004900b615a802d008200ac031801b00772afc34c80b5168e04841a98090805b0ad408287988053300c016837514b62bc42b48c80804b15c407d401b856a0a9c028800f01d600a406b803b03be0ab415880250102006c34c40258f9600943d2405195d21e7a01dc2ad00a21fc4022880705621f7c0f48029054e0ad406b803b001e0e345ec804d81d626da01dc0510f3d00a615682a705620ad402087cf0bba1e5400786990f5e03ac06a802901e600ec2458062805305f4040801b960a253a001c0030f7a0ac4014400380521f1c00d87750bae0e0c3e0843d00061f141cf85d50c66078c64386510ca61ee42c686b30d5e0d1c2dd85cf0af215340f589b080370eec00d875b00e21e32014c7c10f8e175c01487bd00361d6c3e3878d00e21dd43d386330ca21acc2ea839f010210f41c180030f8a078c3dc85cf009a30c403c85530f561ec402987b517ca07a44c18a030d69013624c87c680531f043d387c7087a2b7c3ba80030f8a00a43dc833300360a9c3d88125016500a63e3804d0f19006e00d82af0f55006e15a87bd0baa043a000c2b3056a00a408f8001055e006c02f8c4300fe0aa40e380cf18b202e404187d90fde1fec4058ba90aa6029a041c2a9077e19443598ba90f2d01fe0008c430f1e0004621811f055203243cb405f8036205c3f1878901720e7c19d83bf0ca21acc1548ba90ffd006e1a8801b01161e82014c11f00020abc15a82a900be00a403f879d0706020c06787730f2e057c3c8407f80fe006c3d0407f86821dcc03f8790805300041578c43012a045440b87e30f1202e419d802880bf0ad408f8001055e02e40428c4300be205a042c2af056a02e408f8001010a023400d805f901e1f8c02f881e811b023404240c597521fe2046c0c5023e0abc15487f9011a1fb2062c11f055e0ad405c8c59029e1e8a042c2a9056a047c00082af0fb2202c40b8819010a006c62c878502a60312014c8170f8e00a440f411f856a00042ea88171886255a08ac1f7024d0436633878e804f0ed4013401582420052033c0f100cd03e61dd806880570a04015407181e201c2019c0f1006500e60a5803881b7036c08640f383be00f62ee803c80a703cc1a085d70976073c02980f8821b1e0c19487808213011407ec7590ede01f43b640d98f5a0e2412682cb01b21eec15881ff0ae217c44fc862881b31eb406c819d0ba6010415a8c070eb9036615880410f5a1edc0ff8385071a15c42f886290d662eb414085d301b1039e3c8879903d20e145b78281189a03f43cd80e714fd041e1c183bc800b2e6c0024105808a1d6207ac14d0576047c08a40d997521eca03fc0f50f321e743c7807f067601143ac810713761d6415480d90f2d01fe07a8799008a1d643ce833b044625a403f8b03020a2dd451c81091192290c21b8443147904263ce83830f1e0cec01487a3091a062a082c045055e1d6207ac78f01ea1e744ab833b073a0f04328860d0596319c000875881fb1e6c102879681730e0c1c487ee806f01143b587690eae0cc41c180b9006e1d7205cc0450ed21dac1cc875706620e0c2ea814f077e018c32884b70d662ea43b281d30eda02e43ac40f586fe1e7206ec7b7001e1e6206dc331066e200a067c39f07521fea061c185018605fc0c489fe818725bc0c0895a815f0e7c0ec404d871a0132013c17b12c6009a00ac015096a066c09680dd041102ae574879280a317740284041854e0102049c791001e1ea202dc2991489010615a82b10bb20ab43cb838d00820d2c3cb838d0bb201044c387f9055a1f9c15887d10fee07a4195838d17b20d4c50640418f2e003c3d98765055a1f9c1c682b10fa21dfc04080450fee2f640f48965008214d406a89b6805b261c1a1836503b9003e016800e8083010401f8c70801f061c15a8063007607b415382ad001e1dfc3ab8031026e1df2007c2a703da0ad40318187001e1da43b285970aa62bac35b876f0c76310c0d78766801f0a9c15a806303da)))) (q (q (ReplayFast.packedGroup 5 0x72404b81b902ae0adc0358016801700141e3800f000e00540058784802f28f451d842b137610a402d4015801e02940344007832e00160078007002e001425a8043002a06e41e280b7016205d40ac4017800e003c0148034800f2ba40158ae9001e006c078801703be07cc00383570fbe02044b48b05007e026413b801e800f077c00781f3003603c400b8007007225a404087de8073011c54281b4800f0ed400d80f1002e077c01887df001e03c401c800715fa2a0415b8201062a00ba01cc7df010202f40248965040e201a018c047007e2dc40e6401b8002006a00bcae90206003c00080fd056e0edc0048017003b07340dc806112fd005e07080e302a2206a005c00f01fa00741cf85d503be1df41c0877b0f020cd41df87890ca20adc35983b70282173c5df854d0016064c1e281a1096e017454280308017077c0a0836506ce002c02e8151017e055c0b68bb702d600c2005c3b7002e002c0718c55040100b62ea880a80032ba4000402180261e744d68797007600843cc802b80020422010c00100261e7407e89570072004c4ab802b0f36004c3ce82cb04ba18cc64386530f3e163435787a1005a00842bc89b10a72124c028805680430ed4020819f1876008403040418292128406f402d80261e743d0802b0f36321c2c68349092e0224009879d0c66194c35787a10f3e097401689b0807303bc3c7402b805600d600080fc8057004c4ab80130f3a01143cc81230ca2183408680450f32004c3ce8329002215e43d0879f0f3200ac01c87970f460edc25b8035090e1114076403980261e744ab810a8057004c4ab8c068033036c01287848013004c2208443021210ec0158039102a01041508569050203f401981df03e610d408880090cae17541ac40098212077c0f980fd0c06189c3ef808101fe0404066809b00320d5c17c817300c61fc40568745100e07a40688633190e08e43298593041a03d40044019809a020440381e90baa08e41018018809b193c2ea87f309260fc40574041888210ec40a803d935a1ff201dc2a10155001e040882b105209dc13d8275000e00ba01cc44108761e7a015c43b08821e7c22084430212110421d82b1102a175415583830886110407e843b056200a40ef856904460e7c31986510ca618d44038337005620341a38a9b098a076c2b085670d1e2a7c54e850509ce14c4054857b057a0b742f382610fe100ae21d8441088603f415582b10052077c19b856903c6018c246802b0af216e42c680ae805700443f84029808a019a012c0db10160cb4402401d808a00ca009c2b50026006e57480fc8027003401e801a801b003400d82b50056) (ReplayFast.packedGroup 4 0x4600680130eee001c3c181df01e21e1400185d5002a1df401b878100320044085857900c600842ab84b7025204ec063809c802b004c3bb80150ee5004e00985d5001a1e12009c01319461e1200dc17d004a0cdc00387b6801700b406240078026002c00d80070079006e00d801d80fa0082005c021102a000415287fb019e002c2e9801c8017000415287fb0036045c00f858d001618c435c8bc4803f00041a3804f0b7616fc2c2845108aa009c1b282c5168a02fc0ab80b502de007a013c001076a0d8418e831f042605ac02c807702ae059a00fc211004d007600d811701fa003c03a401b806a03c40068002802f0a943fb400b80020a943fd80fd011e002a001c003102d002e23e87ee8007000c0108001135a0a943ff400780420a94000400580660082001c817000601ec07e4001800a001c000804b02110006000800a802b003c3c282a1135a1dfa005c009001600140038015002e003c1ab83b50036272c57c801d03720f1405f836502f602ec06184a10b5e046c192806f02ad00760028007002a005c0078357076a006c4e580fd003a07344bf80bf15cd00760028007002a005c0078357076a006c4e583c701ee0adc14a802f0fc5006e00380fd006206e400e8065163d005e00283c701ee003c0038015001607cc03e87e31606)) (q (ReplayFast.packedGroup 3 0x26b415287b2800f03c4002804501f2001c00580131005002e0788005008a03e400780f1000a011407c801100f6006c00a85d3000e0e0c1cf83c10ca21acc152800a800b011400280150ba60a9402a4005800a001c00f4015802a00640038045003a007e405800f1009007600a8019054a001c62e8011008a009408386510d66002c0078013808a004c3cc4019802e039440a401781e20074001401581e2000c24b80870b120012009c805070600040088291022619443598ba9002d003e010800f0026194400a81231029005600a8020802718e401080110046004a00ac0f1001e01f4001401381e2003c00180a100c5) (q (ReplayFast.packedGroup 1 0x2002c4990001000e2eb8001806a00340008017102900060028021000201ec00380f1000601f43e14005800a0082003c07b0f1d0016002807b000e) (ReplayFast.packedGroup 0 0xc00480050986))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19226 : (runProg 6 (evenMask 217) (s19226,get4 s19226 0) p19226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h63 h80 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s19226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5572 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z7306 u16 16) u80 80),Z934,Z934⟩,(R u100 Z1851 100),Z3393⟩,⟨⟨Z158,Z6192,Z158,Z158⟩,⟨Z1148,(R Z7516 u116 116),Z1148,Z1148⟩,Z2242,Z3756⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6540,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1370,(R u113 Z2558 113),(R Z4286 u42 42)⟩,⟨⟨Z569,Z6801,Z569,Z569⟩,(R u29 Z1502 29),(R u124 Z2975 124),(R Z4986 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5956,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R Z7410 u16 16) u80 80),Z988,Z988⟩,(R Z1972 u110 110),Z3505⟩,⟨⟨(R u65 Z227 65),Z6268,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z7739,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,(R u109 Z2318 109),Z3843⟩,⟨⟨Z486,(R Z6608 u116 116),Z486,Z486⟩,Z1410,(R u113 Z2617 113),(R Z4402 u48 48)⟩,⟨⟨Z606,(R (R Z6935 u16 16) u80 80),Z606,Z606⟩,(R u29 Z1564 29),(R u124 Z3035 124),(R (R (R Z5173 u14 14) u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u120 (R u100 Z2073 100) 120),Z3582⟩,⟨⟨Z293,(R (R (R Z6326 u16 16) u80 80) u116 116),Z293,Z293⟩,(R u93 Z1286 93),(R (R Z2485 u80 80) u110 110),(R Z4031 u48 48)⟩,⟨⟨Z507,Z6692,Z507,Z507⟩,(R u124 Z1443 124),(R u120 Z2763 120),(R Z4536 u48 48)⟩,⟨⟨Z724,(R (R Z7074 u16 16) u80 80),Z724,Z724⟩,(R Z1629 u16 16),(R u124 (R Z3104 u116 116) 124),(R (R Z5278 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6104,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,(R (R Z7464 u16 16) u80 80),Z1102,Z1102⟩,Z2189,Z3635⟩,⟨⟨Z340,Z6432,Z340,Z340⟩,Z1335,(R u113 Z2519 113),(R (R Z4170 u14 14) u48 48)⟩,⟨⟨Z544,Z6768,Z544,Z544⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u120 (R u88 Z2876 88) 120),(R Z4808 u48 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7173 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1736 u36 36) u42 42),Z3319,(R Z5397 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5638 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z7353,Z959,Z959⟩,(R u100 Z1859 100),Z3427⟩,⟨⟨(R Z167 u36 36),Z6208,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1170 u24 24),Z7563,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u124 Z2274 124),Z3773⟩,⟨⟨(R u88 Z389 88),Z6556,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1383,(R u49 Z2578 49),(R Z4293 u48 48)⟩,⟨⟨Z580,(R Z6812 u116 116),Z580,Z580⟩,(R u62 (R u29 Z1509 29) 62),(R u124 Z2988 124),(R (R Z5037 u42 42) u48 48)⟩⟩,⟨⟨⟨Z35,(R (R Z5970 u16 16) u80 80),Z35,Z35⟩,⟨Z993,(R (R Z7415 u16 16) u80 80),Z993,Z993⟩,(R u39 Z1983 39),Z3527⟩,⟨⟨Z247,Z6284,Z247,Z247⟩,(R u120 (R u88 Z1237 88) 120),(R u109 Z2322 109),Z3861⟩,⟨⟨Z492,Z6624,Z492,Z492⟩,Z1414,(R (R Z2651 u36 36) u56 56),Z4426⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6940 u16 16) u80 80) u116 116),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u63 (R u29 Z1568 29) 63),(R u124 Z3082 124),(R Z5203 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6040,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1032 88),(R (R Z7443 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u109 Z2116 109),Z3593⟩,⟨⟨Z297,(R (R Z6334 u16 16) u80 80),Z297,Z297⟩,Z1304,(R u49 Z2505 49),Z4062⟩,⟨⟨Z511,Z6708,Z511,Z511⟩,(R u124 Z1449 124),(R u120 Z2776 120),(R (R Z4603 u38 38) u48 48)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z7079 u16 16) u80 80),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,(R u88 Z1637 88),(R u62 (R Z3180 u61 61) 62),(R Z5298 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6120,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z7474 u16 16) u80 80) u116 116),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2209,Z3642⟩,⟨⟨(R Z349 u103 103),Z6448,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1352,(R u49 Z2524 49),Z4194⟩,⟨⟨Z548,(R (R Z6782 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1488 93),(R u120 (R u88 Z2886 88) 120),(R Z4844 u48 48)⟩,⟨⟨Z894,(R (R Z7192 u16 16) u80 80),Z894,Z894⟩,Z1755,Z3326,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5693 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R Z7402 u16 16) u80 80),Z970,Z970⟩,(R (R u100 Z1868 100) u116 116),Z3463⟩,⟨⟨(R u100 Z176 100),Z6228,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u88 Z1177 88),(R Z7618 u116 116),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u124 Z2278 124),Z3797⟩,⟨⟨(R u88 Z398 88),Z6572,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1388,(R u49 Z2589 49),Z4318⟩,⟨⟨(R Z588 u16 16),Z6835,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1532 93),(R u63 Z3012 63),(R (R Z5083 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R (R Z7419 u16 16) u80 80),Z1003,Z1003⟩,(R (R u39 (R Z1999 u37 37) 39) u47 47),Z3540⟩,⟨⟨Z275,(R (R Z6298 u16 16) u80 80),Z275,Z275⟩,(R u120 (R u88 Z1245 88) 120),(R (R u109 Z2328 109) u110 110),Z3875⟩,⟨⟨Z498,Z6648,Z498,Z498⟩,Z1419,(R u49 Z2682 49),(R Z4452 u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1582 93),(R u124 Z3090 124),(R Z5228 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6060,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),(R (R Z7453 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2176,Z3614⟩,⟨⟨(R u39 Z307 39),(R (R Z6344 u16 16) u80 80),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1316,(R u113 Z2511 113),(R Z4104 u48 48)⟩,⟨⟨Z519,Z6734,Z519,Z519⟩,(R u124 Z1455 124),(R u63 (R u39 Z2804 39) 63),(R (R Z4656 u42 42) u48 48)⟩,⟨⟨(R Z773 u80 80),Z7084,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z5335 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R (R Z7479 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2223,Z3684⟩,⟨⟨Z353,Z6508,Z353,Z353⟩,Z1356,(R u49 Z2528 49),(R Z4235 u48 48)⟩,⟨⟨Z556,(R (R (R Z6787 u16 16) u80 80) u116 116),Z556,Z556⟩,(R u93 Z1493 93),(R u113 Z2921 113),(R Z4889 u48 48)⟩,⟨⟨Z908,(R (R Z7197 u16 16) u80 80),Z908,Z908⟩,(R u100 Z1799 100),Z3337,(R (R Z5476 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5738 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,(R (R Z7406 u16 16) u80 80),Z983,Z983⟩,(R u109 Z1906 109),Z3496⟩,⟨⟨Z188,Z6252,Z188,Z188⟩,⟨(R u88 Z1184 88),Z7690,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u124 (R u100 Z2285 100) 124),Z3813⟩,⟨⟨(R u65 Z440 65),Z6588,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1406,(R u113 Z2613 113),(R Z4352 u48 48)⟩,⟨⟨Z595,(R (R Z6886 u16 16) u80 80),Z595,Z595⟩,(R u29 Z1554 29),(R u124 Z3028 124),(R (R Z5122 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6008 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1010 u24 24),(R (R Z7434 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u100 Z2067 100),Z3572⟩,⟨⟨Z287,(R (R Z6316 u16 16) u80 80),Z287,Z287⟩,(R u29 Z1255 29),Z2478,Z3884⟩,⟨⟨Z502,(R Z6668 u116 116),Z502,Z502⟩,Z1427,Z2734,(R Z4496 u48 48)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z7069 u16 16) u80 80),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R Z1604 u127 127),(R u124 (R Z3099 u116 116) 124),(R Z5251 u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2183 u110 110),Z3618⟩,⟨⟨(R u39 Z320 39),Z6416,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1327,(R u113 Z2515 113),(R Z4138 u14 14)⟩,⟨⟨Z539,(R (R Z6749 u16 16) u80 80),Z539,Z539⟩,(R u29 Z1468 29),(R (R Z2839 u103 103) u127 127),(R (R Z4763 u14 14) u48 48)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7101 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 (R u120 Z3308 120) 124),(R Z5368 u48 48)⟩⟩,⟨⟨⟨Z141,Z6160,Z141,Z141⟩,⟨(R u88 Z1134 88),Z7490,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2237,Z3721⟩,⟨⟨Z366,Z6524,Z366,Z366⟩,Z1360,(R u49 Z2532 49),Z4266⟩,⟨⟨Z562,(R (R Z6792 u16 16) u80 80),Z562,Z562⟩,(R u93 Z1498 93),Z2946,Z4938⟩,⟨⟨Z930,(R (R Z7294 u16 16) u80 80),Z930,Z930⟩,(R u100 Z1845 100),Z3357,(R Z5527 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5593 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z7323,Z936,Z936⟩,(R u100 Z1853 100),Z3395⟩,⟨⟨(R Z164 u36 36),Z6196,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1161,Z7521,Z1161,Z1161⟩,(R (R (R Z2266 u36 36) u42 42) u60 60),Z3763⟩,⟨⟨Z380,Z6544,Z380,Z380⟩,Z1380,Z2575,Z4289⟩,⟨⟨Z573,Z6805,Z573,Z573⟩,(R u62 (R u29 Z1504 29) 62),(R u124 Z2976 124),(R Z4997 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R Z7412 u16 16) u80 80),Z989,Z989⟩,(R Z1974 u110 110),Z3506⟩,⟨⟨(R u65 Z232 65),(R Z6272 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1232 88),(R u109 Z2319 109),Z3847⟩,⟨⟨Z488,Z6612,Z488,Z488⟩,Z1411,(R Z2626 u116 116),(R Z4403 u48 48)⟩,⟨⟨Z611,(R (R Z6936 u16 16) u80 80),Z611,Z611⟩,(R u29 Z1565 29),(R Z3051 u127 127),(R (R Z5178 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6028,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1026 88),(R (R Z7439 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u120 (R u100 Z2075 100) 120),Z3585⟩,⟨⟨Z294,(R (R (R Z6328 u16 16) u80 80) u116 116),Z294,Z294⟩,(R u93 Z1287 93),(R (R Z2487 u80 80) u110 110),(R Z4032 u48 48)⟩,⟨⟨Z508,Z6696,Z508,Z508⟩,Z1445,(R u120 Z2764 120),(R (R Z4594 u38 38) u42 42)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z7076 u16 16) u80 80) u116 116),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R (R Z1630 u16 16) u24 24),(R u109 (R u93 Z3150 93) 109),(R (R Z5280 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6108,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R (R Z7465 u16 16) u80 80),Z1105,Z1105⟩,Z2197,Z3637⟩,⟨⟨Z343,Z6436,Z343,Z343⟩,Z1342,(R u113 Z2521 113),(R (R Z4171 u14 14) u48 48)⟩,⟨⟨Z545,Z6770,Z545,Z545⟩,(R u93 Z1484 93),(R u120 Z2880 120),(R Z4819 u42 42)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7188 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u100 Z1749 100),Z3320,(R (R Z5398 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5658 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z7398 u16 16) u80 80),Z960,Z960⟩,(R u100 Z1862 100),Z3434⟩,⟨⟨Z172,Z6216,Z172,Z172⟩,⟨(R Z1172 u24 24),(R Z7582 u116 116),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2275,Z3774⟩,⟨⟨(R u88 Z391 88),Z6560,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1384,(R u49 Z2579 49),(R Z4294 u48 48)⟩,⟨⟨Z581,Z6813,Z581,Z581⟩,(R u93 Z1527 93),(R Z2997 u126 126),(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5972 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R (R Z7416 u16 16) u80 80),Z997,Z997⟩,(R u39 Z1984 39),Z3528⟩,⟨⟨Z250,Z6288,Z250,Z250⟩,(R u120 (R u88 Z1240 88) 120),(R u109 Z2323 109),Z3866⟩,⟨⟨Z495,Z6628,Z495,Z495⟩,Z1415,(R (R Z2652 u36 36) u60 60),(R Z4434 u38 38)⟩,⟨⟨(R Z616 u80 80),(R (R Z6943 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u63 (R u29 Z1569 29) 63),(R u124 Z3084 124),(R Z5215 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6042 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1039 u116 116),(R (R Z7445 u16 16) u80 80),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u109 Z2121 109),Z3594⟩,⟨⟨Z299,(R (R Z6336 u16 16) u80 80),Z299,Z299⟩,Z1307,(R u113 Z2506 113),(R Z4086 u38 38)⟩,⟨⟨Z512,(R (R Z6716 u16 16) u80 80),Z512,Z512⟩,Z1451,(R Z2785 u126 126),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z767,(R (R Z7080 u16 16) u80 80),Z767,Z767⟩,(R u88 Z1643 88),(R u63 Z3216 63),(R Z5318 u38 38)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6128,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z7475 u16 16) u80 80) u116 116),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R (R Z2210 u41 41) u47 47),Z3647⟩,⟨⟨(R Z350 u103 103),Z6496,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1353,(R u49 Z2525 49),Z4198⟩,⟨⟨Z550,(R (R Z6784 u16 16) u80 80),Z550,Z550⟩,(R u93 Z1489 93),(R u120 (R Z2887 u116 116) 120),(R Z4854 u48 48)⟩,⟨⟨Z901,(R (R Z7194 u16 16) u80 80),Z901,Z901⟩,Z1763,Z3328,(R Z5438 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5718 u38 38) u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z7403 u16 16) u80 80),Z971,Z971⟩,(R (R u100 Z1869 100) u116 116),Z3464⟩,⟨⟨(R u100 Z182 100),(R (R Z6234 u16 16) u80 80),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u88 Z1179 88),(R Z7622 u116 116),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u124 (R u100 Z2282 100) 124),Z3799⟩,⟨⟨(R u1 Z408 1),Z6576,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1391,(R u49 Z2590 49),Z4326⟩,⟨⟨(R Z590 u16 16),Z6838,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1534 93),(R u63 Z3016 63),(R (R Z5097 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z7420 u16 16) u80 80),Z1004,Z1004⟩,(R (R u39 (R Z2003 u37 37) 39) u47 47),Z3542⟩,⟨⟨Z281,(R (R Z6300 u16 16) u80 80),Z281,Z281⟩,(R u120 (R u88 Z1246 88) 120),(R u109 Z2409 109),Z3880⟩,⟨⟨Z499,(R Z6656 u116 116),Z499,Z499⟩,Z1421,(R u113 Z2719 113),Z4470⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7057,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1590 93),(R u124 Z3091 124),(R Z5230 u48 48)⟩⟩,⟨⟨⟨Z88,Z6068,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2177,Z3615⟩,⟨⟨Z308,(R (R Z6348 u16 16) u80 80),Z308,Z308⟩,Z1321,(R u113 Z2512 113),(R Z4122 u14 14)⟩,⟨⟨Z522,Z6737,Z522,Z522⟩,(R u124 Z1458 124),(R u63 (R u39 Z2807 39) 63),(R Z4673 u48 48)⟩,⟨⟨(R Z774 u80 80),(R Z7089 u116 116),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),Z3264,(R Z5345 u42 42)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6148 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),(R (R Z7480 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2225,Z3691⟩,⟨⟨Z354,(R Z6512 u116 116),Z354,Z354⟩,Z1357,(R u49 Z2529 49),Z4254⟩,⟨⟨Z557,(R (R Z6788 u16 16) u80 80),Z557,Z557⟩,(R u93 Z1495 93),(R u113 Z2927 113),(R (R Z4916 u14 14) u48 48)⟩,⟨⟨Z920,(R (R Z7199 u16 16) u80 80),Z920,Z920⟩,(R u100 Z1800 100),Z3339,(R (R Z5489 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,(R (R Z7407 u16 16) u80 80),Z984,Z984⟩,Z1963,Z3498⟩,⟨⟨(R u1 Z195 1),Z6256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R Z7722 u116 116),Z1186,Z1186⟩,(R u100 Z2286 100),Z3823⟩,⟨⟨Z455,Z6592,Z455,Z455⟩,Z1407,(R u113 Z2614 113),Z4370⟩,⟨⟨Z599,(R (R Z6902 u16 16) u80 80),Z599,Z599⟩,(R u29 Z1555 29),(R u124 Z3029 124),(R (R Z5133 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1016 88),(R (R Z7435 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u120 (R u100 Z2068 100) 120),Z3575⟩,⟨⟨Z288,(R (R Z6318 u16 16) u80 80),Z288,Z288⟩,(R u29 Z1260 29),(R Z2482 u110 110),Z3885⟩,⟨⟨Z503,(R Z6672 u116 116),Z503,Z503⟩,Z1430,(R u62 Z2743 62),(R Z4518 u38 38)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z7071 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,Z1606,(R u124 (R Z3100 u116 116) 124),(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z7460 u16 16) u80 80),Z1091,Z1091⟩,(R Z2184 u110 110),Z3619⟩,⟨⟨Z328,Z6420,Z328,Z328⟩,Z1328,(R u113 Z2516 113),(R Z4142 u14 14)⟩,⟨⟨Z541,(R (R Z6764 u16 16) u80 80),Z541,Z541⟩,(R u29 Z1470 29),(R u120 (R u88 Z2870 88) 120),(R Z4777 u42 42)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7102,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3309 124),(R (R Z5383 u38 38) u42 42)⟩⟩,⟨⟨⟨Z146,Z6164,Z146,Z146⟩,⟨(R u88 Z1135 88),(R Z7495 u116 116),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2238,Z3722⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6528,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1362,(R u113 Z2553 113),Z4270⟩,⟨⟨Z564,Z6793,Z564,Z564⟩,(R u93 Z1499 93),(R u62 Z2953 62),(R Z4947 u48 48)⟩,⟨⟨Z931,(R (R Z7296 u16 16) u80 80),Z931,Z931⟩,(R u100 Z1846 100),Z3359,(R Z5537 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5603 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,Z7344,Z941,Z941⟩,(R u100 Z1855 100),Z3397⟩,⟨⟨(R Z165 u36 36),Z6200,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1167,(R Z7552 u116 116),Z1167,Z1167⟩,(R u100 Z2270 100),Z3765⟩,⟨⟨(R u88 Z382 88),(R Z6548 u116 116),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1381,(R u49 Z2576 49),Z4290⟩,⟨⟨Z574,Z6807,Z574,Z574⟩,(R u29 Z1505 29),(R u124 Z2986 124),(R Z5007 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5964,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,(R (R Z7413 u16 16) u80 80),Z991,Z991⟩,(R Z1975 u110 110),Z3508⟩,⟨⟨(R u65 Z233 65),Z6276,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u120 (R u88 Z1234 88) 120),(R u109 Z2320 109),Z3848⟩,⟨⟨Z489,Z6616,Z489,Z489⟩,Z1412,(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z4404 u48 48)⟩,⟨⟨(R Z612 u80 80),(R (R Z6938 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u63 (R u29 Z1566 29) 63),(R u124 Z3079 124),(R Z5199 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),(R (R Z7440 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2110 109),Z3589⟩,⟨⟨Z295,(R (R Z6330 u16 16) u80 80),Z295,Z295⟩,(R u93 Z1292 93),(R u49 Z2490 49),(R Z4050 u14 14)⟩,⟨⟨Z509,Z6700,Z509,Z509⟩,(R u124 Z1446 124),(R u120 Z2772 120),(R (R Z4601 u38 38) u48 48)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z7077 u16 16) u80 80),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R (R Z1631 u16 16) u24 24),(R u109 (R u93 Z3151 93) 109),(R Z5292 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6110 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R (R (R Z7468 u16 16) u80 80) u116 116),Z1112,Z1112⟩,Z2198,Z3639⟩,⟨⟨Z347,Z6440,Z347,Z347⟩,Z1347,Z2522,(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z546,(R (R Z6779 u16 16) u80 80),Z546,Z546⟩,(R u93 Z1485 93),(R u120 (R u88 Z2881 88) 120),(R Z4821 u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7189 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u100 Z1751 100),Z3324,(R Z5403 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5675 u38 38) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R Z7400 u16 16) u80 80),Z962,Z962⟩,(R (R u100 Z1865 100) u116 116),Z3460⟩,⟨⟨(R u100 Z174 100),Z6220,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1173 u24 24),Z7587,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u124 (R u100 Z2276 100) 124),Z3793⟩,⟨⟨Z392,Z6564,Z392,Z392⟩,Z1385,(R u49 Z2586 49),(R Z4295 u48 48)⟩,⟨⟨Z585,Z6817,Z585,Z585⟩,(R u93 Z1529 93),Z2999,(R (R Z5066 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R (R (R Z7417 u16 16) u80 80) u116 116),Z998,Z998⟩,(R u39 Z1987 39),Z3536⟩,⟨⟨Z259,(R (R Z6294 u16 16) u80 80),Z259,Z259⟩,(R u120 (R u88 Z1242 88) 120),(R u109 Z2325 109),Z3868⟩,⟨⟨Z496,(R Z6632 u116 116),Z496,Z496⟩,Z1416,(R (R (R Z2653 u36 36) u56 56) u60 60),(R Z4450 u48 48)⟩,⟨⟨(R Z617 u80 80),(R (R Z6945 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1580 93),(R u124 Z3085 124),(R Z5217 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6044 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2122 109),Z3595⟩,⟨⟨Z300,(R (R Z6338 u16 16) u80 80),Z300,Z300⟩,Z1309,(R u113 Z2509 113),(R Z4102 u48 48)⟩,⟨⟨Z516,Z6732,Z516,Z516⟩,(R u124 Z1452 124),Z2787,(R (R Z4654 u42 42) u48 48)⟩,⟨⟨(R Z771 u80 80),(R (R Z7081 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u88 Z1650 88),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R Z5322 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z7476 u16 16) u80 80) u116 116),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R (R Z2211 u41 41) u47 47),Z3649⟩,⟨⟨(R Z351 u103 103),Z6500,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1354,(R u49 Z2526 49),Z4210⟩,⟨⟨Z551,(R (R Z6785 u16 16) u80 80),Z551,Z551⟩,(R u93 Z1490 93),(R u49 Z2895 49),(R (R Z4871 u38 38) u48 48)⟩,⟨⟨Z906,(R (R Z7195 u16 16) u80 80),Z906,Z906⟩,Z1765,Z3333,(R Z5449 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5720 u38 38) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z7404 u16 16) u80 80),Z979,Z979⟩,(R (R u100 Z1870 100) u116 116),Z3465⟩,⟨⟨Z184,(R (R Z6236 u16 16) u80 80),Z184,Z184⟩,⟨(R u88 Z1180 88),Z7623,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u100 Z2283 100),Z3800⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z6580 u116 116),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,Z1394,(R u49 Z2591 49),(R Z4350 u48 48)⟩,⟨⟨(R Z591 u16 16),(R Z6869 u116 116),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1552 u126 126),(R u63 Z3017 63),(R (R Z5106 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z7421 u16 16) u80 80),Z1005,Z1005⟩,Z2030,Z3564⟩,⟨⟨Z282,(R (R Z6308 u16 16) u80 80),Z282,Z282⟩,(R u120 (R u88 Z1247 88) 120),(R u109 Z2412 109),Z3881⟩,⟨⟨Z500,(R Z6660 u116 116),Z500,Z500⟩,Z1424,(R u113 Z2720 113),(R Z4494 u48 48)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7062 u116 116),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1591 93),(R u124 Z3094 124),(R Z5240 u42 42)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2178,Z3616⟩,⟨⟨(R u39 Z309 39),Z6408,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1322,(R u113 Z2513 113),(R Z4126 u14 14)⟩,⟨⟨Z531,(R Z6742 u116 116),Z531,Z531⟩,(R u124 Z1459 124),(R u120 Z2817 120),(R Z4675 u48 48)⟩,⟨⟨Z776,Z7090,Z776,Z776⟩,(R u113 (R u65 Z1695 65) 113),(R u63 (R u62 Z3268 62) 63),(R Z5347 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6152,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),(R (R Z7481 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2235,Z3716⟩,⟨⟨Z357,Z6516,Z357,Z357⟩,Z1358,(R u49 Z2530 49),Z4258⟩,⟨⟨Z559,(R (R Z6789 u16 16) u80 80),Z559,Z559⟩,(R u93 Z1496 93),(R u113 Z2933 113),(R Z4930 u42 42)⟩,⟨⟨Z926,(R (R Z7201 u16 16) u80 80),Z926,Z926⟩,(R u100 Z1801 100),Z3351,(R Z5494 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5802 u38 38) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R (R Z7408 u16 16) u80 80),Z985,Z985⟩,Z1969,Z3500⟩,⟨⟨(R u65 Z221 65),Z6260,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z7726,Z1193,Z1193⟩,(R u124 Z2287 124),Z3830⟩,⟨⟨Z459,Z6596,Z459,Z459⟩,Z1408,(R u113 Z2615 113),(R Z4386 u38 38)⟩,⟨⟨Z600,(R (R Z6932 u16 16) u80 80),Z600,Z600⟩,(R u29 Z1556 29),(R u124 Z3033 124),(R (R Z5143 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R (R Z7436 u16 16) u80 80),Z1017,Z1017⟩,(R u120 Z2070 120),Z3578⟩,⟨⟨Z290,(R (R Z6320 u16 16) u80 80),Z290,Z290⟩,(R u29 Z1261 29),(R (R Z2483 u80 80) u110 110),Z3886⟩,⟨⟨Z504,Z6676,Z504,Z504⟩,(R Z1437 u60 60),(R u62 Z2752 62),(R Z4534 u48 48)⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z7072 u16 16) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R (R Z1627 u16 16) u24 24),(R u124 (R Z3102 u116 116) 124),(R Z5261 u42 42)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6092,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R (R (R Z7462 u16 16) u80 80) u116 116),Z1095,Z1095⟩,(R Z2185 u110 110),Z3632⟩,⟨⟨Z331,Z6424,Z331,Z331⟩,Z1329,(R u113 Z2517 113),(R Z4146 u14 14)⟩,⟨⟨Z542,Z6765,Z542,Z542⟩,(R u29 Z1473 29),(R u120 Z2874 120),(R Z4779 u48 48)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7122 u116 116),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),(R u120 Z3310 120),(R Z5384 u38 38)⟩⟩,⟨⟨⟨Z147,Z6172,Z147,Z147⟩,⟨Z1140,Z7496,Z1140,Z1140⟩,Z2239,Z3726⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6532,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1368,(R u113 Z2555 113),(R Z4277 u38 38)⟩,⟨⟨Z565,Z6795,Z565,Z565⟩,Z1500,(R u62 Z2964 62),(R Z4961 u48 48)⟩,⟨⟨Z932,(R (R Z7298 u16 16) u80 80),Z932,Z932⟩,(R u100 Z1848 100),Z3380,(R (R Z5554 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5620 u38 38) u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z957,Z7345,Z957,Z957⟩,(R u100 Z1857 100),Z3403⟩,⟨⟨(R Z166 u36 36),Z6204,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1169 u24 24),(R Z7556 u116 116),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u124 Z2271 124),Z3767⟩,⟨⟨(R u88 Z385 88),Z6552,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1382,(R u49 Z2577 49),Z4292⟩,⟨⟨Z579,Z6809,Z579,Z579⟩,(R u62 (R u29 Z1507 29) 62),(R u124 Z2987 124),(R (R Z5024 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5968,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,(R (R Z7414 u16 16) u80 80),Z992,Z992⟩,(R Z1976 u110 110),Z3512⟩,⟨⟨Z244,Z6280,Z244,Z244⟩,(R u120 (R u88 Z1236 88) 120),(R u109 Z2321 109),Z3854⟩,⟨⟨Z491,Z6620,Z491,Z491⟩,Z1413,(R (R Z2650 u56 56) u60 60),Z4422⟩,⟨⟨(R Z613 u80 80),(R (R Z6939 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1567 29),(R u124 Z3081 124),(R Z5201 u42 42)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R (R Z7441 u16 16) u80 80),Z1029,Z1029⟩,(R u109 Z2115 109),Z3591⟩,⟨⟨Z296,(R (R Z6332 u16 16) u80 80),Z296,Z296⟩,(R u93 Z1293 93),(R u49 Z2496 49),Z4058⟩,⟨⟨Z510,Z6704,Z510,Z510⟩,(R u124 Z1448 124),(R u120 Z2773 120),(R (R Z4602 u38 38) u48 48)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z7078 u16 16) u80 80),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R (R Z1632 u16 16) u24 24),(R u62 Z3169 62),(R (R Z5293 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6112 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z7469 u16 16) u80 80),Z1114,Z1114⟩,Z2199,Z3641⟩,⟨⟨(R Z348 u103 103),Z6444,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1348,(R u49 Z2523 49),Z4190⟩,⟨⟨Z547,(R (R Z6780 u16 16) u80 80),Z547,Z547⟩,(R u93 Z1486 93),(R u120 (R u88 Z2882 88) 120),(R Z4833 u48 48)⟩,⟨⟨Z883,(R (R Z7191 u16 16) u80 80),Z883,Z883⟩,(R u100 Z1753 100),Z3325,(R Z5426 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5688 u42 42) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R Z7401 u16 16) u80 80),Z967,Z967⟩,(R (R u100 Z1867 100) u116 116),Z3462⟩,⟨⟨Z175,Z6224,Z175,Z175⟩,⟨(R u88 Z1175 88),Z7607,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u100 Z2277 100),Z3794⟩,⟨⟨(R u88 Z395 88),Z6568,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1386,(R u49 Z2588 49),(R Z4296 u48 48)⟩,⟨⟨(R Z586 u16 16),(R Z6833 u116 116),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1531 93),(R u63 Z3011 63),(R (R Z5068 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R (R Z7418 u16 16) u80 80),Z999,Z999⟩,(R u39 Z1996 39),Z3538⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z6296 u16 16) u80 80),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,(R u120 (R u88 Z1243 88) 120),(R u109 Z2326 109),Z3874⟩,⟨⟨Z497,Z6644,Z497,Z497⟩,Z1418,(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z4451 u48 48)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7038 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1581 93),(R u124 Z3088 124),(R Z5226 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2170,Z3613⟩,⟨⟨(R u39 Z304 39),(R (R Z6340 u16 16) u80 80),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1310,(R u113 Z2510 113),(R Z4103 u48 48)⟩,⟨⟨Z518,(R (R Z6733 u16 16) u80 80),Z518,Z518⟩,(R u124 Z1454 124),(R u63 (R u39 Z2801 39) 63),(R (R Z4655 u42 42) u48 48)⟩,⟨⟨(R Z772 u80 80),Z7082,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1655 u80 80),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R Z5331 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z7478 u16 16) u80 80) u116 116),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R Z2215 u41 41) u47 47),Z3680⟩,⟨⟨(R Z352 u103 103),Z6504,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1355,(R u49 Z2527 49),(R Z4234 u48 48)⟩,⟨⟨Z555,(R (R Z6786 u16 16) u80 80),Z555,Z555⟩,(R u93 Z1492 93),(R u49 Z2908 49),(R (R Z4884 u42 42) u48 48)⟩,⟨⟨Z907,(R (R (R Z7196 u16 16) u80 80) u116 116),Z907,Z907⟩,(R Z1789 u36 36),Z3335,(R Z5459 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5733 u42 42) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R (R Z7405 u16 16) u80 80) u116 116),Z980,Z980⟩,(R u109 Z1905 109),Z3489⟩,⟨⟨(R u100 Z187 100),Z6244,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u88 Z1181 88),Z7688,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u124 Z2284 124),Z3811⟩,⟨⟨(R u65 Z434 65),Z6584,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1395,(R u113 Z2612 113),(R Z4351 u48 48)⟩,⟨⟨Z593,(R Z6873 u116 116),Z593,Z593⟩,Z1553,(R u63 Z3018 63),(R (R Z5110 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6004,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z7422 u16 16) u80 80),Z1009,Z1009⟩,(R (R (R (R Z2056 u36 36) u38 38) u48 48) u56 56),Z3566⟩,⟨⟨Z284,(R (R Z6312 u16 16) u80 80),Z284,Z284⟩,(R u88 Z1248 88),(R u109 Z2421 109),Z3883⟩,⟨⟨Z501,(R Z6664 u116 116),Z501,Z501⟩,Z1425,Z2731,(R Z4495 u48 48)⟩,⟨⟨Z714,(R (R Z7068 u16 16) u80 80),Z714,Z714⟩,(R u93 Z1593 93),(R u124 Z3097 124),(R Z5242 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6080 u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2182,Z3617⟩,⟨⟨(R u39 Z310 39),Z6412,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1323,(R u113 Z2514 113),(R Z4134 u14 14)⟩,⟨⟨Z536,Z6744,Z536,Z536⟩,Z1460,(R u120 Z2820 120),(R Z4746 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7096,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 (R u120 Z3307 120) 124),(R Z5358 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),(R (R Z7487 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2236,Z3719⟩,⟨⟨Z360,Z6520,Z360,Z360⟩,Z1359,(R u49 Z2531 49),Z4262⟩,⟨⟨Z560,(R (R Z6790 u16 16) u80 80),Z560,Z560⟩,(R u93 Z1497 93),Z2942,(R Z4932 u48 48)⟩,⟨⟨Z927,(R (R Z7293 u16 16) u80 80),Z927,Z927⟩,(R Z1817 u103 103),Z3352,(R Z5516 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5838 u42 42) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z7409 u16 16) u80 80),Z986,Z986⟩,(R Z1971 u110 110),Z3503⟩,⟨⟨(R u65 Z226 65),Z6264,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z7729,Z1200,Z1200⟩,(R u124 (R u100 Z2288 100) 124),Z3842⟩,⟨⟨Z462,Z6600,Z462,Z462⟩,Z1409,(R u113 Z2616 113),(R Z4401 u48 48)⟩,⟨⟨Z605,(R (R Z6933 u16 16) u80 80),Z605,Z605⟩,(R u63 (R u29 Z1557 29) 63),(R u124 Z3034 124),(R (R (R Z5160 u14 14) u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1020 88),(R (R Z7437 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u120 Z2072 120),Z3581⟩,⟨⟨Z291,(R (R Z6324 u16 16) u80 80),Z291,Z291⟩,(R u93 Z1281 93),(R (R Z2484 u80 80) u110 110),(R Z4030 u48 48)⟩,⟨⟨Z506,Z6680,Z506,Z506⟩,Z1442,(R (R Z2757 u38 38) u56 56),(R Z4535 u48 48)⟩,⟨⟨(R Z722 u110 110),(R (R Z7073 u16 16) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1628 u24 24),(R u124 (R Z3103 u116 116) 124),(R Z5263 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6096,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1101,(R (R Z7463 u16 16) u80 80),Z1101,Z1101⟩,(R Z2188 u110 110),Z3633⟩,⟨⟨Z334,(R Z6428 u116 116),Z334,Z334⟩,Z1330,(R u113 Z2518 113),(R (R Z4154 u14 14) u38 38)⟩,⟨⟨Z543,Z6766,Z543,Z543⟩,(R u29 Z1477 29),(R u120 (R u88 Z2875 88) 120),(R Z4794 u48 48)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7158 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1735 u36 36) u38 38),Z3318,(R (R Z5385 u38 38) u48 48)⟩⟩,⟨⟨⟨Z155,Z6184,Z155,Z155⟩,⟨Z1146,Z7500,Z1146,Z1146⟩,Z2240,Z3729⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6536,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1369,(R u113 Z2557 113),(R Z4278 u38 38)⟩,⟨⟨Z567,(R Z6800 u116 116),Z567,Z567⟩,(R u29 Z1501 29),(R (R Z2970 u42 42) u60 60),(R Z4974 u48 48)⟩,⟨⟨Z933,(R (R Z7300 u16 16) u80 80),Z933,Z933⟩,(R u100 Z1849 100),Z3392,(R (R Z5567 u42 42) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19226 ok19226)
