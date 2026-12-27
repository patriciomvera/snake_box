import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 98967723868206) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 6051162634893771505672) (lf 963880284776317062) (lf 963880284776317062)) (lf 8121032777)) (node (node (lf 9740205138888510980100) (lf 1335336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7010555477762724118670) (lf 138553498501216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 108861046964236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 954875276826345512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 101165136543766) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528440295481)) (node (node (lf 1237141) (lf 9150395787665754980368) (lf 1237141) (lf 1237141)) (node (lf 4228309023) (lf 8265105227498765598796) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802128) (lf 13288996934) (lf 193520556802128) (lf 193520556802128)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3260771) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 116560312827956) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 6789140484234552836104) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235)) (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (node (lf 7717969971) (lf 783713201815928862) (lf 7717969971) (lf 7717969971)) (node (lf 44535523123217) (lf 7674593210272011567118) (lf 44535523123217) (lf 44535523123217)) (lf 136905641320629)) (node (node (lf 14027202705) (lf 9664004112) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 9298167914032467279916) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 11812503588) (lf 761931) (lf 761931)) (lf 1024123)) (node (node (lf 86441664369572064459407374) (lf 918813494055895056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 936833943771676680) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 107764488110136) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 12885540928) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181295691) (lf 7674674271766769500168) (lf 7181295691) (lf 7181295691)) (lf 130307900154029)) (node (node (lf 112711552835717) (lf 15033172035) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 9150449838557864919070) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 9076734911060837531662) (lf 123159329734800) (lf 123159329734800)) (lf 9150688575524852891828)) (node (node (lf 12147925139) (lf 6420178585559972954128) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 8265060178308352278580) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 9003056033251550101540) (lf 999920077649821850) (lf 999920077649821850)) (lf 2023615)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 738675561106538518) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 135253084520516) (lf 7852564517) (lf 7852564517)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 123158993305676) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 9003056017858387312648) (lf 114912724082829) (lf 114912724082829)) (lf 13503516619794991923246)) (node (node (lf 43433863667727) (lf 1008895937332641822) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 1008900880973791272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879316) (lf 130851816718356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712130775)) (node (node (lf 12282159251) (lf 6420241635954756255760) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9298167919530025418806) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 8560226090190170095654) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 30239724216359) (lf 14227767336) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 101166881923128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 134155988795496) (lf 7449927751) (lf 7449927751)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 112161863598126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8559919828922833928200) (lf 1646665) (lf 1646665)) (lf 108807751456828358694338600)) (node (node (lf 9731907719) (lf 13087637548) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959783715618958) (lf 819741997224230942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 129751768203276) (lf 61028197523471) (lf 61028197523471)) (lf 16309182643)) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 136347495546920) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 108861718052886) (lf 135804116164759) (lf 135804116164759)) (lf 1693419988264484920)) (node (node (lf 1220745) (lf 7527091316375616405520) (lf 1220745) (lf 1220745)) (node (lf 1581247) (lf 1117009263874179150) (lf 1581247) (lf 1581247)) (node (lf 1843421) (lf 1071971072335528016) (lf 1843421) (lf 1843421)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 138550545711156) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 792724803009429512) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787)) (node (node (lf 24740152582155) (lf 13691805772) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 936845489046421518) (lf 5436448841) (lf 5436448841)) (lf 139104933028053)) (node (node (lf 5570224147) (lf 100065222246416) (lf 5570224147) (lf 5570224147)) (node (lf 12953526453) (lf 954858784151945262) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 8560118002699601379364) (lf 680011) (lf 680011)) (lf 14020088513050675347548)) (node (node (lf 1302673) (lf 1134986279256702992) (lf 1302673) (lf 1302673)) (node (lf 1581245) (lf 1044920334828765192) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 127555697705016) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 136352327729216) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 8707745983091911983112) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104127393965)) (node (node (lf 918828891648401546) (lf 16644595832) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 9150503881753393463326) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 135249460641806) (lf 5704933395) (lf 5704933395)) (lf 66528440279127)) (node (node (lf 14295408773) (lf 711647911196475408) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 11812519974) (lf 8389402717) (lf 8389402717)) (lf 135255903944894)) (node (node (lf 29140078370853) (lf 117658348077086) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 96768030367780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 8707800060372300988486) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 14362001486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 82472767504396) (lf 130306155323589) (lf 130306155323589)) (lf 7449976937)) (node (node (lf 96217938911371) (lf 123158389325864) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 1116988373152940072) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 7231862349700968775702) (lf 134705007206597) (lf 134705007206597)) (lf 136905775308983)) (node (node (lf 14429708439) (lf 6641611572038928285712) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 9298077853035035983936) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 130853024677926) (lf 6376054815) (lf 6376054815)) (lf 3326211)) (node (node (lf 88859811084653856798556166) (lf 16912449576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 134152231018612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 135256305746036) (lf 6912794663) (lf 6912794663)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 123156980039726) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 6124958618387998687240) (lf 57729796874311) (lf 57729796874311)) (lf 136355080093924)) (node (node (lf 13490069641) (lf 12080930868) (lf 13490069641) (lf 13490069641)) (node (lf 106114751766673) (lf 1008893184392364062) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 7305586271203111387150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528306159669)) (node (node (lf 9731940489) (lf 1135019269370642508) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 6715398563727063498796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 130851950936086) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775554745)) (node (node (lf 253979) (lf 8264961079325340647440) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 1135043453861691470) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 15973351534) (lf 843811) (lf 843811)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 12214452278) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747652) (lf 8560036922513145774088) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315742765)) (node (node (lf 9887652990688889487364) (lf 14228414548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1107982274886811662) (lf 6510223433) (lf 6510223433)) (lf 136905641074869)) (node (node (lf 14161207443) (lf 9664315408) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 1135002771931119662) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 8781541981979301953572) (lf 1810635) (lf 1810635)) (lf 16980549869)) (node (node (lf 1843345) (lf 9150593946049359642640) (lf 1843345) (lf 1843345)) (node (lf 1581233) (lf 936833944040112140) (lf 1581233) (lf 1581233)) (node (lf 1990819) (lf 135252279214136) (lf 1990819) (lf 1990819)) (lf 3457321))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 8707800026287440527368) (lf 44535388872717) (lf 44535388872717)) (lf 1135037413930401964)) (node (node (lf 17043571204107) (lf 16913031292) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915996881045) (lf 1134993975838097438) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 11812372500) (lf 16309215443) (lf 16309215443)) (lf 13798705064518622167094)) (node (node (lf 1237015) (lf 810727101253877776) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7674674288259443916838) (lf 15101305045) (lf 15101305045)) (lf 2040033)) (node (node (lf 125906229502117) (lf 11543085096) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1044925283906158628) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 134153707094086) (lf 15906676901) (lf 15906676901)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 117661971955796) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 11812306956) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260479568)) (node (node (lf 783705509597364358) (lf 1135014320024813612) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 864791188308672552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 792724803948953622) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577781975)) (node (node (lf 100615985488019) (lf 9150368766067990708240) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 1116998268757852224) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 12349472824) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1044936279022436408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638257831) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (lf 136355080077512)) (node (node (lf 9597722763) (lf 13087719478) (lf 9597722763) (lf 9597722763)) (node (lf 105564995944592) (lf 7527046288075924013086) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465229) (lf 90169483231246) (lf 5436465229) (lf 5436465229)) (lf 66528305913909)) (node (node (lf 114910844559501) (lf 963886881576763476) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524279119913) (lf 819749695416352812) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 91270471270436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114409)) (node (node (lf 1302559) (lf 864770298527350800) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 738675560167014408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1071984266475061352) (lf 1925349) (lf 1925349)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 136351656640566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747592) (lf 11812274184) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7315497005)) (node (node (lf 112711552835723) (lf 14362001475) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 9297978755151535980574) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 7674737325460087685134) (lf 123709085556937) (lf 123709085556937)) (lf 134705544077493)) (node (node (lf 46732801122323) (lf 136349106503696) (lf 46732801122323) (lf 46732801122323)) (node (lf 516147) (lf 7822284277342989189172) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 129753378816036) (lf 1826971) (lf 1826971)) (lf 16980484285)) (node (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 614467) (lf 936833944174329870) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8707800059272789360708) (lf 7047258181) (lf 7047258181)) (lf 3506479))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 138551887888456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 129751499767816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960495)) (node (node (lf 43433863553039) (lf 810737553727979550) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759972) (lf 9298122870339612098590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 108861583835156) (lf 1744981) (lf 1744981)) (lf 16712130803)) (node (node (lf 10256632915856606773254) (lf 954842291477217296) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295240175770) (lf 1008906378532208694) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 8707745999584586399782) (lf 16980353237) (lf 16980353237)) (lf 16980582593)) (node (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 11141341222) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 134154378182736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567))) (node (node (node (lf 1122313) (lf 1008895936393117712) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 7674674273965792755724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 202317388120144)) (node (node (lf 1187857) (lf 98966985883700) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1135007169977434152) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 891809493309505558) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9150697582724241866934)) (node (node (lf 118208171532423) (lf 7379508356586416799760) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 9298122889031309770816) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 1098979475960266808) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211529)) (node (node (lf 1035923583015338118) (lf 117659287601196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 15570526312) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3539279))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 6124949611188743929864) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8121032745)) (node (node (lf 9740205152082650513412) (lf 1597480) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 114358605185036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 1225023080250851340) (lf 1008913531129298998) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 1117004865827602472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 107762206408726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528306077753)) (node (node (lf 10134659209) (lf 9297969740255699828752) (lf 10134659209) (lf 10134659209)) (node (lf 4228243487) (lf 9150593979034708475980) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 13960085584) (lf 15101321425) (lf 15101321425)) (lf 3457297))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 90169080578056) (lf 110514274869385) (lf 110514274869385)) (lf 15906726091)) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 8264925058224903012382) (lf 12282405043) (lf 12282405043)) (node (lf 6510223439) (lf 91268994875406) (lf 6510223439) (lf 6510223439)) (lf 139104664576213)) (node (node (lf 7674638247921714299016) (lf 94567664025616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 136901614297269) (lf 8264952088618760306734) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007709) (lf 1044931881579905060) (lf 1007709) (lf 1007709)) (lf 1007731)) (node (node (lf 10671546511) (lf 954842291477528592) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 9127026696) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3309943) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 116561118134336) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772262603) (lf 101164197019656) (lf 15772262603) (lf 15772262603)) (lf 139104127590605)) (node (node (lf 774698310208405636) (lf 15033983072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329702032) (lf 127552879132686) (lf 123159329702032) (lf 123159329702032)) (lf 9298276040562678857908)) (node (node (lf 14295408787) (lf 6641539514444890226704) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 1008905279020580916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 828759099599945766) (lf 1810525) (lf 1810525)) (lf 1958111)) (node (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 747682760361295894) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 8707908145663846449220) (lf 6778560549) (lf 6778560549)) (lf 3178809))) (node (node (node (lf 9597689991) (lf 117660831105059) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 136353133035596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 792711609138135052) (lf 130305886871749) (lf 130305886871749)) (lf 16040943791)) (node (node (lf 81605370723237347941498886) (lf 1008913529518686238) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499191) (lf 810743593928343592) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 134150351650836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130743)) (node (node (lf 14429642899) (lf 6641602564839673528336) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 9298276005921082507318) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 8781587019075087368230) (lf 6510338127) (lf 6510338127)) (lf 3219847)) (node (node (lf 30239321546759) (lf 14362001448) (lf 30239321546759) (lf 30239321546759)) (node (lf 7822338331541218279556) (lf 108863463579718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 135255500439656) (lf 7449927719) (lf 7449927719)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 11677581358) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 8707493781512778776584) (lf 44535120453701) (lf 44535120453701)) (lf 136904835915977)) (node (node (lf 13490004103) (lf 11678277678) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 864777994169024542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 135249326424076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1108019665060905138)) (node (node (lf 9731956877) (lf 112163272900684) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 1008922871206674472) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 114359276273686) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988130267192)) (node (node (lf 1515669) (lf 819734302253563920) (lf 1515669) (lf 1515669)) (node (lf 12819292335) (lf 1008923970718318670) (lf 12819292335) (lf 12819292335)) (node (lf 1843409) (lf 1098992670099800144) (lf 1843409) (lf 1843409)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 6789149491433807593480) (lf 114912455598217) (lf 114912455598217)) (lf 15772246187)) (node (node (lf 42332338626571) (lf 1335374) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308953267) (lf 8264952079822667284510) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 11812323342) (lf 6510223437) (lf 6510223437)) (lf 139104933028021)) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 963865983540903982) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608356753915930) (lf 107763145932836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675347516)) (node (node (lf 1581215) (lf 9150539902853831098384) (lf 1581215) (lf 1581215)) (node (lf 12953526449) (lf 698136016963354636) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 129754720993336) (lf 1925315) (lf 1925315)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812916909) (lf 138551351017536) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 108860778528776) (lf 1679437) (lf 1679437)) (lf 1135037413930598604)) (node (node (lf 918828891447050372) (lf 16912449571) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 963857187447881758) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 7305649324896429572116) (lf 14430150867) (lf 14430150867)) (lf 66528440279095)) (node (node (lf 14295670933) (lf 7822131135164449013776) (lf 14295670933) (lf 14295670933)) (node (lf 1548443) (lf 7527136373262611120182) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1044931881714122790) (lf 6241820749) (lf 6241820749)) (lf 2072825)) (node (node (lf 88255274414891845003001860) (lf 123155906297886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 828752501791981604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 127556637229126) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 878288798419763216) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 15033172046) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 7305649320498383061004) (lf 114912724033677) (lf 114912724033677)) (lf 7449976913)) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 1135002771930857512) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 90170020102166) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 12282159239) (lf 6715398548333900709904) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 954868679756595264) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 134151559610406) (lf 6375989279) (lf 6375989279)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 135251742646390) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440740) (lf 136351119769646) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 792711608869699592) (lf 44535120453641) (lf 44535120453641)) (lf 128108541542600)) (node (node (lf 900799099506311300) (lf 12080144436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 1116979577059868702) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929432590) (lf 82472901722126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867093)) (node (node (lf 97316510998665) (lf 116561319460942) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524279136297) (lf 7084360466799689891884) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 134150485868566) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712130793)) (node (node (lf 1302683) (lf 9150404794865009737744) (lf 1302683) (lf 1302683)) (node (lf 1564847) (lf 9298276029010826690656) (lf 1564847) (lf 1564847)) (node (lf 942147) (lf 16376004724) (lf 942147) (lf 942147)) (lf 3293463))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 116560447045686) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 936859236700815496) (lf 9002758780282980319240) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315693613)) (node (node (lf 81000834017446539126980612) (lf 14227767363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 819741998834958366) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 7674674275065304383502) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461525)) (node (node (lf 14161436819) (lf 116557896908816) (lf 14161436819) (lf 14161436819)) (node (lf 499755) (lf 9150593962542034059310) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 9002902910864219226148) (lf 1810587) (lf 1810587)) (lf 16980549853)) (node (node (lf 1843393) (lf 9298275985030361579536) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 10403020812) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9076897063737167347768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 117661166649416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 8781587002582412951560) (lf 59928820162573) (lf 59928820162573)) (lf 1135037413527748780)) (node (node (lf 17043571204103) (lf 89620801191966) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702859460773) (lf 8265096195010743402526) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 1098975076034707476) (lf 14430134419) (lf 14430134419)) (lf 13798705064518622036022)) (node (node (lf 47830836371475) (lf 819734300642836496) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 9150449851752004452406) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037)) (lf 2040001)) (node (node (lf 125906229436549) (lf 11677319208) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 1071946881670430756) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 127557308317776) (lf 16443547845) (lf 16443547845)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 918841536031588368) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 123159530176596) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 1044931879969292300) (lf 130306960629957) (lf 130306960629957)) (lf 202317522370664)) (node (node (lf 783713206245908618) (lf 864786796906020910) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968418983) (lf 918834384642424872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 7305658333195195957270) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577781943)) (node (node (lf 118208171532435) (lf 9297942718657935556624) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1135012667535769664) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1044936280431722552) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 127005875298439) (lf 109962706092076) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 13154607172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911047) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 82472499068936) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939)) (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 774706002561171486) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 8560027918612425900046) (lf 44535523155985) (lf 44535523155985)) (lf 68727329169461)) (node (node (lf 11879456905) (lf 1008923977362178134) (lf 11879456905) (lf 11879456905)) (node (lf 66524816023593) (lf 8264961094718503436332) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 8560036937906308562980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 10551960965571011592206) (lf 9150449830861283524624) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 747682759421771784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1099005864239333480) (lf 1990885) (lf 1990885)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 138550679928886) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 1044931879700856840) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68726792233005)) (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (node (lf 93089501971846011145191444) (lf 7527136360068471586846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 108861181181966) (lf 114912724066449) (lf 114912724066449)) (lf 9298276040563618513108)) (node (node (lf 46732801122309) (lf 138548129792016) (lf 46732801122309) (lf 46732801122309)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 130852890460196) (lf 1728715) (lf 1728715)) (lf 1139544861982818492)) (node (node (lf 352291) (lf 98966650126366) (lf 352291) (lf 352291)) (node (lf 680003) (lf 10403037198) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 127556503011396) (lf 7047258149) (lf 7047258149)) (lf 3522863))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 13690847308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 134149546344456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449927759)) (node (node (lf 25840603750411) (lf 864780749256523806) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 9150593953745941037086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 114359142055956) (lf 64327135158341) (lf 64327135158341)) (lf 136905775538391)) (node (node (lf 10256777031044682629126) (lf 1008885487810969616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548349) (lf 1116992771199713334) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 7674737338654227218470) (lf 16980353229) (lf 16980353229)) (lf 138555109933248)) (node (node (lf 1026919682161262724) (lf 13422362664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 1044926383417786406) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 135253889826896) (lf 7986815079) (lf 7986815079)) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 10940039198) (lf 40134925950983) (lf 40134925950983)) (node (lf 131403384971407) (lf 136353804124246) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 101164465455116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 9346855575561) (lf 107214463942708) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 918839882200645672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 936845489583292438) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 118209782210711) (lf 810727102998806544) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818524) (lf 1107986675215024184) (lf 193520556818524) (lf 193520556818524)) (lf 3293449)) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 15838961772) (lf 127007083520135) (lf 127007083520135)) (lf 15503777959) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 105564793733166) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 792710509358055432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047028777)) (node (node (lf 9740205152083120300038) (lf 11544059948) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781442908838841073806) (lf 783713199668396062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 9076734909961325903884) (lf 44535523106831) (lf 44535523106831)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 105564055650368) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 1135019264605519912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 8560172038198548529174) (lf 135804116164807) (lf 135804116164807)) (lf 13872496543863466164280)) (node (node (lf 1237129) (lf 7084369458605781860368) (lf 1237129) (lf 1237129)) (node (lf 12953575607) (lf 9298167931624653324364) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 1044949474571255888) (lf 1843423) (lf 1843423)) (lf 3490065))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 8560027915313891016712) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059)) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9150368773764572102686) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412305) (lf 8560036925811680657422) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576181)) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 819750794927980590) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 1098975077108449316) (lf 761883) (lf 761883)) (lf 1007723)) (node (node (lf 12819095695) (lf 963849490866487312) (lf 12819095695) (lf 12819095695)) (node (lf 12953575601) (lf 10402988040) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 114361557975096) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3342711) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 117660629778496) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 8560117987306438590472) (lf 13758980235) (lf 13758980235)) (lf 139104127590573)) (node (node (lf 918813498284261508) (lf 16644333688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 129751902421006) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 117110136283283) (lf 6715326490739862650896) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 1116991671688085556) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 891809494383247398) (lf 6510321749) (lf 6510321749)) (lf 1958079)) (node (node (lf 1466531) (lf 10603839518) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 96767426347030) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9003074065242245660740) (lf 15906709733) (lf 15906709733)) (lf 3211577))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 138552156323916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 6789041407241773760524) (lf 112713566560397) (lf 112713566560397)) (lf 16040911023)) (node (node (lf 96216999387275) (lf 95668450738216) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772698647) (lf 864786790262095912) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 6125057705276382412822) (lf 134704470319301) (lf 134704470319301)) (lf 136905775440087)) (node (node (lf 10671546503) (lf 774698305979777040) (lf 10671546503) (lf 10671546503)) (node (lf 8389107765) (lf 918839882334961728) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 127554489745446) (lf 6510338079) (lf 6510338079)) (lf 3260675)) (node (node (lf 30239724199943) (lf 15033172008) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 1441947) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 130857722298476) (lf 7986798663) (lf 7986798663)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 116559910174766) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 8781280757807751200776) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593)) (node (node (lf 9731907717) (lf 11677491246) (lf 9731907717) (lf 9731907717)) (node (lf 106114751783085) (lf 86866653413406) (lf 106114751783085) (lf 106114751783085)) (node (lf 100948774286038799349235726) (lf 81373390077966) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157)) (node (node (lf 9731956873) (lf 963882483530252364) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 1117015860944044072) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 127553416003606) (lf 122609976533143) (lf 122609976533143)) (lf 16712130805)) (node (node (lf 1515657) (lf 7822239221555506102288) (lf 1515657) (lf 1515657)) (node (lf 12819292319) (lf 1117015860944044110) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 1107999869354557520) (lf 942183) (lf 942183)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7674593206973476683784) (lf 128106595131529) (lf 128106595131529)) (lf 1071986469458493610)) (node (node (lf 24740152582149) (lf 639043) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308920467) (lf 9150395795362336374814) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 1044931880103510030) (lf 53331750395921) (lf 53331750395921)) (lf 136905641205973)) (node (node (lf 14161191059) (lf 109960827043856) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 1008901980485697582) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827037) (lf 8707745998485074772004) (lf 1827037) (lf 1827037)) (lf 14020088513050675216444)) (node (node (lf 1843359) (lf 9298113855443775946768) (lf 1843359) (lf 1843359)) (node (lf 12953526449) (lf 738675560435449868) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 130854232637496) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 112163608428616) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 114358336749576) (lf 59928551710789) (lf 59928551710789)) (lf 1135037413930598572)) (node (node (lf 918828891648401540) (lf 16912769148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 1008893184392675358) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 90169885884436) (lf 16309199059) (lf 16309199059)) (lf 66528440148023)) (node (node (lf 117110136283269) (lf 9150296708473952649232) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 864791189248278582) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1098975077242667046) (lf 8389369941) (lf 8389369941)) (lf 2072801)) (node (node (lf 88255274414894044026257412) (lf 136350046027806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 891802896575283236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 129755660517446) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 107212047712272) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 16643981390) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960662733) (lf 90169349013516) (lf 130306960662733) (lf 130306960662733)) (lf 7449944145)) (node (node (lf 6420178585566483398790) (lf 1008900885470511148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 1008905279020367912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8560027923010472411158) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 14429642887) (lf 7084333429808762830864) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 963875879145553984) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 9003056034351061729318) (lf 15101321431) (lf 15101321431)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 891813891691561016) (lf 47834058006599) (lf 47834058006599)) (lf 16577798375) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 138550143057966) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259986953) (lf 6789041405042750504968) (lf 57729259986953) (lf 57729259986953)) (lf 1117020816129425608)) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 1134993975837786142) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 6125057700878335901710) (lf 1712209) (lf 1712209)) (lf 68727597867061)) (node (node (lf 11879456909) (lf 117660831105102) (lf 11879456909) (lf 11879456909)) (node (lf 35737953542185) (lf 810742496161595436) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 792724804888477732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712130745)) (node (node (lf 1269907) (lf 9297978747454954586128) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 698134917183275016) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 16510222454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 117659958689846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 828759097586679816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389501005)) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 8264961087021922041886) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 101164599672846) (lf 5436416017) (lf 5436416017)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 9298167915131978907694) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 114360215797796) (lf 1827027) (lf 1827027)) (lf 16980549821)) (node (node (lf 123158188507280) (lf 10603528222) (lf 123158188507280) (lf 123158188507280)) (node (lf 565315) (lf 738675560569667598) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 9076734907762302648328) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 25840603766799) (lf 783715955963707422) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 9150539910550412492830) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 101165002326036) (lf 16309182611) (lf 16309182611)) (lf 113038991888536552793096246)) (node (node (lf 47832446984211) (lf 864770297587630096) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466523) (lf 9298023804341949300790) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 8560118003799113007142) (lf 16980386013) (lf 16980386013)) (lf 1843393)) (node (node (lf 810742502000967812) (lf 12080021544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 96768164585510) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 89619861979152) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 136353669906516) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1062946278478807052) (lf 121509793800333) (lf 121509793800333)) (lf 202317522370640)) (node (node (lf 783713206245908614) (lf 819754099167117364) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135801968418967) (lf 100060793061416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 91269531746326) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577650871)) (node (node (lf 118209782145171) (lf 6715425569931664982032) (lf 118209782145171) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 9150539929242110165056) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826975) (lf 1062950678941237304) (lf 1826975) (lf 1826975)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 11543363628) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 13288824902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911015) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 3020251147) (lf 112162266251316) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 6125057697579801018376) (lf 57729796874249) (lf 57729796874249)) (lf 7315742795)) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 792724803412082702) (lf 53331750412361) (lf 53331750412361)) (lf 112434528969722038816768052)) (node (node (lf 14026940553) (lf 1135024766928781398) (lf 14026940553) (lf 14026940553)) (node (lf 11511308765289750364200) (lf 8265060173910305767468) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778333) (lf 9002758795676143108132) (lf 778333) (lf 778333)) (lf 16712016057)) (node (node (lf 10551960982613777399830) (lf 7527172381168909221904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 96767426232328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1071986465498316908) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1071953477465128968) (lf 1663051) (lf 1663051)) (lf 139104127639757)) (node (node (lf 112709673787525) (lf 15033172003) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 7896071241543333707806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 114358739402766) (lf 123159329734856) (lf 123159329734856)) (lf 9298276040563618513076)) (node (node (lf 1243039678052057092) (lf 711647908646338576) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516123) (lf 9150449850652492824628) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 134151425392676) (lf 1728667) (lf 1728667)) (lf 2023663)) (node (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1107970730014720014) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 116561923440716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 135249057988616) (lf 114912724082885) (lf 114912724082885)) (lf 7449927727)) (node (node (lf 43432789794827) (lf 89620801503262) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 9298167906335885885470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 127553281785876) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538359)) (node (node (lf 10256777044238822162438) (lf 1116971880478474256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 8265096208204882935862) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 108862791794726) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 13690830888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 101166881374235) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 129757942218856) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 10603749406) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 8707691942095406694412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395719213236274)) (node (node (lf 44531361898509) (lf 1116991674574110772) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 1008911876090232872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 11812388886) (lf 65426780905495) (lf 65426780905495)) (lf 66528440393833)) (node (node (lf 118209782145159) (lf 7822230214356251344912) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 9298276011418640646208) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 13154779204) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 15973179502) (lf 127008023044231) (lf 127008023044231)) (lf 1908841) (lf 3391829))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 109962840309806) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 6789032397843495747592) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66527500509225)) (node (node (lf 9740205152083120300036) (lf 11543273516) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959783715651726) (lf 810734797835272222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806735) (lf 127552744914956) (lf 61028331806735) (lf 61028331806735)) (lf 16577880243)) (node (node (lf 1225023080250834952) (lf 963877535526600768) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1515577) (lf 123151745400872) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8707745990788493377558) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988264583224)) (node (node (lf 1515671) (lf 7379517363785671557136) (lf 1515671) (lf 1515671)) (node (lf 12953575599) (lf 1008922871206674510) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1062963873080770640) (lf 15101305041) (lf 15101305041)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 136351522422836) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 9002749773083725561864) (lf 114912455614601) (lf 114912455614601)) (lf 16040943819)) (node (node (lf 1155085) (lf 13690830915) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 5436465169) (lf 828759097989333006) (lf 5436465169) (lf 5436465169)) (lf 134706483601589)) (node (node (lf 3422740499) (lf 98965710602256) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 101166076067876) (lf 778315) (lf 778315)) (lf 2072701)) (node (node (lf 8191210140077751713934) (lf 1116971880478785552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 9127813128) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 8560226100085774745656) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 107761266884616) (lf 15772246155) (lf 15772246155)) (lf 130307497500845)) (node (node (lf 7527046280383705464964) (lf 16643981379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 8265060166213724373022) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 130851414065166) (lf 5839167571) (lf 5839167571)) (lf 66528440377399)) (node (node (lf 12147925125) (lf 7084261372214724771856) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 9150593965840568942644) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 936845490657034278) (lf 6510321741) (lf 6510321741)) (lf 16577716415)) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 747687708499165220) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 114362497499206) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 14227767374) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 81373255860236) (lf 130305886871693) (lf 130305886871693)) (lf 131407344877742)) (node (node (lf 96216999387271) (lf 13086867496) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 954858784151683112) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 6789140491931134230550) (lf 117112149942421) (lf 117112149942421)) (lf 136905775440055)) (node (node (lf 12282224791) (lf 9150359758868735950864) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 8265060184905422045248) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 129753513033766) (lf 6376054863) (lf 6376054863)) (lf 3293443)) (node (node (lf 56628540203047) (lf 16643981352) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 127555161251944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 135255768875116) (lf 7986798631) (lf 7986798631)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 117659421818926) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 6051171642093026263048) (lf 40136939708425) (lf 40136939708425)) (lf 1117020816129425608)) (node (node (lf 13490004101) (lf 13087653934) (lf 13490004101) (lf 13490004101)) (node (lf 97318524526737) (lf 954849988058611742) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364581849158054887438) (lf 792716007318929422) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 66528306159701)) (node (node (lf 11879456911) (lf 1008918479804039244) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558569) (lf 1135043453861691432) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 129752439291926) (lf 135804116066455) (lf 135804116066455)) (lf 136905775554793)) (node (node (lf 101165137297544) (lf 7896026197850478526480) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564855) (lf 1135030259721961550) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 15570698344) (lf 843843) (lf 843843)) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 1941613)) (node (node (lf 42334217707533) (lf 1597518) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 9297969747952281223198) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 1071953477867782158) (lf 5436448785) (lf 5436448785)) (lf 136905641205941)) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 1116988373153202222) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 108862657576996) (lf 1810643) (lf 1810643)) (lf 14020088513050138345532)) (node (node (lf 1581201) (lf 8265105194513416765456) (lf 1581201) (lf 1581201)) (node (lf 1581241) (lf 828747552983023628) (lf 1581241) (lf 1581241)) (node (lf 1990851) (lf 134152767569976) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 13422411848) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 8560226073697495678984) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1116979577060179998) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 91269397528596) (lf 14295916691) (lf 14295916691)) (lf 13798705064518622167126)) (node (node (lf 954862087049461892) (lf 9297870661063897497616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 7822284278442500816950) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1107982276497424422) (lf 8389369933) (lf 8389369933)) (lf 2072769)) (node (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 11007123492) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 130855172161606) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221931) (lf 16912449614) (lf 131403519221931) (lf 131403519221931)) (node (lf 121510062301325) (lf 936845488912203788) (lf 121510062301325) (lf 121510062301325)) (lf 7315726417)) (node (node (lf 711647915559436422) (lf 1008913530458210348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 1116991671687872552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 9076536757075279380502) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135805995245751)) (node (node (lf 14429905047) (lf 7895990169053459496976) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 1008911876090347584) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 936849889374634040) (lf 1843423) (lf 1843423)) (lf 3482023)) (node (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630151028807) (lf 12349300792) (lf 56630151028807) (lf 56630151028807)) (lf 15638257863) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 100067638165556) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874309) (lf 8559928836122088685576) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093896)) (node (node (lf 1006739467) (lf 12214362166) (lf 1006739467) (lf 1006739467)) (node (lf 105564995960976) (lf 6715389548831227346974) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750412365) (lf 792723703900438542) (lf 53331750412365) (lf 53331750412365)) (lf 66528306044981)) (node (node (lf 14026940557) (lf 123158389325902) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023605) (lf 9297969755648862617644) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 6789149506826970382372) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905775456441)) (node (node (lf 1269899) (lf 7379562399781945344016) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 698136016694919176) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1062977067220303976) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 123157516910646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 936845488643768328) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389500973)) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 9150404802561591132190) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 107761669537806) (lf 6510223377) (lf 6510223377)) (lf 139104664330421)) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 8264961099116549947444) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 127554355527716) (lf 1827019) (lf 1827019)) (lf 16980484317)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 581699) (lf 828747553117241358) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 114362363281476) (lf 7852597349) (lf 7852597349)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 136352864600136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 127552476479496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449960527)) (node (node (lf 43432789811215) (lf 878297595452440606) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936804533563976614036) (lf 9298113863140357341214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 107762072190996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798705064517816729654)) (node (node (lf 47832447049751) (lf 79170072018960) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 8265060179407863906358) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 107763280150566) (lf 14832804045) (lf 14832804045)) (lf 16980582625)) (node (node (lf 1026919682631049378) (lf 12214255656) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 828753601303609382) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 107212048023568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 138552693194836) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1071953477733564428) (lf 130305886822541) (lf 130305886822541)) (lf 202317522337872)) (node (node (lf 783713206178758790) (lf 864790095440904244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 1008906378532012072) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 828759098526203926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135805189939383)) (node (node (lf 100615985488007) (lf 7084360451406527102992) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 9298113881832055013440) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1071957878195994680) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 1035927981531652258) (lf 116559775957036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 13959913552) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 12080234548) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077006856) (lf 792723703497785352) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 109412288176133265261412394)) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 9150359766565317345310) (lf 3691405331) (lf 3691405331)) (node (lf 5436465225) (lf 7305658328797149446158) (lf 5436465225) (lf 5436465225)) (lf 136905641320661)) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 106115288719541) (lf 1008900880974069804) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 828759099465728036) (lf 761939) (lf 761939)) (lf 1121531563521933496)) (node (node (lf 10551960982613777399822) (lf 900799095546380304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 828747552714588168) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 1099009162774216814) (lf 1876131) (lf 1876131)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3211639) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 1098975075229401096) (lf 5302231115) (lf 5302231115)) (lf 139104127639725)) (node (node (lf 112711552868493) (lf 15033720928) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 8265006123018195828766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912656949392) (lf 8781587005880947834894) (lf 114912656949392) (lf 114912656949392)) (lf 9298276040563618382004)) (node (node (lf 10182981059645083369476) (lf 6346391609265000529936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007679) (lf 9298023803242437673012) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 135250937036836) (lf 1663131) (lf 1663131)) (lf 2023647)) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 10403086356) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 130855037943876) (lf 7852564549) (lf 7852564549)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 8707908112678497615880) (lf 130306155323595) (lf 130306155323595)) (lf 7449731119)) (node (node (lf 43432789794823) (lf 107212987547678) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 9298275992726942973982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879364) (lf 129752305074196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712130791)) (node (node (lf 10671546515) (lf 1134986279256391696) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 9150593966940080570422) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 114360350015526) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 1368103) (lf 639016) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 101166882185272) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 130857453863016) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 13087522846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131404458745999) (lf 136354475212896) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 107761535320076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691)) (node (node (lf 44531361898505) (lf 1135006073083625524) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 1116998268757737512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1107982275423682582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528440393785)) (node (node (lf 7896026205551422750854) (lf 8264952072126085890064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1008918473160114252) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 936857585956028486) (lf 193520556818512) (lf 193520556818512)) (lf 3293453)) (node (node (lf 31338833174565) (lf 138550008840236) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 16375832692) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8121032805) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p27576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae43d38840847b092411e83589df720343d64ef98a6e11e277bc64d0a3316a435d45178a2e14d428c4e5d80ea397277ac4cb0a293bce33f85d30b653bbe777815c9c0f0ef47034ef1807e3b42777c7910fd13bb62f284fd07e51dee406877a860717dc034840486030c041a683028b7706dc2dd4c778d760a9c3294841837231da3c0c8410f0131de2ef805d03d50ffe1df83fe962f06e409282e503d60574417c7ab0f2320bc3c842e180de100a16ec2e1068e0b72400c075100120fe0b485730a291b3e2ca86cf103e214441f4b13962e2cfc1b38b12962f0d841ae835f162d31ce0df804103a92a161be85651d451b0e06b80d915091afe6398c6f0cda31da329c6c30b361afa328c6530b321942775c4b90aa6120a3dac8370f692dde34a869916ed3ba610d82689dcf175c0ee44e789ce15023b5c4a70ed53b9604c80c29dc719fc35e4ee18cfe174c35e4edf87160bea76ec5b1004d3b6e7698dd29db3173c23b86529daf129c25b84af16fd19a66eb8dd30cd2375276ac5cf1c613b4e6ec87031b4936266c38d890cd236120fec5f903f939ce1c38e72909303c4110809904b51f0642487c09da302640624ecf832e0312766c4cd0d153b2e04c80ee9d633ac46c240f581ea363a764c1c30442009a763c2e703d53b1600d85b29d8717a41f8c3b707e13b066f487031b6120f6417883c9d7f0a8c1ac4ebd8dfe36a240ec1c10bea16ca3bbc81d0eed3aee75d89830d2625f275dc6950d3226b275cc1bf0b651de64288778904f207441347e38fc6213c3bb4e8b80323a2a75bc3931d6b087c1404eb389be1ffe42c88490ffd380e3908e029d63362c37e8d8c9d5f17ac308484790b21c1c3b6c76d108d3ab61b0872a9d57152439443cb876a0f2a754c5330a7e11ea395c7210e553a9e39083650e551f0e333821f06b11a0634085408b770ad42dd803303951e9e18e87a7109e1f0a752c21f013e03b222cc43f0a8e1162066c1690ae6069a064c0c900220332751ce850af53a862ab83cf08f53a7e0c8838301c2067a744c37b1d113a7635986a30b653a6e1b3863b0e5d3a661b085490ac23a5e2be8e85873e39e640b88190fa939ce10f828d050d39162a285789ab71564354873a9a8b153c31a8e0299f3140c401879899e7011c1f147638ef21d8600687630ec132463138448880f01cc1df850f0bee101a07acd710e02365202ac3930e91013607a8051009a01540298cf319f2013c648827101f20ec414b404d80a6013407a8e84997317ec64fc1c103f101362fd81c1009a07e464f827101ea01440278c92993f03d40288cfc81eb040407c805300aa013c0268e45193e32e46bf8d5b034603d264fce4500a601540278e79193e39cc6a244e989ca13a42a04e7f8aee06d273cce451cfe39e274ac1c10be207e273fc04d01f2068c73f80f584e203d273fce451cfd3a2e00f80ee9c8b391408080531d16357a749c5c70c213a4615583589d1f155c23f4e8b9c8a014c0278ca31d1639ce1d88e729d1b0a8c17e4e7381f2068c7394e8b9c8a014c6a44e8986c20e7a743cda51ba61c046ed47c58f461f12722c04d1c8a17ec1df816f080d32d66648cc30e0232d2742c05119e93a0e1de81bf0092009a740c4cb0a810b4e16382d306b139fe02a8d809c8b0134722478b90a21e2a73ec369036939ee2eb804907c91f7e40687de83eb07040fa47a390a21e8a73cc055009e32ea73bc1a301e539d62f78e6e814b065c0524e738b1606d2738c0a101dd10061df84009cdf0efc2014e6d8be617ec1414e6381f206d272ec3bf1cc51e5672e87949cd71234734c76f0f351dd63ba879483f707040fd47298e421ca2733ce4b10a539960fe85f50bf21d22731c5fb080539862fc81fa9cbf07040fe47f58fea3976430880e9cb7050c0a480269cb316a435e4e578aae13c272ac3bf080d394e721857c9ca30efc2fd84069c9f07042fd81fc9c9b154c25c847a9c7716e471d4e4b90c21fd2724c55308f5391e42887dc9c8b0704400c5fb03f51fde43088008edf1dbc3fb47b390ae1eca3bac775101e15f2721cdff1021200e3b688029c831f7c40687a49c7f156c2404e3d86d638a271dc5bd0cf138e60c9819701dd38de34a83650e5938d63018e338392348a718c6210c99186610f82828c2f185c2cb86189c5f05341ee84f8906b1dbc41a4e2d86a60a2a715c1c3038a0d62714c21f04b1389e22285409c4b0dcc324873a9c47180c33b4e2180c6024c00880ee9c3f01ac0774e0986f2382270ec76f0f06040a70dc85507351e163ea81030ee31dc43c24e198f9e1ef642b87bc9c2f0f041e185409c2b131c2704e138182073c12d4e019c0219e2708c2a31c15383e1b08a589c1b035c2b58dfa9c17087c1b783589beb1c8418b869507361cac42acdff0f9d1dae39083670c6e19d441888330eea1dac3fa88550e5e14746fa4e09853a0bc2703c5d307cd207642787a681e703cc00b80f48faf1f341cd47738ee61f5a3ddc7730f751d7e3af881d0b291ede43087b69c0b132c2794e038cea1cbc700c8331bff215c42a4dfd80c603ba6fdc19106fa0e7c0cf8df98f9a37de43087948f3b20643ce4df58a4212426f9c36f04a937c625183a38ac615f21d0c3a3065e0e826f7c1910aca0df40ce4ded8cbe19da2c0c44308f115fe2c0851d0afd37ae31683570a81) (q (ReplayFast.packedGroup 6 0x7b479b8768876b0f2c1da85bd0b7e136469c8d3d049a1c6477b4875885234ba430c5f31ca9210602e8f0c9057154427845b98aa611e2063c44b089e031c1268d38810b16e40428d3f0e7a19b469d4303828a04d215cc5bf079904461a2830481b7326415c8e2f105606241818111031a00e47798d2f00b60edc69a8841199a349c68c812503720b941f885e90fd21fb43c887af02b207b413080db1a761da479480350b9234aa420c18519d520ae4158067060600e408880929057063471782b9030a326469a8d2719d63c9c68c8ebd05ca2104697474785ca210215ccd35105632641818f030072061469a81111c5e21842e483e707ca155c2328ef3096a0ae2272cb2b02ae2c9215ccd3510c217240c68d270312139416e82b903663ca4693886110f234c43898ce485731d1c24e848512fe332c15c8d328e8f25ec66682b91a7913962728ec30b0a21d443085c91e52218443c85ed10461c3c33f87470c5a1be41a982fa99cb25ec4d383171331215e15481348c2b215c68f4303993234d430a882b060631ac77d43039a6a185441583031df520de033884e860734d430a882b030a01a41818405031a339402b8d2b1a6e34fc68c88371a4d33966768ce719d233bc67285b900b2021241bc5b9010920ae41b8069105634ac20b8d368c2b326471786151a6a3bee77d8f27890a34ba77dcc6d01fa267c08d8d209de7019c0494ebd9a4e34dc71bc2071a3134c624384851a6138be03484008c2b185464c4c6b80d220aa30acebd00ce01a40448e370b9206147948d3518da03f40c4818d18d621e42f6870f0c2921e669383011a5e121468c8e2f131521d643a849d10f13af675e8d209ddb15d40d34c6b9a4e0b74635848518da333469e80fd1dd931ae6358ccb1a6234cc07e84871ddb0ae44bd4ec3979e150275ec03d1e4d38de69a8e3700d2218274dc445014939965e685409c6f34d420088609c5f0b941738cee9c1337dc0ce48419d863bec4204d458ea2185a430cd2f082234da42bcd23040e3452427c273107717d464f48379a5e102c69544058bf61012415c5ef080920a63908d44810b177c042482583823992029c2e700a5208e1de8ef290430edc77648198dfa3af240bc7211d35116624b84588793155c717419f8322067a0e6c1b70399072e0db81ca876b0ed41e4480d861238220d0c191034106760c8819c833706440cd41ed837207b21f9c3b707e507a60dc81e88fb31c8471b472d8e421cb21fac3b707e91cbe390872e8ef31c343bc479f8fb21e7a3c3c7d90f0d1f2640c87c88f97206440b47698f961da23b3c80d0ecd1e4e40687928eff20343bf461f906e187a3f9c8370fe51fbe41b87ee8f6320dc3d84783906e1e0a405c85710151d9642b87648687215c1a147f190ae1fc233ec8610cf914ae430852a8f7f21843df475d909e1d7233ec83b0cf9187e415861e901720a430f4595904a1652404c8230b29201e41085948a57201c29547c9901614aa3b2c8090a550d0e3e48342801b1d94006475d8eba00323b3c76700191da63b4800c9def1cc42e68ef687e317a4030848507e13cfe2f983fe9e43016c790484180c22102181c3bf06050b861df82e09dcf06fc7734ec380c23b0a066c193019932461e08c909d3f15ac74f45bb841a16ea679c3bd19e504d60ca81348457070c11541f7838207da224c3c1089107760df81dc83b706fc0ed41d7837e075a0ecc1bf03b10f8e1de83e287d30ef41f44405877e1012157c1c5055d135e1e184d683ab06fc0ea41a78326069a1f2c3bd07c90f861de83e09d2b01b474a4e4f80ea393a73dc3bd1cf538962ad8e249e7b0d4c1a782fc83f3009c2d281f89e77132c2884e7782be009a086c10d1ced097603381c104e207e212bc2570692097279cc4231cdd3cde06d81589e6b17dc7374f3380d239ba798c5f31cdd3cbe310864a9e07173c7814e11871638423d7c7cb0f5d3c361038f0c904f111423f47a78ae20152304c2070f4d02161038701010a209c3044e6189be20443fec8570ff913ae096854089cf13ac27342f980e2070417c8e60879b0ed41e641eb837207aa786c1b90bbe3c32796c37106b107f603881c105f207f23bcc5cd0ef13cae0378e549e17188c2a04b1780ea3942285c50b1e15214602e8b168dff155c2794053840a014c2f386ff10a13ca62f586129e4f046c04947c790c21f1c1a14f2587560a62791c36f05bd04fe15c84dd027d3c862f0848907e13c7e2d486669e3b01742f38b1688070efc2f78429080520060e0880090a3021433d86d58daa21443d744f98dd20c0227ac4f50a5e13e278dc6e90a2d0f9e1de83e69e3317b43084f178a7614dc2884f1586a60a0230ac42d0c293c4e0ae87db0f1b213c3c64f0d85ca07aa781c3bd00863c323f5c7eb1e061b52042c1b901093c46092815c9d2b09c474a4f0f8b4a169c0134efb9df61faa786c47707c911d623a84650a813c2e28285409e131b642d94f0785e60bdc1ac4f058842184a428c7cb1089207e428881f0b293c0e40688429d8f17bc21086158b921852369c6d30101021e2e28610810b179c7634001810a00040434f018c42199a3eec5eb0ccd146628c864a8ef319fc39886ba8daf089c1ac46d38ef21f722c6c6d70b1a1b4a77fc1b90bce0bac0f54efd8be21842420c1b90bd207aa3d3c2e50e06) (ReplayFast.packedGroup 6 0x6140c48aa11ff6063429c853d17de139421784290a262f045fa8197032a019c0e08027031a2f945df834b06aa403c41b8e9517860b5c5fe8bbb056a122447d4bc3a01e3a540014bc197b207fc5f2900f179d13960c68ffb17de404c779809300c601a45ec8bc10a7214f4289818d06aa0d4417d81ff17ca17141ab83510326403c7948bcd176a0a2c2728bd297832f0c0ff8bc5201e2f02809c11b17c93fee0c690131ff62fba809c5c50be2023c3094ffb80762f3c0ff8bd895432fe45f2900f179e08347fd44e584c212242728aa0a0231c5c78c500f80763f0a806c195032e16ac2d680269f87091c7e14f278baa3c9a767c04308d63b3a805c039012540260ca8197038201d4013500784ee03ca65cc271197140160878be49973065c0c9806d01ed2ee620d8bf2976301d465c4ba184662e5e3da87d2972b2e5c5ca80fb01fa2e825cacb9501fe2ec25d5c0d913892e5e5cb8bab02022ee2801c19303693fe65ea820917cd1f5e6fb87d6903b18842fa835106aa17147fc8085103a1b7417f50018b8a184a7ffc6e10a213ff62f488509ff706345f747dd8c421f727fcc1c10e3717141aa853d0c4202142d9871b0e2e1a2a72cce590c990ae615c8bbe9fdb0d2c1aa85f10c223d647f681fb0d56011419182da9fef2fd42078bf2800300ac0004ff58c4220727f9c3bd077e10da7f8c1cf04a53b760ca81970b5e3b72787c195032e3c3a7f7c5651fa501460288f109fdb06540cb81d9037e16740134feb86fa0e727f4c5fb00ea3d22167c2cf03ad3f9e2e785cd09dd1f063e087d09fcb189c2a0417382e605e40134fe38d4a1ad42d9468f8d8e1a3c3834fe18b46165c3604fdf887610cc2f78e549fbb035c252819f1fb71e542bf4fd98afe040c7ebc78710353f5629d85370a293f4e0cf82398f2a15ea11ac239066608d27e8c7211fa10a263bb81ea850b0a241a78284902f151c72988169fa31f243974fc58dea3f127e7cedf004d3e0618b8f809f9b35e47b18d1e9f9717e40fb4fc98a921f6271ac4d302690eb60e483190c0638d41d68d289f8f01b40fa4fc582de0bfa7e1c5d103b11eee13487bb09213f062a7872e9f7f1a1426b479d8f3a09a23dcc5d103ad1e763ce87b89f7b07841314fbb86820af27dcc7b704d13ede0eb85d50ba21cea7dac21b046d116e21f845a9f671b14182456f8ade1d2276fc1ef1dbd3ec63b388089f5f0d9434d872c90971f2c42540b5817602d27d6c21f051e0e4c1434fab862a0e6a7d4c05b060102d605a80269f4f14dc23f4fa58b9e0f9a3e4c7c910b93e8e70d872c9f430e6c7cfc8550e5d3e7629d847e88af10fc22b4f9b829613ca0d0c3810ad2055c36681a105e23e663e087989f2f174c1f24f958bea07da7c9c4cf02693e461008d4a9f1f1dcc4264f8d8ad603840d04f8b84a617440ed4f898c0619e27c3ce010e513e1641a86769f07132c2894f818d321c1a7bfc1e105dd3df61898d729ef710fc2484f7980da009a7bbc4af10513dd605f82589ee739a42484f718bee0ffa7b7c35304a93db626584ee9ed71534349872c9ed30a743e34f678be207da3ddc7bb0ff121663b688589ecb17dc7994f638baa075a7b0c4490a813d7e2e686bd1ebb16a43254f5b808a07527acc5cb03ad3d5e03984009eab1e0c3cd4f538b963af601d81d898d710a4635431d9d7a0adc18e4dc58b8e17246e24f518bd207a2796c6c10d760a8c79640018002020a69dc5c70bd634ea7a7c06f1e610ae626e82b885a7004404f82d303b5016e036805a9e3f168c78f4f4d8f9a0e7a782c5c91e093c862eb8f209e971a0c1574f498bae012443c4f47993e38440fd4f4580860f8a7a1c5d700920fa2648c09d19213d063e7839c8c5318a41154f378b5216643604001809a0002793c2cf03b53c8602483e68fc717243f14f0d82163b92166c2cd03b53af615b8ebc9e07171c38c860e9df701cc73a4ec38b860f2a75ec5c1039539460a582da9a7f110c31647c585460bfa18ec7c5063934ee38c86108fc710841f24081805603ec0278f210fc60202699c5d503b534c6151838b05fd33be296851499db165c7374ce986de38a2673c0bf01b5332e0a58e049933058c09a4c6d8076019c4bf4b2b8b960762592c5eb0c1d25fe2f885cb10f307ec64f81db1c22076243ac5d703b520ee1a782588fcf10bc30947818bae076226cc24503b1100e0348402890b00ec0ea448380d210a4049447d807a10b404943b58f42072a06dc47d0a62120a02dc27d107501661d881b48007326402c848500ce036c2168189000621d402d84091a5634d407e84af1a7633346908c6d1e4200d43f28e470769016e32a84d8800734d402d80db090a10b402c84091a56000c69047658af61d94408474785460b5a242c05900ce34d469b866d09b1044e2fc8c9e81c70aac76640c7844e16ca02dc05900ce3944697400380ce17c464f825f00b6121426c8f210fca1f9c723878101c60254001809718da00e408980c707691366690884f1a750fc62d0864a813718a404d822a810b17ac04340599932346406d8059085a10a42048d351a5e0fc4695405981b634d4204818d030a346402c84851d7a349c3a38cea80b3063420480591a4e34dc0428d2f084634aa1f8c3f10fda1ebc3f487910bd20edc02c81b9031a06140c48d2719d633341728035024a))) (q (q (ReplayFast.packedGroup 6 0x87c1c981930aea4074708870d0e261304816906709ce0b74123904e8a6f3ae410f836f06c214dc0e8825b0eb61abc16c82dd0546416c822839f0f9a1f3c6fb8dff20ca1e9c4748569033a055c51b47a78dc21e9a474cf51170114de75c836f0eb614dc29e83550a6614e429f8deb00aa1b8c38688e905b206fc5df45378726087c1b783611c22382c71588e9054a411c822839f0f9a1f3c6fb8dff20ca14dc5df80550abe15c44874537843e0dbc2d0862d0a7614c429b844700aa130438986e10e1a40b482883e9018a3b1427950478726407438986df0dc22efc31684470982414401380eb20c1243e0cf819d208e035c0ab8b8a91d30d84481890f11d23d4442a8bdaa0cf1304816905107d141967a88ac69f8b0d8448b8fc511c5418e1528026a0af074430686af1de13e167c287d29d733ae410f836f0726415c2ce859f0c8e074412a825b04ee030405c81b50aea069c73b90618aea05940d350578cc619941c990031186417275cc6630cca0e4c3ad873d0caa0dbc82b90611a76183482e853d06aa1a2c75c82d8a0c3400c82e905f8d5e1c7a82cc57520b141761b78e0b1c560a9c2d9505786c2415a82dc03f072615d476890598302069a82bc917121e129c41450558aae0f3c7aa84ee8f3b3a7c1c1879ca0a7153c53050178de6405a828d02d001e00f472a84388ee31dc43ea504f850640fc143504da04e2892115c443088a08aa342c0550a8217dc34285050df1412e021843a818f38ac0638358a0930a6c1a982ef03be0a2a823cb5901ae2ad2822c37d06f22ad2821c04116552c9e1bd8b26a0831e0421b503f80da07ea593c379164d40f60c38bbaa0770a9c1ac50399666035456d50378b36165c37c50359dce0b7a819c3591c56088c2d94b2da0662cb406b8aa2a067035406c8acc960f088407846c38d862c1a818c6850b6540be0318bbaa05b10ec21880691ca940ae03381f4a0531e0c3d88107042e029c0e3825aa04f0cac3ad5025879e11e2811c09f0455408606b856b033d407e1608358a03b15d41ca8748a0372c2c570854d0c6e1cba80cc6650b65405e37685b2a02b195433b5013815e040a807c2231a7d40261bc8e1a9ff715a40cf4fed86fa067a7eec4a70ce93f1606b8dfa9f83198c69f4fbb8ee60e7a7d7c38d06b13ea6111862c9f370c1c1d044d9808213627bcc1570ad20672700c635095e38047a84f558a7611e27a8c6351f813d261e78f09829613d2782c2a302ce0bfa778c3d10bb13bb61e784f49dcf0d4c12d4ec5858a096a373c25704b6087c14b46dd8dba1b9c2d94ec38f6e1f32169c19705a53b062b18fdc8e4b15142704723871e3f1233ec7230cf9187e392861e90171c944054ea7806e3b0a74ac0611ea137162e28dc49ccb15347d74df58bde3c126d7c5cb03b5208602f882099f30d846fa4bb99c363a9a37ecec10dfa1c046d74bb38ba22ee2164c2c9176532e61df90088f0301243c0440580ea101264bc0491dcd2ffe2a384ab0af92ff67dd823097eb1dcc7444bf186be0e625f7c56502ae140c6f7851f04712fb61c682a302ce0c8417f86e30eb52f9e67c819c97b70c3c1d04bd98aea0e543a4832702ce3ea45dd4bd7833e3d540824bd38d623e6a5e8ce790af92f3e0b3838d05f52f36141828701323de25e5c36f1ede0b625e4c3611ed52f1e2578102977f1b7c7844bbb872a3bb25dcc04104a20772239c46308e615025dbc10b1de106960d2839301e52ed62b58e6b03352ece0958f4a975b17e40fd4ba980ce17e47a44b9f982632b41048c9c9733325c64e8201182513960ca819709c914662e685189543061428a48fb803a3b1240ec10b1d951c6e32580c10c9913960df8041004d122637a851a8697394c397408181022f92167cbe704222f7a15ccbd5040a2f7a0ebc04109c904662e2811881972f545e48201173902065fd82b906a214e404080cb0caa1d2208cc71d0c21020604085c5091217b4808861117321c3c7e18045059d032e040848917fa0214065871d1731032e2f586210b8a0d2c1aa81bf1f86091c022801503ae193438d8fe305b502060408bfd0be2213c139801d00e220740fb40819542102465c8b9f01963f0c02086d3001e2f1c754842517662eec0408bf4819717142f88611154232e45cf81192022032c03a88010dd23952065c409091214fc29c85330a7a032c5d64119979e14e42f8853d023201d44008e5508e305bc28a411989122a840658b9f041617142f88611081232e438e8ba88197065c1268471023210cc0218477019511c612688fb0192010c2388432975f1c4c3084bad9752082c5da8e6501022eb25d4cbb717da02045d74b9f89122e92369c0491f850b3e244834b06aa2e6416d82471eb10ae65fd848905722e945fc820917b10ae65fd8ba90ba2091c5cf82cf1f86012402280290082122465c8ba51776013c5fc8bf317662ffc5dc80fb0da60ae25d4c489174a2fe41078bce973f12245d28bf904222fba5cdcbbf17522e6c1038b9e978f091c2e88fed0ca12e665e38b99173607fc5cf48fb832e23ea5e0cbcd17822ea25e1c6f506092efe5df8bc2978f2f2c1058205178d2f2e5eb820117952f365e68bdb04022f425e6c209041e2f1a5e1cbf104122f5a5e0cb9b04062e625dfc211040a2f6a550c5f1200123ee12680c289cb174412881d88913) (ReplayFast.packedGroup 6 0xc84151837101f206d40fec38b0326059c5e7835904f22eea0f3c1e5213a03e40da838f06420a8c1b880f90326059c5e783591776027c83641e583ca07f43ad8371060e03e41d087d30fa220d43b681e714fe27ec4f281b50c060c1c2ba8a6b094e3e2433b862f0c72195453080550ab61b1439d868d0e09079e18383a10fa61f343df8df701f229fc51b8379036a2794301839320e6087c41a878306e20c1c07c81930aea382c535829b0582079c25384c11f1219dc69a862f0caa40a402a82010d8a0bba0fec1e503fa41343ad839301f2400c1d087cf0fa61ecc3c18a7f18fa3ec40da855b11860dc41c98e2b13ca2c9c30183591ae6089c822873b0c862b82822cfe31a7617b480e4fb181f20a6263ec9fb01f2032453084af0c7202bc63e8235020606d439881c7019e416416e4b2786e20e4c1a982a70462413c33185b31fc6190c39d42318726199414182158bf240720fec1e5072641cc3ad80f914fe28dc1bc83110742400c3e687d30fa2382c6fb87bf0eda279441a8783117e230c07c860303ce298425786770caa06d41c9901d0d8a41243828b5d0d1a41c20f3c21f06de3894163906120a1079610a8b2703ca0c1c83487cd146e28444f28b2701f206d43db81e1030e2eec067904483cb1d6c1b880f9052a2c9c45e88c114fe28dc50889fb06220d7c10d906917ba2f845ef87cd0f9e06d43db87c70f6615d41ca829b053e0a840fe83591a8642140f381e5038e08c411980a9015a18c43198fb0a1371adc7764263872a15d40fecf9503fa407210ac0f921460a5c183836f164e1d6c1d087cd0fa61edc3c187b114fe28dc50889e503c2180c10a8213038e429c0da88c304c62984257909b0205098e324825504ae08640608263019e4282853c0a701f6094c10c8262a14703e453f8a370622428a830c395117e230c324825b014e02e4060802720c2033c53584a7020542161ca821906a60b5c82c80cf210a09a2851ca11146e0a5c85189e4a14b096c39882dca14707843018d431ece35ca850c39520c22eec0af8ec8a13f0d3c12d509d8a6e2a02834cbf113f541161358f7f17db1954362901c8a6f03e439382b10a6e2fb4190832b13ca295483490452137033c81e509782fe063a75cc37d20412fb639390971d722fb44e54eb986c23ae284bc0f90e4e0ac429b80f914aa130c1b08a37096a425c4f2508d82da0fe428b5045a08a0d8451b8a55139629ac06b908ca13314bc29d8480a11b2794250908ca0d301f453584a1020a1e0c3e990690741425e03e80f906f20c3c8468c41019e42560c28bbb0369424e0e290629f4f14b47d3509184460d62847c36f03a21abc16c508d861e01f41cc87718ee20412845c3611e9939de0b28e76a113018c04950878c6e086c11950858cbe29aa841c36f06b20b5c0e78ec8a103074435782dc9c3b38743cd507f82be3e4a83ec4a107da123283dc1511de941e61cc90779bf206727bfc7bf0f6e07841878f7ea0eb0e0c0cf5073832a0a947054b5d81d62d72838c1cf028e0b72837cca71f8e350a836c06d01e14136836904d161941b618d830f16bd3dfe7bf834104c541ae3468f48a0d30c6c53f5067839e3b42832c68d0e59417e053847ea0b701b464f50578d760b6a828c9cb204229aa826c31115ed40962ab90249e9b37dc7a6501b85ba3f163c084f4954737e40cf45378a6e1d6a48bc37b06fa2a8a476c62104a920961b78353058a094a29bc537209a3f1414b88ec83fb07f4412806d177523b648b86e30dbe07dc4764fc5944a413429b87450e7a3f1414b8f9511db28dc50888ed13c93f1615182ff05fa3e162fa8f4780e2327a476c1e1061e350a29bc75b11da28948268537122d3ae67068a6a8a6f14dc0da4b1f86a60d241ab80c69637129c08245378dc61b7c386873f0a6e2c6c14c8b1e977f0d4c1a482d896bb03a40134b1f87262c7c827859f0b3a0d4c1a4822505b60b640228141004d2c7e0758b1f034d2c6e29b8b1a963f0a1c1a9834903020b6a58dc29916352c7621c8469086d2c6e37186df0e1a0e4c827835306922b8248bd01d036923b6476875a921f0a9c34548ed944a413439e88ed1207183482f48ed944a413439e890f0cc6199432a8537122e23b4481871e95c30b6416d804503b1240e1b085fd1e92240c31b8673106620e46ff877320361cbc5ed854d16b9240e58f8b1b15c2129c7c28bda91db0d8434686a111da18dc39588bf10be16cc3b9890311df0de41cf48ed91da23bc2d9491797da06d2487c6550a6e0d8432884c11dae20a458e86370532361a36cc637163914de75c85370eb60dbc36c89170c8e19043178361121e182c36f80550a723844822839f0f9e37fc395868d0e3d245e32386410f4e0e4c0c98575203a38ac38986df177e0ef470b846d20591b6682b83610db2087c7e0890f0c161b7c02a85391c2241141cf87cf1bfe1c7c34686b10e5a1534539490f922e0e4c48780550e1a3d1a48bc8e31f8a15ac48b4f4786de0e4c82e8bbf06aa06fc16c490f8a72157c7e2905c8db3087c7e0836f0726064c80e8e111c561c4c36f86d9177e23ec4818ff3122e0de403c84a7073e3d1c3e9828b0f06033c08248e9894e3e2229bceb90a6e1d6c47485970b9e171448750478e5e2e067dd885e921f1e9c260902c91d33ae429b875b0c96168431181b50f4e)) (q (ReplayFast.packedGroup 6 0xa7415e510d87161862885c4d50d1504ae097812b031d442600f80130189441e3548e24a1bf0a7418490dea20b0d947a8449b887e126c248510380720312880c2a905fd43fe18b839ca1fb1b3440650fb86120c445a350f9862e2d7a3c2c785074143de23984eea093059c5dd46978c5e1a3439d4691871e41222cac6910d2e1652135c68d04d543d600780f09d4b0e3475250f386f62fc2878c2770529027e13d809e9aeb35e46ba8e598b9a39625ecc6e317b143be2e890ee9e7b0aa41ac4daf843e38a412a80411b5d09b61368f3ca1df00ec0ed426b838e0af2133c26b0676099a876c3db219943ae2e386110b461af2874c5cb04ad439e41a8e22a1cb42cc29d8ea0a1c7130c69a46ad8d5a1a7c21a4f7987023de2870c5970d793e660af82ae90eb012443a42f182ae15a41788f990339437e1cc8e190579437686e8b37062a2d4286ec30b061e2cea86dc6ad0b6534ce12c8255008234ca86cc3c3077a13ba855c041007e0b5a63ccc79188203ec659501986be08ca21ac663203108de1af823683cb079485540639d9601bc0318434a04f0dc4813873aa1af32f464180fb1899435616d804505b107963a781e4a1a7008c00a80c2a1a30dc435b85590e75433e0c490ca829b0f740a68e56a19b155c240853b09ed432e3da803b05ad3a9e2048ea6a193168c30841e5a1560ec40f250c787ee10e2862c3790731430e2e585c705b90796855832903c943062d485a10df142e626590b3879e395a857c5cd0c9942b62fc86f8a153070c0e08282a14f15c43a44fcf850e0a0c0368eca9c73083c61a47b585ae40bc0ec479d80c63b2a0f2d0ab15021d4c0f282a306d229fc3ce868d0d260b6c0a58a728f3b38e41b381e505461e741c383690c6e22fc4618be50e560d6442d8219044a1ed411981c705ae051c0c081411f9d420e2658557079e13ba0f2c1e51501387606b84a71c3a3a020f2c1e5146e1d4c53f8e390c6e279418986031aea35cc2e2861102ef1684326417182ee05c4013506f980a01c41404e8187024082637c03f00820b72602c287050217d40fd46298aae3a0204fc09f0c511b0e60286c301f603fc637506189a6150281cc35f073d1ba61c686e8a05f0b5c2ea82da9f5f0a8c7d7502b84361d8a809c49b2025409e16c85d115c108ae1158358965b01e4082479da15606ac50881e513f6086c4e58b2d0f393f1e2b981a69f231b8c17f4f7d8546418276fc55708f13a962b9817b034d1e7653587638cbe1e72041c763010538e60f289fa986308346a54c2ba0460d6260ecc2b183a08346184c15820230526bbc5751c2d34562f59038996303640814cad8d9a131c5f3c56917cd318e6318d231f2230ea631cc630412083c68a4cab87022f5a653c06300ce0a02647c16b1dbd07960f290aa8fff0dbc16087fe98c7307c1018c2898270fa47a1804304a507963a781e4975b087c1b78b1b97ca0d620fbc51700ce2eb20f2c1e503ee291a56dc4d10db61a8448741f7874e07da474c7a70eb5157e17c901c83ef07dc85542cf81ae2c6a0fbc32903ee0b3c14690a8859f07dc14689e50ea6304c10f80f90abe07ec827801d00ce318c5938eaf059d157e0fb836f051a41cc0d58c130382087c2d286650bf217c46478e73179a01540678e290abe18bc56d88e9033e0e0451b48e98f3620d453f88e914d52b6e55a8adb0c063df2647c5a10b2e0dbc8534c13865207dc14681ab0ea603e40fb8619043e0a0460986630cca087c1408063003a186407c89e518c63abc5cd905c98c7003c00b836f03a2095412986470189304e10f836f01de38e4765802304a6074459348e385460bea0fbc8e3204e07da5eac065205d238e19481f68fff08fc1ac41f783ee42aa169c7ff0e5107de16990b3035607da361cc1318c6040465441f7995607dc15186c305fe27942fc8c9f00da00740e08bd511c618441b790b891c72cb460988e3194d2f56151836f215a1c4c84889e5059f0b3c5ce46c385460dbc038818102c2327c16b85a5039e3b24787835883ef077c0fb8fcb03ea3f1c2f8807117aa2bdc3618c8f20de0ba46584bd5965a2f52655d02b00ce0a8c8574c059826301407e8c36993b1aec16c4bd5982641bc471c21119590b4e5088cab216606ac07c82a305f6061417e836f02d606040b082d705b61cf44f282d31a8635dc1308ea485a7074407c82d321822f5464e908301aa238a860c2051826098461e42d385a603b2655d0b31956284285eceaf0c2240e62f68748995706ac85e875319561b0c06a9039156a42fe0f083131a8542f607c90bb835603ca85cc1d10b8e0b62856c2a32159416e2fc905aa16f180433b50b589ae1502859c3b1215542c61628358a15f327c2fc818505fd42b684786dca157079452350a997ca3842752cbdf1d4a329a841c36f06b2420c0a38ec89d4b0d640358ea4a14f073c12a871b04a5428e0e88bcaa143019c089509d850e0a042fa908580ce07ea638cc71187203ec65541e5872e0792593c393164d41b614d82dea0d30e4470546e98dd241860bd82fea0b33f2c72781f500e2145a0bcc1790a2d41461b0872ca0931bd43a4504586be27ea814c6b11f63052c16e4ee786de3b9c16b4c7d8cca0152593c6650cc641720f2d09d0e96079229bc06b00c6063a13cc0f3194d079e300870a83cb14dc0f281e71502) (ReplayFast.packedGroup 6 0xf0c7ff50d98aae4362485c4a30956242a8acc57322b1412e01c904a9b2b365427e8cfca3f718843128286a3f31c4c307407f81f601fa8fbc6b7108d47d61b386370a921cba8f9c70d0b9a1cc477151f1807a381a7cbc4f11f2e13ca8f7c70315dd0c76381831ca3db36141068d6ea3d710b42e48f28a3d317dc4114fe9809232e47f4495b83ca256a8f3c3f70a2147960c28134859b011416651e383b6174412c51e18f5e07b28efcf2109723d0a80fc067203d47762e991baa3b712ac31a834aa3b31c3c77151d786fa159474b502b81c240aa8eac3670c6e0d2a8e9c5650a92452a8e8c565069531161c58c44a39f1c4c30b51cd862243128e5c36f1c16424433351c9888611fa8e3c2450f01410e1229042806f00dc0e651c583fe30b2298c53b0a6213ba805d1a7201547062ab84ee933b12c425b899c822b048408a80da97730d7431b8bb8a37715447024f0b9fce3c2c3254e518c060c4c385484785460c847284729908e4142226c6930a9e1c8426385611c8a203c40887fd1bfe137c3968729066a11342954f9f86c218dc7cf9038a33b46743a58939237624ac8e091c387420c6c49051c1a36646e28dfc311234146f61ae831723720e728ddc74f233946e686d87d498e731cc0e48d34a36f0c5c8d051b58bde0ffa8d9c4a3126146c631e8d3ea35f190c359873aa2170d7487f4f7381c23dca854c5610af5426e0a5909aa0ff050c83f4fc1844e3f02829c54920a50ab6156910a979b42a45e64bfd86c62ff27e8c3611fa12fbe3668bee869715241a5430387ae0c0c01350a38b8e428a8d6c5c908420f9a8d5cc47082e315a8d4c3670e5940a62a488d09e3705bc78d4fc582961ac47e28d47865640a20fcc1c103f132660a08c98956330dc1008d4692df0354558494192de250283ac0d520e9469e00b800f018535566aa857ca34b083c1008d60845308a43165193882a311c8c98c56a3470dc439d40539ade30dc6a38d8d00a6362a8d0c57f233f39e41d0506786de09548338258a33b152449d519b8a922962855c3530546413a152c013054a05143da4f6f818a073c7b790aa8607133c1815199899e05fa8b9c2a722e5465e20d8db69f5f064c7d740438182010c06d4415882a36ec2078dcaa32b10546239193881a312a20ac415083636d264cc4d31931464673d83e119e6174c16e518f8b8e172c16c518d8b920f9a8c5c35f13f946266808db105d6354a8c3c5470a8a2972021c049008546161b88fe30e75460e6908d49040230e28c0c55b08f145fe15282a7216945f62b28775033545ee05e802686070a941814ae587062b928bcc5d11d7932661528c988473159411c819aa2ef0df41cf42f985f20a124b7c96b1ef225ba8bac5490a8e29928b9c6a71d9940ce1b79032a2e313443758514a2df15242a28a76a2db371c6e98415189945ae2e783e0a28f0d341a282de95172a2c8a38a9306222a228b4c5651ca5459e1af836113fd4596034901f8076024a6aac7950339346e2b282390339345e05789c295470df45514c45a02e1d22612c03b21113086165901e983b30946228c210406083c60e4c45984a08441038c1c984330841048d16984b309462281ff04163072622cd5504023112612cd291a36081461251638346063a8b0d16122c6080c1078c2ea2c7308c1048d18a2c334dc62b82011ac9010e1b78043008e40d28afc35306920b7a5e5c36f03a2171c12a8bcb06a6062c16f4d4ba2be350c6a582111851457e8af8c3b040e30d28afc209040a35ca8aec18d05b9456e1528141026945660b48512a2af01ac03688e296d315242a38b68a0c738ac8318358a2ab21541d05153862636a28a8c5a30b2e1aea64ec1bf038a32725c0c3611702414264ec5b10b3e32728a7cbc906c2386a8a6c56506fa452e2be91498f2a067a8a3c31b061e2ada3ebc7d7033d2ac61c18fee95172a2c560831315612a7e6a482e519f92a5e54b8311153d3f4e2b2837d1fa5437616d867f20af40bc82b50db8f9615fa3b8c771074113fe2b084fe99670064007814e8d3f1a7c86d4c738f021ee463980da82d705ac0f783009943171471840ed86c237ea010c02101da16ca0eec5d103b92bf60388e5e95ef330465982e719410bd686e8af715da0c2457e412f85ea04ba87ac01121e945160c68c62a063004400780ee96f7385c818854091f70c5418c8b7a81db23ec01180eca28710dc2614cd3856e0ad4669412f825e450634382ae85e30e0417841f383e60c0289fc191139544f63178dae905f20bc0f64c4f8406313a89dc5731de9408e3129022a2730d7415f51378c6e33e289ac5df0bc619ca5c3ce65170d44ce1ae839ea2630d84397512f8d8a1c1a896c4c7078e137a5c2c21b06c60d0a590c7970f7a0afa159c7b306860acc11946d98db22e1431c8b208db318d436c47c1853a0de486287c105dd44ae18487d6a25337e4862512786e60d62892c0a12223155c240911108fd448e12986210ba2192a890c5d31e59447e05c825aa23b3894324873d0de2403c74e40218042006c076511b8d9a1c1a88cc0a10891445e00f801901e144563708ef4a2271b8c3a45111879e130a770cee109e53da61bf8f68a1f71bd477a50f98d12134c1574b5186e619246998e24966f2d4459d90fb166d2d465a890fb21f12d465bd830d16a1443e09b82ba857b)))) (q (q (q (ReplayFast.packedGroup 6 0x22a600a8b269147005482e40c7802a031a450c015163d226600a9016911f00545e644e5802a1392444c0151fe91b7600a86dc82e700540b94883802a396a43fc0151fc502d600a80b490ef00547644873802a3a722d9c0150b65009e00a802690df39bc2d0844890db01a479c41f5807e3c32089c11305fe07d2434c77310a30c2486245df8bbe2142431c5c50c991b3e2f890848ce32e143e7461d8e3a185a1d1c4a5074516ae25b8e968b070e248534235839208d222ac015016e45ea229c0150ba23fd2228c45108a6320c2278c7e88a7114c22a8db688a3375464484511b79045e31c89fa802b005443f867110c6230c2d5811710ee15fc40d87730b06167443645838b560df443188c3022e21dc2bf881b0ee619c476083a10636239a08bc58310c6230c2d5811f1112045c7e98f09174640a208bc015022e033c7d6861d111d160e43188c30b061f52338c8831191160e3e585830afd18561ae91d68b4b0c84698459d86360e8226dc35d1f5500560d688c3110606a400a875b1aee156c43987370b4a167426d8611022e19a22d7c38d02ce0c843e245ab802a22820fcc4b72341047625b857e804b087c147828680470d845424015835e00544344021870a185200ec31f1d190056012801d002a008c01086cf03f100861d881ab022e0474435888f0b4a16ac2d7859d022e0474435802110de32bc33888de90df197c457486b870e0a3430c46cf823a045c00e80230d9e39ca30ec87f01c222ba30ac31f0f890efe1d883af1a4630ec1058d72823b06ac0d988c3023a12543a783be878718541e181ff18610efe43f856523290ef672987d8823b06bc1de861d0b561674327886b077e04746ea43bf8eb20efa435c1b31216230a367c1ab01dd19c6338886f01ae235a338c0e101b221aa307cab11a690f0e6a182031ae5047e1be9038823b183c47886391221045e1e190d310c6230c08f8117023a35dc0da86cf1146385c25d857121b6234208ec8631186045c1e190d3092a047c2a188a1114622bc2b1857d102237fc08e84bb23fd04762a190d3092a218c46181170786220c46488a1115e158c2be88111bfe13042ab88b51792234208bc3c321a6218c26d90d3023a125443188c3023e195445188af09763fcc78488a90bfa37c440a88350ce218bc31c888906e6045a26dc1b50982156c6bb43c3a1a6125443188c3023e16ac2d2801d0046480445184bb10d2199c45789131aee21fc07780d707861d3c46843c38ac619542d2859d003a00542a491d523a637c48be8889065e0e04407836b051a087c26d91d11132392c31783c30926095439e88bb09fa2ef443c491390c6230c4578563092a11bc236855b11a247544758888822f434c2d585a50242045c4895201835e218c26090d391060efc30e43c1851a136a1dec5ab0b3a0f041de90d308f6036c2ad864c877f16942ce83bf077a18442184873895621ca8ffc8d1115247f61b08f50a3f30d84751512986120d748948f78a32b22248ea88d090ef128c25b88769fff15247ff488391061d2c46850db914222ec45483610ac2476a4cec4ab1339306e1938c1aa1b31fcc40a4729862e1a5436287289fff0d848eb4ff79cf20e72244c37b073d0f0e2b883bf078612227d1c4970af912260b784889aef064c6bb4f91840234d2784c5471151237e06a88de9e0b0e347824eb58d623c2270ac6991c29116e24c845a9c7b0c5c1d04e1b90aa3faa634cf8f0e1524561b4891498bb0dc416d4c1b85460e3c7c84c198d2624725d3c29d061a1b341784ba387820ef432480bf1c7d24761b08fa292370d9470d8e64923313f4689491585460c7c16d4873896e21ca489ce290ccd220e4418753114124364088dff1cc9241e18a83a091073ffc43188c3117615242b088830faa1f2c2bd488391060d84483830f2189241e44c836117b245dc43f486390c616942ce87510c2123ae1468e3c90c70ef41df861d0b1610c2367c12117c9187608f88a28c1f18d431b88ea8b7f36546c044db870e3ad220ac27d01e106f627e8c68823f005400e8409037a024c1df811f0236360208fc015003a10240de8093077a136c20a811f1b1e10346be44db881216742d28612882b10546db840d1ba51056208840b1b7506f620485a50b3a0efc1de81bd0c26105225ed0db10b90fbe6be840f1b010ece2b88540837b10242d283bf077a06f48ca8f0318ad06f61df8c4b07660fbc1f681bd21b2244a0dec40923fa06f425e43ef98b63fdc26e8c19081216742d283bd077e465462b860f07661c4c62e83bf189613f40c08c1a87673fdc0de83bd077e10242d2859d232a312c62d8c570b7e183c48691f91236246426d89150ac60fbc0de891b0a8a218c37d91fd092a0ef41df919518ae2e8c5d383b30e2639143a9874b18ba203c4088907123a19ec367852b1bfe0d8430e872ea3f30efc1e191f90ae214428fcc3bd077e465462b84090b3a16948fc490d8b3a169420483bd077e465462b860f0b560f0c86c84ef0a5a15643258c59121a1c4c288490d921a18d448e4fff8ae23ffa7fbc3bd188d06f67fb81bd23fb0efc1de91fd188e312c2058c4ca3fb0efc1de91fd082610646da51fd877e0ef46db840f1b8d3fde1df83bd1fee2e926aac565070235522c1c4a3115d06f61e083c30b0e160c2a041bb837606f41a14fff877e) (ReplayFast.packedGroup 6 0x16b416b497f8b3e16c435e8891132236ca31dc8cd118a0bec44a83610b4e16c431d88b70df21b348e687cd0f9e37dc6ff8f7910f62e8c2d6889113222fac58d45ad86de16b44bf8de68c77061c31d491d862223341bc8361239a2f8c3e791bb1bfe419231dc8cd05f6247445f8549135e15244628895038a06fc394868d0d2622c40a582df06de2214265889506f21bfc31d88a48e530d843948bea923b23342d3859f003616c42b6891d0a9a153c65688b1114a1af40a584cb120324047c1491d85f622544628311119a0de44d78c190d1a247260ccdf9183222c24d7c2fb112a2314466836111221f64394c85f0ee6473217dc8cd0b3e16c461a88c505f622dc0b7872910f60df44d786bd11220c5c4c88ca7117e32ac48e8cad8a9a22c40c591ba99570bec45b81c50e4526be0e081c5037e0c844718345135d329e2a48bc386c20c5c70d87d88e530bec5e188b685f7233461a88c50382071417d887b179e06b40b3838d064222fc18288910a921ca217dc8cd186a231417d83211122264444083070ad20df41b081c1038a41e47f581510fa20e3c3b683050d8a180c3824c9d9c8642a217dc56905f6233261ac8cd03820c9c27c88b7038a2f3c43d856905f70d8417d815106fa3d340ce4c1f912a22dc45888cd0b4e167c2d888c50d761be418886cd0d2636ca5f5c54920a12e8e0c98ba297d3055c6564bc3871a07040e2817b17852f8e458914f11992f7e0cf80cf02452f163838f8f07412ede2a48b8097470e547154b1b912a224445f88b7174e23e22d6c5ad0b3e1932551c39d1f1e1c22173caa316360b9c67b4b1b85d62e8c6a14aa39af62e8c67f43a9874e0ea24d8c3670c6e12c41a549af85ae052c64e43a9838607141d48b1a933f34946a68201187d2646466869511890bf638982fc931f347c61a82011a8525fe4668637110923662d3859f038206fc1e18d1f1a86184c100809118691c462a884cb1c0a1c4428a4871836221940d98871113a236447c48ff86120e8246cc37d11b244ca47cc1ad10f523663e68df7204222aa438c1b10eae21c447f81b3035a23dc46c88f912b7035c2b580ec920342cc73748a386160c5448044f982de13e2412c57122290bee0e081c5071e0bea3c3c7cd0a3a382238dcaa30741139624c8f7a88db1adc66542c58bde3caa0d0c4b10946267a01fcbe5070e41cc10f81a1007e37cc0e880411cb500fe1c38369007e068412882dd043e40ec2e6823908da0b140d5881c88db026412882dd0b9a1cc410f86210e3614dc4614239850e222414041a19c220e1c10f8369207638ac67482530ba2139411c846d034117960ab892888db073c2e8838712fe21ac31085eb114508e603f880110d506861c38e0b06d2087c12982c704721c7c2f281850a2e068211cc3870e7a21ac2fc90aa83430e1c1b4821f04a6073c70584e51192384460280e5036638ac83988af019e0a6c23687870472256c4d88991034226ba11cd19d0471068618981a08473263c5db88250472055c4a94bb79326269c0ab89a5894645f24c7c565134a263c6f8838122911e1e49e894d128a180c8a9446d8366079425b838706d23844674821f09ca301412981cf019e179403c81b303ca1e1c7159073115e11b44e64913820a3f5c2be446d870e0da47088e0b19d2087c2728c0504a6073c46485e501ca06cc04980a1058e00fc76d842b098213d4236917f0e7e03d23c3c565096e32ac2b2862f12261e1c3a78af88f0f04143c388391f1228e2412c6031b1d1fae25284ad14b517961c383691c56087c12981cf20e638442728c05115e33a42e8903b007e1794444903f0bf2160c84b45e586d2087c1298ce90ba222a443544e586d2087c1c3903b007e0b1429b8452858b39cc036886a807f087c1b48387007e209458d403f870e41cc10f8369007e223c5db8df303a20b1416a835909ca39dc60f8f2908123abc37d871303022f7c5f18beb17d22f142f2867b05d21faa60fc387043e2edc6f98369058a0d642728e77183e02fc6538e390b163b3c8a14e7780de01d41404e39843e2edc6f98369070e0b141ac84e50a66307c29f8479194e074401f843902960f9a60fc387043e2edc6f98369058a0d640cb81af1edd2ede5f28e11070e087c73b85970c8e2edc14081fb035e03121dfc3bf183e083471c4c1f983e084468f4e77870e2f9410f803f20e6396e454888e9c2f16cc03f85eb0861031600b800f018937e60a591ba9aef0a8c19082da9a9f0df47a690748943159c25083ed0925089e11391b08c7718ec6184d319bf23a7a3cac7950745348e7eb810499e315844854caf8de21bac2d94c458aca41d2618c361208d114e10f8452979b087c012828f08a70a04714845304a52ef66fb8e9e849f3dcc74f423f847e093c1ac4ba385d20b946a742e799fe0b9c6784b5d893220a2593c08f0116009a38bd0110e2e40da20ac06d08292c7e10f8619068a0952558c06f080101fe31085f30b65013e027802b00fd244e8e9832f069524461b09176921715142bd48f1898e158428048e78ada3cea410c67f0e1a1be23f5c82109fa1faa46fc623013a112200ac01518890c0e00a830291af005481948d1802a4612464c0152125230e00a90628d3f005434f48bb802a44720b8c01502e122d600a8e76886b005421a46ad802a1ab2457c01516b9)) (q (ReplayFast.packedGroup 6 0x339a73bc68d1c4939ae1dd83b911aa0cf419f87649ca7128c4564e39885a372a71ac03d1f4936ce1c18db29c5b110c0e04e2b8ada3bd270dc3a9004e0f742784e178d6e3892704c3ff0802165c00783e49c0b0f944bf4e038bee0b82676c3e307c2003c6764db381c234926bdc63f1101358e0bd86f522751ba615186e898bb06b462e4d4785460c843914c5d98ba21f26a1c311229d34c6346872f0c5e415262ec74d18b934961db83b90ad639ac0cf401b851e006a68fd039110d33fe1b08fea99ef18d46184c5d919e31741b081b119ee219c6fd80d7115933de2b588ac99971bd428b4caf8ee62442656c091031d32ae349854d1d662f223cfc3bb076e055c28088050f3e3de25f3c6cd0702055c5f34c5d8366227a621c5731f0521b62fb886c98470e4c1a38349060a1cf414547bb81b20dec25285630f763a5c1d183331f72203a5d1c5a7034d2c6e58d89ba96f70a8c62e4b2781ae3f6c0cd437f86fe3ef247ec5570d5214c42778edf099a23d631e81c091cb0dec74b46b190ea1ac479048d9844a0292468c8d11886080469348d183fe081461148bb843e0a2a45ac34d1c5922be1c9828f0c3122762518ffe913318d466540b58b6e1a7200dc01b0169222e00d88e49107006c593407f803601fa440c01b195d21fe00d8e1688ab006c22a4873803647a200ac01b00290c0e00d83029047006c46846dd80362dea34fc01b0d3d1ab600d88ba82e3006c0b845b3803622d221ac01b086916b600d86ac8b4f006c457459f803622622b3c01b0db905ce00d81728753006c44142fd803621fa16cc01b1045071600d88728383006c2d940278036009a0dfc05d1dfd043e0248f26819710fc2b3401b8752032c08781bf06e2006a087c10f195635c20dfc0cb068a0ea41cb810f038222040df8cab0786071418d831511160bf447e40cb87520b642d680cb072e2e8c0da42d9837e043c0e0888119560f0c2d3859f0c21032e1d4810f038222040df8cab0786169c2cf81c50c22184c46c871901220c5418782d9019632b447a43a9821e0ea444e4cab831a220408781c1037e460a2d8c56d1ca90e96370901c821f0ec4087435b9a623a220e1c63719ed046e251865f01c21eec8a6410f99561d2c1ad810f0236169c2cf81c1038607140df88810c222f0460e81870b620a4c1d291268b63169c2cf81c1038616c40e28393018e0a2c1b8873d060a0cb267bc4a30a92380a2d6c75700350e961ad83a50b5a0a4a665c54f186132fe2b28c349963035c2b5871a995b0e3c7154cab803622721adc35b076222721adc35b0035329e34a8b8098a715241d14c35896e475260fc5491ca63992432c391224d0d6e1ad8864808b1e0402284f49833156c39d4be9839e232243cc0670076175443c4be3824a015c3ae4bcd8e6214625e5c2a91c690b362eb82cc977b0d9c8aa872e8f0f0df481c87871f3d2c6e4e78e65138d2b968f68d34816b0e2c10f828103de0dcc57280b5032a3cf2572c3730716087c5f28e91179926462b889908f830d743e0490186ba24024f0c37f1efd27761c08be8935f064c834499182de43ea00ec385003925fe2a88f6c923b0dc48fb49098ab646ba01bc5c3006d237e2e391d891430d3c450446788ce237a482c641201d0ace1b182b28f830c243e0490186f2437a47cc34d215523de2e28bca8acf159c83e48f386ce421a477c5c5214523962b88055044e32ba470c2ab0d1523762a389dd0a8a278446d874f11c2236c46e8e250d6e12dc4f389d5236e276246ec8b711b9238607c819911b615dc3ac81b491bb274408f89d891b715244f447bb86f6147429084910f761fe41998fba91ab3fdc2bd48d386fa2b92466cbbd101d23161b986491ee922fe1c983589163153c89848ab86fa44ac7bc48a386120a7489c435b8e9e0d6c1b98ba3114522962528cb0912b0f3c8164891831613c21adc8a5113a229407c88ab0e9a400c44888b11c560d6c3a58895073e22de3ea87cb0239225607c85a70b3e07040e181c5037e0de41bd8895179e059c0c683050532184439e8c6305062392458c3951157228c452c3b10751228e3a68e6291231d3445f488b914623dc18788f4910b45141e148718c022a8a2d6c10f051e1d141d28395023604840d881c1037e16b443888d511a6238446e865f0946358c7c88c5290e321c4455487b8a9230c2438c88b06ee1d8e74f80e11bee1f341cf83330ec516b647988db120a2424070865f094632fa27cc30f07390e6e19384f885f7180c551401b85f6225400d85ad119a06fc6a38871117e0d841bc889106120e6c3ea87cb119a15246f888aa8e530c2431dc36120121cb22d6c8cd1162153400d82fb112a0de40e281bf0b5a1a3434d889106560b641b78f9f110916b646688b10a9a0bec44a88cd06c21cb442f877311dd006e17d8895118a0c4446683790036453c458401b8c76233446282fb112a0d840df801b033223e48e688bf0f9e15246ff8beb0fb21a347d88890803716b417d8895118a0c4446683610b3e16c443d801b0d7a22444c8829d194e22fc8dd8137057e1ef43e791cc803721ec2d6863b118a0bec44a88cd037e052c16e868d0e5222fc2658571062223341bc83610b4e006c48e851d0a9e41e44528151120116b617d8895118a0c4431d85a70b621be445b86cd12fe06fc0e28c1f0296) (ReplayFast.packedGroup 6 0x22fc4248cb3065a14da7e9c5770eb53f2e14b8d8290cb087c4324f4f8dc20cdc80e8f4f0346145a7cac0411da13aee75d8f949f7b12b43ba4fbb87ae10da7cacf9513553ee6493869912713ec60b1816d1dfe21dc88f4fab86c224ea7a6c19520c13b263708b769d8b3d3405c80269983128c25589a0990b15942b189489313357c1728da4878f261c1e38988917f087c45f4c5586fa442a4bac9751d9225424bac315061e25d23e1c5970b36166415787c296fb15948a54b2981aa035c59440fb990a315407d8cc096ef145c5bad01d1e9e2eea56ac6eb0de2347c4118ec521212ab65568ad4967f0f640254b3982fa05d4013498d931a2cf45be869b16e926365bb8b3f0d262ce2374cf1b1cba0e6a191c3230dd107564c4898d12ea262c0ea8e6499df14bc6774f9593661a6c4c04f919296251c4a68bc9129d3b161a98ec49eff058c7ea4f7d8c8e19040e04f4d9e9a009a4d6c5490a8a26b27bdd05900ed1aae3558e249a47348c2bf4f758d2613827b9c60b0c1a07025d1c39117453cf62688514820f15fc7eb81069ab744ec79e8d5a9edf3f94482471b89961a7c38d8f6d87b647027a6c8771d353cf6322863f0e353ce62b980e91e72169a345c4d10d153ce62698f6095930c6c8cf43b9959e0ee45644eff82da3bfa1dcc3b907453ca625284ad16c93c36184863b8d3618ea784cf951f96160a783c6f502de00825e9c4cb0aae2f4a556c69b0d262ab277fc163004d3b7e43b83589d9f0c348974ec98612254a759c1ab13c53a763ca874f13c5117e22f84c09cd71a6438549e38f2a1d344f14e6983e2031a729c9050381278e53c8795126a29143a588b713c5386602680829c1b180c7c486970e0936ce1af8e0c801b1e440064d318cbe3ba2692c13109ad297e2a38a5e9a3f191431f81c089cb158c06c865f09c929ee40d886986ba21a2343cf070d0e42b23caca7d0f2a06cc53d4ce780ca05fa062c0c51d9531d67af8d3298bb0f7427a4a7b94f61e52583c67717da1c1253dc935035a29141b08a691c1a272251ad04b1da11e5651a83970f2928d653c8a350369278e53d83a10636278a51aca45160e0de43ad8bd914692c1e49a84b706c2152474b856314d1229e8ab8b068f2b1e545228a79114e24d40d58c5d18e9229e3a98935035600fc25b8549139245a44534c75986a27e23caca45035629e449a8a0f0a9229a43ca89c898bb15944e44c458c060c6438547958f2a31125f1c16718351dd62b2877518892ef61be8898907b12e482a441f878a107a34ec69d100f20f44034b8b86de0a5c12c4007800e2f8a041c007010516560038594801b001c0064769800e1da23aec0070eb920260038808903f001c40f4807800e201a3afc0070ebd1d9e00387668ec3001c3b0490f815e0ec463a48cf886217dc81648c19bfe1c8489888c11d59231e1b0837b07321f3c3908f9f0c6e086c5dc88c18a4a0aca3ddc65f0f7522e62cf901c83870d9c0e148a7914e29ea459c36523b522b6698872c914f1f6451148a38ad62e2a42cc8591ca1227e2b5865f01c23a7c73484e4912f0cac84048939ed6390c485488d89464752443c383094603848e941d59c863e8a022c1d51ec6011201fc28d065200fa43ec1510041219e1e98fde90870f5c7ef479f8bee1e7a19ec88106792016171826305cd1e7e72a84070ecb01bc5dd471b8dca1b6c0e046d1871e1bb43a4459389a2243a2c7c56b01c21c6a280c3730de2220417e864503a240d227fc1691049069e25d90e482e715cc0b981a688f738644514459879e12ec1ddc53108f50ee686c8458876f18dc5de433d82e644ea19ac3950dea3df2005c4cb0d5243dc6ad4007866a227c0058335113e163c62e88c1000e21f42b28ce6866b001c43e837d18ba23042b283b7077222b476084a310ce36cc2bf8d25111a203c40d80cf0726392c3b9848b023e19540128886800f22b40038c5d1182129419e4007800e22e462e88c10afe203c7258335066f0e540664335819e22b41db83b905d3158c246400785d2227c00381ab10f9001e0c882e9113e001c62e88c10ac20eec1dc87650e42002a174cc5d11821584174879f112e001c1c78ce7119e0df41dd83b71a3615ec19a8151101e0c1c3fb84ff0d8a0cda174c2e910f90cf60d4886685d3001c62e88c1067a233c1ca856107760edc19a857b060e203c3fb84ff0a021b140a882e9112e0cde3a587c5118e0c5c4494007800e219c62e88c107760edc19b84ff100a1dcc36885931a3e227a19bcc5d1182152446783370e96231a19bc593113e001c4338c5d11821524467854511661b3444b891d11260c5c19b86d1835221f219bcc5d1182164c44f85470a8a22cc4538549119e0cdc7f587d50f96394c2bf4593800e06bc4334007800e227c2c7cc5d11821524005c74f119d001e62e88c1076e0eec73587f709fe1584280811d10361dcc68f85451166152446785930016001c2c781f905d2225c48e889302b20c5c3c988430da139ae62e88c1101e047268fcc5d118215144598547114e152446783370ac21e7c1be8897123a224c87f88c70d52389468f433d8ac21c841dd83b90679339e3908ce6867b0d843b2833d1d45339e1dd83b903221d9219bc35d06be224c70b8886866b0eec1dc857b1cd6203c19b83350a5532762a48c9d0fb113b63248e2509da))) (q (q (ReplayFast.packedGroup 6 0x1ab61bc837b12d514a6223850a858715dc0da85290722002c10f836f02d232642b98ba3039e0b0c06090032076096c7be86f10722033410f800b06de05a464c85731746073c129827720391a7e60e89208a5315dc00582c3036a0c8c19b9003091a1bac3788f7d0eb61cf448282e8891b0e540b48b77091a1d6a191c52903690b0e2bb81b502d2002c64c85730646132c0a58ef50a2617dc34f839117460334008800f05c2220c181818f09ea0b0c4d7462d8bee17b421c43c788a224ba191c6ad0aee0c8c26083c71982002c2bb81b502d232642b98ba3028e0e44066836f2006087c81d875b0a02023c0c78307234114060b48cb316ee14bc29d873d0de2347c3168822878f1ab42bb800b078e0b1e0da8169193215cc801836f0eb60e5419b8501091a1bac3788d1f21ea3b4435c87330d6a2b5446b82c71dcd1ae687a91a30a5e144c1fc8877171512360b4836f203a33bc28b908d0be63c048e5848d234514060c582970d721bac3788d1f20ce0d4c11188d70a0223dc51a46b982d2326480e8517211a17cc78090f510ee419a1e3c577036a05a4191800b133a342c2bf881b1a8e098c3b989331f3646444c483c71b6d1ab62bb84df00151a7e2bb84c1064633047e544df86562b6c0da90030e961b8419b855d203a137c21a86631e72051c8404145828a42ca0bdc73d02f51a3e35c8f6c8bff132c28880731de90c8e19185ff0aee06d400585570996064c2b98f6f0996052c0b4883f1cae1bfc4398c428bff15dc2ff8323036a132c0058577032615cc3ad90d10ab218fc2a09119066d17fe2bb81b50646002c265814b1d6a0cac0b4883f188621b40c745db97da099a294c33709bf43d488b86e1203a05a47648517211a17cc07888771e0202645c5448d858e2122191c577064606d219ace250d6a1a943fc4323891a002c2bb832309be0e4410f819306de0cdc45f907301d603a42d38be90182096c324875a86470c8c2b1800b09be14a42ed890b10361dcc19a83a08bb71eec5064335860e0c4419a87bb140514a63dd8a1289bf12341918563094a002c355916f0e520e8a246c577036a137c19191870746002c40d8773091a15dc252833701d626bc0748be9072241cc2d380cf043e051c3ad881b0ee620543c1836f0742040c18380a721491236005836f07420c1c2468faf071a229c752448d8f76123226fc577036a0c8c8c383a3102a1e0c252800b09be0e4464c832b02d203342d380cf028e2cb40c744df8746203c72585630dc20cdc80e80cf0f76195424d8a08864715dc0da8323001629b40fc830706220cd4518448d94260c4450143238aee06d4005811d0646206c3b98a3117b6277a220c54514cd0ba62ad882283371a4c5c0417b920a2202005c00b125615dc0da817b05d2066c005844110361dcc47f8d63125111068ce8df085d3002c498419b801624c42b1817b033624e44998317233e242a0cdc17b001624c4499919d0e9624ec7328e431be105ee493800b801605ec1748a410ac612944df80d703363fcc22084cb0a42151c51f85710d5a3bd4288815107d62ed20cdc0d70ac612344078df703360544412448d8746314c2a38a4b220e28fa174c19300161b046ad817b091a137c7f984cb0ae615642a0843d0ac61294174883f0ede1ab440a8bff147d137e2b186e514961a7c6298365102237fc396868d2106476c51f448d801629020bdc00b02f629042b184a5148626fc2a280d708830e8c5be917d101e0e040a885711c961234515417ba012002c6ad8a410ac612943608a4314921514722880f1022204c72587fd0eda15cc2048337019e1104515817b0919110634c889b061a1a3c383870b0d8a176c80e86550922126c2ff85290882202427084df0fbe04ec1e550098016356c5208a430a8a0e8c4088dff1cca3fd63a58a4a9ab7002c50c42e989960cdc06782e907d64562005c4b70aee002c0da47f9886a222a246c6f51fea1a42005d017099640246ad85630ae6064c19b8d63019e002c2ac8541087a456441f83eb0d5a12343fc876f0ee6205447f83a30a8e28ba005c57700161d6a80bc00b1ab6402480785450746206c3b983a1062a0c5c4f3500f905229d2804c00b144e07e47fbc31b13a9356e0058a6d143e20a618b81f8801712dc2bb800b03691b961b981691ab5002e360800b0e961a7e2a18573032645bc8ba84cb21063dbc37291e70d3d002e360900900160e8c2b18729901e392c7fb400b8ae6064c39485430a92151c2a28a6f14b6002c53347298e521d2c53747298ae6064c1ae86e1203a19544148a5b0e52299c26590830aae14447b785ad07ee199a394c69b0e522f6451850098aee40240da4ff79fee0cda804c573032640242a185490a8e15145148a1d1442002e1b9800aa013287c3a583a310361dcc4078e4b0ac628a47448a01072203347fbc0cf02d21b8480e8ff58a2e19541f584929e9f05ec7a74ff39432292c5248a411f92390c6294feb8a92292a7f2c54514851b062bb86c103693f8e7658fd781823b1238dc5150a2205b479846e58dca1c6a767c53b23012bc67678af09e9f1bd45bb4cd1894a12cc52744dd99a213746be4e03814e3f62360c6c109960cdc659c1690ae620fc70185128d833d3c7e9833706e605a42b9819316ee1bac37886f505c2347c289852f09a61cec8a086c10baa) (ReplayFast.packedGroup 6 0x290239bc63522611c562a38a088d2318d443d45f582a2306a058c77d0161010e1c18042873b2f441ce422986f640e20eacadb0d5e0702062c447045101068b383351625008638a85168017002c01081d5064a05bc02080c50a0315c434886f512d50106020800b0042075401f81ab0e9e26446428cc10a01137e77f806f0a2507560058021051a07540628be5001606ac74580cf008246742b88021007e0e1c10f836b09be22fc8a0851502a2247c4d2893083ab002c010828d06d607542aecbe5117d07560058021007e1d3c02081ab190a1d4c660919d0afa20446ff85f503aa15c42ae80cf1d1645f48a0907a8abb002c010803f0e9e15dc1d78041035632143a98cc1233a15f44088dff0bea07542608571051a39cc51a873d22123bd47a5815117963554743899283ab0104660919d001600841c3828d043e0dac2bb855d03aa0e045be80cf1ce628d46488be50d73137c1d945f5929a250c7e4894e83ab26b40ea899488a71bf46f043a792e203844d3407792e23a7c4d34021801606ac1d383af0aee0164020836b0ea615c401089210e6e17d40458185011e01dc2148d150a26114c308853d11de21da03bc041001615dc0d58059075e1d4c01089210e6e0e9c2b885f501160f0c047818500ee03cc3e18ec50d72326487791b31b111f0e0208cc11b051cde2bb81a10e47130c6c145f59a96345430885cb11a1076e66e8207199d00861b585711e121a4437a85f51e8e327c0ed86670042003c59845dfa2823b7a280c9271276307c49941db83b6199a229c6f502de0c021e0c2070bbd0d9646f843684a30d9459780d71549088e6a8861083b7088c47640d3870a3a42068c0d301a21d9a020c00b119a010406281ab051a087c1b581db10d601b476588a702f6160a0edc8cd00160104062827d007e06ac1c3821f06d615c439e903115aa02e477f85150a7a137c1928300818b0f047398387051a0dac062832503de1c8c15582a91fae114a062c28d070e39cc1e085f5043e03147be84d1180a20040b6851a818b0a3473983c1007e0e1c10f836b11d6095406080b91dfe301440081db0032146c29e87c28083002c466803f03560a341b580c5064a010437a816b0a0101063f58577098223340058e7306d60a345f2821f070e03147488453064a00fc571874f18ea0104128808515ca3b6c4f340418fd603144c8800b119a0a345f2836b117e0aa401f821f1ce60e1c7488453014e0c940b782550082053c0c78079020d146e2b8873d0a350ee68188ad4818b002c466828d17ca00fc0d5821f06d61d3c45f83b90e6e031474588a71eba0aba1dcc00b0e9e45d4466828d17ca0dac45f8571075e00fc10f838709be06ac57185771ce628d426087eb0e7a324405383b30aba3bd40a8816303023d2c27a8bcb078a3b6c1dc8ca901ae35545ad4737851a087c1b58b8a8c7f1cdc31f8f6092d709f418048dd8d322b5a35cc73d1e3e1ae2466cc41119a2b8c005857711ba01de0d580f3098201dc21381850116023c762846f89a611862b8851280ef06ac07983a7075e0ec41b580771762416422fc16f199501de2b884c11a96109468a86110c8e172c6ad845f08de03047a68ec51f6201da22fc4c108be118412b48dd801642ec00588cd188215dc260857111ba109c0c2808b011e144c2698ec491bb06ac46e874f076225ac85c81430292060476283f917d125ae0d58571092a15fc4088c711bfe118423780c1017225ac7a68ec51dfe3c1c1fc8f7a9ab717148744d5187ee17b428b452d8a5a3be2668c5710d21310600583b1096e360a617c4390866172475748cd919a15dc26148cd99a223346c148dd91ba26d25f6c211186d019603280691f052fa62b88f829797132c0c0812f09ea3b1c28848e189a223825dace5d1eca0c020bac1751795238637788e090ef134c43b84de971723ac7ca8254933b03544ce4b318b32076a102cc391ae208146a44b2d9ae2363c1038d4889bb13746c948d79a6a235c62082011aa1235e10591c491a3234446b820b040a3462468c8d11aa52bf669a8aeb95d608340ff8d6095d7369c1018d5095cf3bec2884ae38ea6002a56ac28d043e0dac7c588ea952b205441a867887e3165c1f84a8f8a7a137a51ac387043e0dac47588a723f6192a4cec0d7166125ae4b58775151e2a1c7328a9492d72b9c5758e6515c5235e4688c2e919b0ec400548a784b2174412947df9d223df2280c21f01de3b2c00891e304a5137e87c8358891b393c38985f115fa145a1b2c0d901aa2b3a19ac36514950b0e3498a48808703845be400b8086002c2bb82c306461d6a161c04309fe39fa021c2c3008624aa163c57302d22e8a021c043058e15dc3ad800b066a0b0c794839320e60dbc2bb81b520060cdc39480cf0b4e073c70186e680870b1c0058adb0f4e1b8421a80430656240a021c00b058e1e9c56d84350d5e07441c9821f06de15dc26184df0c8e010c3738255017209dc0b981b488db23346f843238ab211b2163c577036a400c00583230eb60cdc1638e250d6a05ec24642c78aee0c8c00584c1058e15dc00581b5066e400c3ad848d19661bac378852f0a02347c11188228647002c2bb83228e670dbc70947298ae218fc32288a911020152372c52f1ea91b060a590b88d7333bc7ea85170a2a3d341fc83f71d8a3df406083d32131)) (q (ReplayFast.packedGroup 6 0x36c74783db1c5918f631e8c271a82082468e4031876200c2088c34702211cfe009800f02fd1ca680e87130eb5157e139855e8d2f0dd41ac463d8c7a080c1078c328c7b35b41008c608b2746ac626458f808e0f9227bcc591bba08246b342f185e22a7218fc18b1dc22242089c113035e291a089c1a90e9613dc18f811306e602fc3248c9113964134535858f142113de0d484f68a6733446a389910a65156e2ce831b183d14ce7f08f370ccd13de08989cb14d6042c1be876314210c7e1cb803085530aa40a18f92803b0c7c151918f0c223bf42f6801c87331ad48d14113835e044c523435789960afc2b8888b0ff21bac351825485ff12ec82a42fd992e1ee408a4113822627ea17dcbd103890bc60e48a908577156c19082a3204e0e4c35a82ba85d315d431e8643171a005421a873101c5044e089853284ab420c38d411382260e5c01882fb04aa0af615e863d0c861fe444086a50b250af62ad91a31f820ba435a866511150956822837d072e09543a58b3707321f346fb8571146e29fc5358a250ad606740a882bd14e6132c77a86eb0ff20afe3598f6c857b0df41cc87cf0f7a1a6439482bc84ab0df481c87d3106a1f3c3de87b30f9a37dc66886550dea1d2c2ad8a7f14d6351c4c8816f0ad62894539819f062e1a644f28603039209547ea867717fa18bc24a905e85771a9417f84351d1a089c0f882fc8227066408982f0825324242ad86630cca1cf421a81c5099a3b343a18c1909ee0d54239411385760e5c01890450252044c183837d06ae054481c87cd1bee0afa1abcb7b06e21d1c151902f071e238c3e286f30e7a167c8d8835710f2063a089c37106fa0e643e68df702262ccc0ce81511aee169435a82fe82271f346fb837d0642044c0a882bf96660672089c2a306e20e3c3da88e3001e044a094c74b057e0e5c09442bf96660df4822839920ee0df417d904507321f346fb873f0fa61ec415f8a250d2e033c0a889e50c06072410981df18451cfe7fd88a3033d0afe1be904507321f443b687d3106a1f346fb839700621a5c53c837d057e3fea34bc74b14fd0bfe39e82270b3d0afe2ad8a6b057e279217dca11205629aa15dc2bb03320bc63a582f085770df481c839700620df43e68df7166606740a882bb071e156c0a581410642238c3e285f90dda1cf45c684d710461cfc2218dea857f180c12a86970e150aee1cb80310e9623ec15d812982522bb45a342bb8f9a37dc1be9045026e1f3c599819f019e06740a8818b0e961ef41c782fb05fe05ac14d83530552115474d83a9144a0afc15d81c9161a1a6458542fb83320e5c36282fa91f70e5c0c5874b11f62c8c18b82931ae12e3631e86430b3d2cce2b48a7896472ccc8158b8c91f72c8c8158b42915f190c174488f843608a45cb90188faf0d7c64f43439e2a0c1208bc7bd0686086408b4737869a08e61a982a704711ca60e489e48a6706a44e544879d3e29aa22bc361061223047a040318062298212ac6031f12121c33942238446185a0e8c373043e0954714839320e6074444786650cc622a4299882284d70e3c88940898112009a094c8fb062e2c3208bc37304d5037e1c78e8d0f8a3e143a440dd8282051c0134031948e045c0d480f9227e272c54088bd199629ac1be90530c6a1cdc116843f093215ac7e8885310b637dc3f9819d033e116c22b812901ba037c0184117822e291a085c28f043e0e4c1b9801b0216401471488a71d22347c21a81f1115d165632d86570b29045e53581a91396227c50883930ad6126421f837d0e9629fc08b8373043e1f5c51b82f106221ca45128a8f06ba23fc46687cd02a237dc725819f019e2cc67d6865518e2146a3ebc74b14fe0df4598801b144a033c1ae83170fad045e0d489cb09320df408b89fb20721f4c41a8f8913c9332e4e58a8113f60df48298f9e866322042c942f1939629e453f8a370ad20c440ab86cd05e20cc44664aed86362bb217dca47139629fc4fd89e506fa0d7c18d82fa9983131c7ba47c9898e1f247b54ca9839e009a64fcfb5172e43ca4f0c55109e513e64f087cd06f613e21dcce731f9e0ee2338c37b06120a7433890f299230a3c7144c758b3e1d22638c3eb091531a61b986450b8e1cea620c3e50022003c4374c1f8c0631a25e8c43b0bde10ca5e5c695063235e2593c6032029201e3b98cfe85670d7455187070cde0aca2dbc4a5164d125e112802684d70954135873a816b16dc40380b48087125c0214b319c220a3c5f24349844a2cc216dc35306920b6a1a0c35d039240641a082ba9717128c52d499586be0d744b148178ac629ec4ca44ad895a205a598c38b1d7d1d76255857e816303940738026806300c43ae80b0965f0d844e74b13823e27b2394c393051e41cc5f28393051e087c3948ce91be602ec0e88e5a95c70d7c4db4ad7906a3e2256ac65f03852a967a68026897b12dc25e91f4946b158c4d6c367112514ae05789b6867f392c6fb8191087e122c1f585110a2e13140a8852b067e0672315c4490c560d624d2c563132911662ab8458932b151c7d147118ada1c4209fc035027d0efe1d783be834312dc0d0496b8fd63302168c2d1216123be0a48c5c91db108c71c488d8ac6223219ac35d066921fe0058e9c877f0ec41df46218c4221fa466c37d20f10c76106831c90ef0d8453247c38946) (ReplayFast.packedGroup 6 0x2b66402857e95ab0d4c1538435050526866e084fd1a050be617c901c9297463c85e48b793d2277c44689d0867b132c0c985570766110c19e47f9886a407210ac27d042a40fa347c28f043e0dbc7f84533977e0a020a6c0730b5d0236265814c808714cc3fc826310fa010c4e489f9205629a2021c87d0d1e151c0468fbd008622dc29949499bfe224245bc1af12611fae49d88b712651a3e29981af011a21f434787eb22ea0c8c8c347eb8fd611b44d047eb8fd61dd2347c533011a1a3c43e48b7924626b449c485592de24ea347c5710e9e002c2bb88550996155c0a586c109e61a3c72b81a10986110c5fb84e890ab45bc4b788b68d1f132c2b8868f110221542c1408d8a6621f41318948811302340444949835e252249fc94d127e252c64289ac953712f448f49498e9e002c4e78ad5129212f454d4ad595aa26da569c3b11add2b2e4ef859d14d92af607080d513512a4607089f494030d7c54249eb8a92273a43dc37b15c63a8a348c545138d14ce348853310fa098c43d8ad30e9627aa43dc74b15b2152455e8e890faa1f2c6f88aca8d2314cc43e8263152221ec348811b0e96208c4b2cfff14dd1a463a5837b0d2121ee500811b06f61d2c5378bd31ffe2edc43d908b092a1a343178def02a22592500c74b14012b164db91f5139d2a46299887d04c626fc562874b16d22a42562c26310fa14cc4df874b17a645bc548453390fa14cc5628a4515a7046c5344ac590fa14cc5628ad315db046c19d8a6e95a721f4567ca4b110e2902562c533158a21f408d856514da2b3c1918a66959f242c40d87731a8e0e841888a30958b14cc43e8323152f3f94548c46d14812a3674f84a31fb514ce13189c904c621f429989bf140327144e78563094615241b088e48d23270c34889ce8a67098c43e8a010a6627346a38a0f904646fc4de4533941e0c8c712868d0a66271c545854507421f443ea876d0f9637c45678a8d1ca22aca507cd47141e1f543e5857f146b128c4e24a0f84522a5c1d04a0184c626fa4f5cb79110e2db243ec02314011fe60d7887e8047008c3a987f8804727ac011887c93d7098c4dc496586561b8428b871f1faa33bc23f847918de46b2449c37d1d0921f63fc874b14291fe65098a91035e098c3fc8a911372224c43e836910fe1524854880f1bee3de44088dff124a280c423868d0e5a0cbc51a487d90fe002c1948549215220443fe856506d21c9c5068965141e330419782a3026e346c86e887c9127098c3fc8a9113d626e444989b90aca1524492857b06d2152440788111bee37fc8d4868d108e280c7408a0a912727ac2b2836711252a7630186cd06261c22548c2630ff226e4011c549004628123fcc7f90e9e285251acec11415283e5078a0d13ba280a4e9ce79023d1fe65058a13094615fc40d87730ff228124c4c35f0a8a2a124b4c4a314150cee2a4802284c7098c19d81ab1409212e425870892cb284c449c8931419258e2d190e084c7098c19d89618356286248bc689055d23ee5148c3513d9222e1f68dc684c706a413145af8f3e218480e426383560cec2d78263052e28ac44589d891c7388c4aa45af85460c840b385af179e416c5dd485994ce27d45378a3114da277c349885923e923065258a4113e2292451a8a428923129406c8490916f24ec4918ad51261070e498893b0386248a451c9891a15224649d91f51245222e0f08d48867706a419d433d87ba0f6c19e48558cce17cc288482389562e2a402c4a314cd1e266f88a6e8443088474d433b86761e24492433b8f120cec50984b723420c6c4e947f98b3a274a3e2c54914511e263c4833b0f8a0dec3dc856312611fd62b184a311c91f161cb800b13c615848ce857b10361dcc8e189388f734674751835f12451e2619d8789096e468418d87bb13bd1e263dd8a6c8ec7151c53145678ace1eec4fa4567916e08a222cc7bb14cd0ede2a28a74871b0c6c4f4433b8e960cec1c6887f124e280425b837b1d3228a21c6c33b071a258c4c1896923ea2154114438d867628041bd87bb145215247cf8b1486770cec1c68459076e24941b0887f0ac21524243d1b311c90ede1b0854910fe158425b85ab11ca0eda22cc93b08b2285219dc33b142a15245f1848712c21ab47cf448797c60e5c14a833b142a12dc24387950ac23a6461a83791621121e1958d4702d21b844028a0286770e5c14a916706f60e7c3ea87cb067615247cf8df1090e1e542b085ab12c9121e1958d4702d21b844028b1886770dec8b3839f0faa1f2c22c919d067511663dd8a6e871b0dbc1958193071a0a8c782908f2122159a1dbc37914050d061d187f509410cee6f889a884ab15c43d386e10b5a095217ec3831f190bc62ab8e1a846b3c042cb8e30843b082464a4031835e00c452341bb871e1b8c193819f82c2440209ec3cf027a3a82018ca250062044c540413d8886036c8578458806306a4018828f122e00c4147835d073e1f346fb8a11090e272a018c03106ba0cec1be8a9d15220bc44838637174100c6018831513c900c61ae839f0f9e37fc73287bd0f6600c409e8a9d15220bc45698acd0c6e2ee41a0868d026e3bb417e8121158a127c69a413d93f60d74390839f0f9e06440dd8dff1cca1ef43d987cd1bee0edc3c386370a3a27944608341046a067c10e802d000e04943c4813c8e87))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20446ff91f484f72234498426d81f208c600e804b0aee07f63a981b483eb30d453b410795b61b843d389030869007600e826d020e052c86886b722f24572083c26d0e9e041c8ce81f50aca15ec40d87731246047c49541f5820e012c48f4107803a09b41b882c1020e07f41db81f483fb041c118826d06e2047440a8783101e37dc0fe801d058201e41678e81065215dc25b89df06260af42608ad28463041c2b2801d04da0dc4160827b076e28e44f38a4907020c3c118427b820e07f400e826d06e20b0416d827b14560e047608a40820f07f400e826d00f2041a152c5631389041e02584b7020e0af415241fd803a09b41b882c103fa047403c8e9d101e20546fb87831ef20b3e1678a3085b7275c18d831314550b061518321069107f6025869103fa0b044e489cd2152204c4da89bd0eda2a720fec9e30ac207f44da89cd063626fa165c54913fd07d653681f5070228e2160c32906d20b6c00e426d859609b402582f9123e24ac49d814b065246742b2857b102237fc160892285f30b2c17c85650fd50be6025893f05970b2c0a5826d003a012c17c83690652432c1518399070e28ec1c083bf9d8229ba1c3c56502960ca42a4857b102237fc1c382c1858246a21c3c54902960da419490cb05460d4c1c389ef07023fbc06783b121390e6602589cf00962a6c02589b685f3052c03c8feb137e1594525857b102220546ff87ef13e20d9c25691a90e5e28fc4ec8a490d1a18bc776900b147a433430384b3083d0b2e165856504da00748b7857b101e37dc17c8a4b0732351c2b2916f0af6203c6fb83d914750e6659b832906d20e6217cc2cb0aca45bc2bd88111bfe09b400e82f9077e0b8c8b785650af6203c6fb83d99d0221621dfc32906d215948b7857b102237fc1df91a90d1a0f64038891487b32ccc51943bf93de0e66151834980e2432a17cc9f123520b0e1618a428597012c4e7804b05950b6e15190ce859712f44db42c7a35226da136c39704d90b06346901a854b14ac68b8a9884f70df42b287b90aca0df41918ec1088208c62bd88d510360d7c3b989d117b627ba10ac5611ef2055c3cc88cd10062fbc8c541fd8d2215ec40d8773074226fa00ec01d065209b20fdc38102ae2f9c28f8d1a83eb129406b8b7c82ff055c4664141900207ec2f8843880e30a8c64781d301b90076025857703fa09b41d8804b04da01c445b8181028e050400e85771cfa0e4c10a85710b0605fc4008d4b0c2e2cac4a590bd084a37d41fc88f91192171446b84970e7a02844b581f519de12020bfc26d00960074038814703020e4c2bb8e7d042a160c2b888b702fe2c6428b4215916e1e5410a8d4b1656460a10ac80102fe3bf481b85be82ff08c482083be80e3063c136801d0aee012c73e8393116e0ec410a82a500e2160c0b68b2303f6430c6a540718e7e05fc3da853700e23c5210ac01d04da22dc2bb804b1cfa0e4c10a8d4b077e08c4400904084db15dc02581b4803b15dc025801d03fb1d3c0da401d8aee012c1518c8f1cfa074c06e902f1aee39fc00e86a701de0ec421a839317ca39a4142401d803a351c1518c8f03a603743a387811aee07f48a88e55086e464c4ed82318aee130c0d08b6915a5085686186111dfa168c56a905683fb0a8c1b4902f0716437482b8e8d04da16a406982730a7200520e9c1970691012e0d481ab0722012c1958bd90d42074c07480eb01ba0b7416d81fd1ea61c7c36f873d210a0a6414141fd80960cac0d58ba103a71a845ec832b07222eec0b2818105b60a64602404b80962f540c681ab0aee42540748bb701ba0dc40fe837101d22f541c8821521960a644648ad500761ad416e40c7853208c2025c1ab176e074c81e8bb70356074c14c8391032603a407580dd058205a415e82c70192012c80e8b77107e1994331827b09a207046108b3e80970b1c19182bd01d603a406e8b970dd61bc4063804b059632cc1f0916b0a5e0e62165c6f107b21fe2160c0eb01d203745cb81ab176e074c10a829906e20e440c985770b5e0b0480e827b0d5e30841ac8ad5115e0324260896b009630bc30785c922da276a160c1ab176e074c07585af01d203745cb821505320dc436290370e2e2c3414c85770582068439142c1887210dc24a878105be1a34442857f10261db45c589e683a72e5c5d08bbb02be05945dd837107220a6458886b50d4a10d417c40c78722064c16582c103a6031a5dbc1ab1fa52e8607480eb01ba458a5cbc2a302ce0c846478bbb22c603a406e41fd854607f25c5c70713af275c18889d896f7052c80d42c799320b1a5bcc54915052db64b58577053213046c144c78a8a33c42638e6096d32fb46c2455d9a9a30fc1048d9a84730e4c839836f051e15741b7821f051e02fc05b868f04b2229c11c802696671a4c51c4ad79666273a0a2cad7102903962678144816f08940728445016e029211cc0e704712cde53e8f7914752c8e2c187f922e62c8a0fbc80103ed2cce44689c48ff30e4c39e86eb0ff1160e33286f10b0522be2cb8599115d2c8e21a858296331cf447c894a927f24fc4a7425b88ea096a58ac4131b95230e2978f9c8ff3228482746af8722064c07480eb04f6230a350c6af0d421c343fc4b11980a125c1a990d4892f125c6024b0d8722064c1a9868715a92c2e68584fd1b8d2b8e49d84a514dd) (ReplayFast.packedGroup 6 0x37fc7328a4b0e960b1a09dc2db04c606a409d8337019e0ca400e833b0a8a0da41d1856714150da61ae881b0ee60e84244831714250cee0d583950e961b841d28375107e027c5ec8a8e8653098c00e8923124a0dec11487cd0f6e3ba432a83a5203a33447dc89390d8a07ec5e242db8352151409d81ab066e05a416d8329003a0da41ba837106760e843e787d51bfe1f2c73283a314dd0dc61ca8bd90f4e1b8404f8a8f107d0da63a58349896e468419dc3070a0207ea194c01d13da287c0e3835f0ac60e8c74b881b06f21dcc50b83a1060e140216dc01d1246249c49882db111a24ea16dc74b127208566f88159862e467a09dc2db042a06a40d589f1003a25842a2819913c6226c678880f1022205440987f70ffa37fc3c188350eda399452584b70e96292434c8e15098e04e409d8e3b028a28ac0b38bbb1482033c0828103009a02a405787610ed21e3c3f0815907960fb447841458d32051216dc1a9072e278c678881b0ee620446ff82db1cca23fc48383a1062e279c5ec874b14750b6e0d4839713c633c440d8773003a27b481c8379142e2f64513859d13a908560d482db035224d4678881b0ee6007410a8926864706ac52142db835624aa165c31913b10b1e524869914820e8c409876d04db31144ec4215920e24820fdc309062e28e20e3c4b7124d0516186911a81c33af416e404b8c7212ac0a28578803b0ac400e8263009603840e3874b13d5071e1588215038e038400e80430ac2098c1a441c781c20ac40e340e183f6012c0708fc522dd055e8fa8a4a81c3085413682b1003a008c1c1804b008615847f78d1b0af603840a881571036306c3b98229169908563a9804a83f71d2c025c1fb0562007413182cb009627ac02180232152206c3b98229137e0ac400e804304c60b2c02589eb215220446ff821502960b6c48a868d058e273a16dc1af05620074021802304c60b2c02589eb2152203c3db81fb043626f448f89b5138a03641bf42cb8596151c10a90d10c5e012c158801d04c627344e1909b138212c43008a950afd0b2e0fd82b100960074021856104c6008c2bd881b0ee61d3c19141fb8562012c0e3c01d04c626da025c1fb0a92012c0e382b1003a008c7f582cb04521f346fb8e9f14dd07ee158801d008615842bd881b0ee6008c1c18fef01c2012c0e389f504522b3a025c2b1038e0074011804b035e15241c183bf2339012e0d782b1003a010c2b0857b102237fc01183831fde03844b78369042a071c02588470d1a248c8d489a8838f0ca4158821505b64344317891d0d6e0dc400e8023070606440a5804309f6148c15e81fb043608a41af888f0f9a1f1c0e3906c83f727bc0fd89fc86530ac410a82db123a00740118383008615842bd8d1b1036055c3b98329045228aa194c215123a27ba16dc329042a1adc5bd42158562007413180430ac20b6c10a89c7139a26dc4d689ce842b0b6c8b782150562007401182db008615842bd8811103637fc3b9839915060cec5244399873208a4460439993fe27dc5e489f0842b06bc15882db22de085216dc2b1003a010c2b0826300460b6c3a7869110f626fa1a4c0230af6206c3b98323845226fa16dc2b1003a008c3a782db0a8a3f944fb82290f9a37dc74f8a6685b70ac400e80430e9e008c1c185611fde15ec070881b0ee609b41148a4084db0ac400e802307062a447f74215803a008c1c18fef12de0384498404b8706346c4b785e4803b09b47e2821504da012c00e89b706be2b5c4e6891d064626f44e4837906221b3455182c18c0626d215dd19f2151007610a804b003a06bc4df421584da3f1410a4231950628ec0fd8a7c842b09b4118814b05760b041be8215123a0c848b382db20721f346fb8def02a2169465686c506922de446d919b063621c21a4c26d042a0b0415d891d14020b6e16589fd13f227442ce8e7921510856160837d05760d2410a90390f9a37dc16d8b36842b0b0415d821486930aec1368231029615641b886b7069243421c3c4b10946293a10ac9fd13de27e4188821486930e4c27a84f30f02173c29a853d099a457c16f84350e924304343864f116a02dc1e480e711910b061368231035e0b0448e8fd285830aec11881af057b292451581fb14890aee136814b06460aec1be82bd05820b6e2a48f9e85830df426590390fa21f543b687cb0f12150c5bc88db09e60c6c301868d0e150af68b382cb13fe0af42b284cb23b637c448887cf1bfe2fac34686ff14b50af6657881a857709b411881af064627c452591f510ba1f2c0d78feb0aca1f0c2be426d80960aec4db826d0e96159415d89f71216206c3b989fd05b627c42ce89d08577012c15d869104da0b044df804b0e96273415e89c92152206c3b982f98b3a26d215ecd47057a283a160c26d0eb20b6a15dc56504da1d2c160837d131229d481c87d50f962ffc52e82bd057629c40fd8a32858309b43a582db0582290a16dc1af00390b0613685450e9615942bd8815106a00740d78a4905b629144ee8a2b05760b0216dc1af0aca15142bd8815106a0af4160ca3f095618e47c489d884db012c16089b705b60b041368923035e27c444e89f485b727fc160c04b15ae45bc2b2857b10361dcc4088dff04da0b0444881af023e292a167c32b15b61b843d386650cc610d40ea90c30e3d0b068b785650af6)) (q (ReplayFast.packedGroup 6 0x55e08c815682bf065c19440c78dc6031a09dc4cb04a9046608c801d02be04ec2a38a1d055e208c2bf413b8276057a0d0c5471385057e00e809b02be26ea08cc129023206841be8191027608ac1ae82af073e15fc3e684a31bee37bc0a889f50a92148c1ae839f0fa21db425184950f9e25a41c38a6f04362e143388091079e085414d8a31086629b41c78991062e0acc58b8fb28457007443e8a8d143d046609481a104560464157857f094627d2157c35d1125046609d854904560df481c89d30f9a1f442bf8df70eda12542518def02a20e1c5378091079e08541ab8bd1086610ec5368a69162e17f418b8ba70e161c24518868d0d8a0c0408c82fe8457007458987d50f9608ac2bf413b8aca15ec40d877302760aba0d0c09b146a026c00e857f034226ea0bfc09b136d055e04d89be825304a40bf8fe5013626fc2b2857b102227c451f8dff02ae012e3a58a49009627620bfc129013626fc4f88a430aca242c4088dff02ae204c3b6801d14321d2c3e18a4902fe28f425d823593e208d450c417f8c020b2c735412f861205fa094c12f025108ae2518a1e825f026c115812e82bf026c4e181a10eb904a604d812902bd0abe1be801d207227b211acc7313b108ae1be813b0a8a27dc81c87d50f962b620e1c38f060904a634889c50ac615ec40d87730251068604d8811103637fc3b98ac507420c5c3a589cc82bf026c00e89ba82770d74542412f803a28844f68989137504a648389b481d3053c0ca84ea818f0c9c0b5838b033e009a04dc1ab0135027e38685ad2039026e0d48b6d035604ec0d4801d0aee026c27f82c7066d026e04d84b70385026e04f809b035204ec00e8577046a1e7c3ad81a9052a15dc00e813b046a0dd41ca81930dc6031c0748bbb222e43d4772914104560d64811911081d30f3c0c0818506ca3bb204fc01d013606a409d8577013e1e7c1ba83950aea04bc5dd80e901d60ea41bf870d0eb5027e2ab8575203a1d6c2d688ef013e13d427983db099a10d204fc14303022e8a04dc1c3096e026c09d81a9003a027c14a80c7079e04a45dd911721ea3b940af8b8d213238fc15f84430b3d057e3a5839503260e4439a834882530f3c3cf874b0aae0e542ba819302ce05940af90c1206e0ca429d81850dba345421b40c78aee1c8a04fc09b0f3e0e542ba813b013e2eec07480eb07520dfc35986a3086a089c0e28d15018e0f3c8598437099e220a063c5750276027c5dd80eb01d20ea41bf86b30d4610d411381c5003a026c8f981a90aee130c09483dd0b4e41fc1a980c682533b3c72b409f813615d40c9813b0aae1d2c0b39037218205940af83290a761b742fc84cd086a06a40d182990509026e09d81a90136125419d81a0813715dc00e813b035240747598395032604a414a8f1f05b62eec1b4911721ea027c1e78ee501360d1c157890907460e6471f818b088a105418043a38e622224776818b0601026e04d83590693470439c909885b715dc80e8f1f072a064c0c0837101363bb4391409b8e6a1cc404d4129825204ea0e1c1a90276007416d8349038612542bb81a1079e233c39488df194241520e1c2db0352407432a81c28733426472b4391a1824504615434985b606a41a48eb286ff155c27984f5099e0f745d14349835246742b08348825f155c0c9816502be04bc19486d706b214ec11283a90b660f7427a88df215e444423c8039228508d680e8375072a064c3ad82351e3e026c1b88bbb222e2f64157437182ce3e6204dc3590456026c88843498afa252440842db872a15d40d4813b0aee1d2c16d849503420f3c19d879f119e10cc84a808f1dca42f432180da86770f3c094833b177643d47728ea101b61cc4298433b82ca06147ef4129a03a15d409482e9830205240a18ba285b704ec3a581a9233a3acc2b0801d06760d242be8815103620d43b982e904c60b6c4cc896d1336197c47142e9977615d407580e907520dc415482e90de62e8c7e081c518b90dc62b0919d0afa206c3b98bbb01d603a41d4879f0e960e542ba90c106e242cc77684cf038a2e8c4418d151f750dc61bf85770986371c1f6837086ff26644bd88ff13150dc64cb897911fe261a1a4c1a91d660cec362813b233a15842ba819302a205940af857d101e1fdc19484c50a050cee3a581a9233a158480e86550afa203c40d8e4b0ee60cec5dd80cf21e20d2413182db1332365424942db9c7a0b6a1b4cb75098635fc6c684fd19f50d2680e8bbb027603ac07483a902510cee80e813b035246742b08167030204a4495801d132a1ab474b43298aae150422282f0825319943318129038a0d1c27a8ecd07b610d2163c2c70652132c2b981690a2632cc03780f12106111404c8e5922210b1e265857302d2144c1c880cd196601bc07482c68653132c2b981690a263bd42fb81930c52110c0e29083238232cc2398fc7068a3062191d1750ac229941de8a62858f0ea485942158d52024417f83cf09762f4432188fc827704ec1918215027606a449984591419085609d8323035204ec194801d066e0b1c10a81690692288210ac01d233a25f44d5821513450ca609d81a9003a3acc2b083291266403c5104329827606a449989f7186a1d2c53b42db92e20dec114910b12cd0b1e0d5874b06ea0dc209dc1ab003a04ec50c81a91256151452083a31022) (ReplayFast.packedGroup 6 0x6c57189cf14de042c42a413d897604f20b0c0d901aa2b42025c04b116904be0c7886d09e1046e55e8972823313042618f7d1de1045e0b08856818f15d4135875a80871cf438d401b835e006a011c6cd1096269200dc01b035226fc01180431fd6292c19a81170aca22cc51f80b7148237c440788111bee37fc3ec8e650e5a2924521868d04aa23bc5228f79018e28aa021c0230562006c0d489bf008a010c08bca0514821f0c236810b8cbe1484110404386e61594147821f0e960e4c08588c5057a2a3c52087c3145628fc21f89a50702151c4078b7d1aaa392c06781511661008e00d81a9137e15940228a1906de008c51f854709562ffc40788111bee1fc46ff81171496476c31a832f1d562df40ce868d019e054408c80431ef228ac60d884714921134521411986de0a3c10f8fad17ca2904454845b014e229a08bc023147e286402281d110fa227c52040239432011411c887d159e385c54b401b8036008c08c81170a9229bc251837d11b646e426d41178036008c08c8547022e046c14d8714823704642a28045017e046c24a8387100a13b40d3411b8e96045c1be812f023646dc536412fa37a284a08bc0450a8e148c2a1837d0aca06441ae828f043e23148c3874b02161d8c0fd8a2f2216233414e812f0f9e054452f81170ae23bd43228d7a823315941ae81190342099413d882311c909ee50a88b3141109960d081190c2a128c24a837d06ba25a41c38a6f1d122e043e7869b1bfe22b453341a182320d740d08045051e0df42b280bf0c2a1254251838714de02448458bde8233046402241a19046475a08cc1a106ba1d2c08c41a186fa15941ae828f043e1d2c08588c503f6208c1ce4023804606840d489ea8343006c0d4874b138a273425191b68047006c011835d035226e43fa89c480470114147821f0352008c0d088c513d5008e02281a906ba0ac401189cf138a158c6f891db1022206c4e18dff0ee602dc3ec8b1b20a223fc4e6868d137a23bc0634023843e0a3c46289c30216271440b89bc8037008c2b2801b04ca12ac5ff88111bfe47f4514827b10fa227c4b2427b8aca2ffc4088dff23fa206c3b9880f1c96151c255914d019e01147d68a6f0caa10fc4f4848b0b3a2f6c1f58a8314763c6c13d42658036008c1328a29113a287a132c01b00460994576887c84f70df42b28fff0afa203c6fb819d0bea2cda132c37d0aca011411c917510ee208c74b401b8046159413d8bff10361dcc00d887d113e1d2c565401b80460df42b2827b17fe203c6fb819d02a2392c2a384ab229a033c0228373043e006c1328a171ef2288c1c98fad151e287c32a851b087e31c213dc04504f62874132887d0537046c52d427b86e6159405f8649192221f408d8a1f0d56385c5368a6713be2b244854023835226ec13d8043004615841bd829b13d647e44e7429b84f6008c0218561008a0a6c4e18bff10361d2c3b982f913990a6e3558e17139a271c48589c5136a2054251865f21cd09ee0228265139e0d8411c89c3054a476a132c04503a30a3c1c980bb20e6074405886450e6e2eb212ac571099620940b1816d02bf057c17841299022206c6ff877311fe04a2038c32100e1093e2b18490846b0dec13242218ad6093a0fac59b066102ee05d868e8337064c43240438562010a0bfc133122d054e05c822080470ac4011402b8056386204dc54d0335012e1a98686808b0114025801d13da0acc4ff82af13fa3f2442e87cb035e248c62989f4808b095415f8045197e09ea022c04b0566095449d80450ca203245328639121d0116025809b05660954571801d14520abc02282bf14de24ec1b18a830812054c4c890b9210628ec09b868d02fd054e49d80d706c6232c54185650f2a08c42db857f064a3b047ec8d2302a2054c4088339015a02a403c8e19031e1ef40e48319221d05fe186829d16423a02022c255057e1594022817f186a24b20bfc045057e15944d840458096026c00e80451436276c52c875906da156430b8a571f6e0eb2022c2bf0aca012c04d801d03ea0a6c30b804502fe0b1c3a78234858f07243038319075e34a20bfc9e7076205fa14dc1f504aa012c04d801d0aee1d644f48ae3008a072487141f584aa0afc00e892713aa12c403e8d2301ae287a0bfc6051c65026e0bf809b13ed05fe157817f0aca151404d81f50af6204c3b689fd0d3231144e841f5813600744f6417f82fe026e04d829b138e0b1c2b282b303e90b2e20185168537095415982bf0aca0abc163829b0a8a30d45718a830afa1a64409876d188a27a2163c2b3055e0afc2b282550fd50a6e00e829a857f0acc12a809b1536273a159c74f00950abe3a9804a8553355c6dd88411a050a6e47d892684ab06bc025414180da050211ac9e91362276a09cc699099204e4392422b8d3244b210bc47b10a108565a28e651711084e4868cf082af0584154412994763994519404b813615dc02581b482330df42b2857b11aa203c18b8df714da3a7c509407b893a222a025c11913e2012c0ab8119140a40ac520404b803a046450c89f102ae01ec51f85470aca0d8c8ed804b149501ee08c889b13e2007450c825f02ae159409487c3148215fc8ea88151026292c3d888350eda1d2c1ab8a49148a2e9c4ec82350392180c18c84bb0cee085c3858213147a196c03d91e10b29))) (q (q (ReplayFast.packedGroup 6 0x2952015c00102ce00ac0d881a902b200040898a810252272a015c00102ce00040b2800102ae05c40b081b10352000401889fb139600ac0008695012229541be84bb20a6329a048c00106fa0c5c0f3884d0ee6136c4f2402b800215a40c88a5501222f0c62a90530f9a02fc6fb802b0245064634a831703ce201c426417183622a020b3c1b114fd05960d88a7882c300040d88a2482b300045124157800206c40894145879e409439884ee827300045c78b871685031639e80c51101047608e8aa90d262aba094c37d226d047634a88dc82370df41cf87cd0f9e37dc6ff8eb9042a2e42085c4530d1a206437e8de2820711ac7a240fb8b2603ec6e984191b7503ee20e919681d72ab456f40cb9b1e1c0c6b8407186ba085a036c54d1f3d012e0a28f8f11fd008e2b481910e4215343e4401f8002079200ec3fd0a2d006e3d781ea80172ce428a4001803e000400e839320e60114085821f06de15dc005826b032615d481d875b06561a8483885a7174605940c08897086a008c588400b8016007c000801d072641cc022810b003621fc3a5804b10361dcc1d0806d17b60c444f3406d9472206c3b9859d13ad012e854811d2339002e00f8001003a0e4c83980450216087c1b7857704d6064c2ba903b00161d6c19586a120e2169c5d18181112e10d483780238abe0a2a005c001003e007410f836f072609ac0c9903b135e41cc022810b0036002c3a580230c9222bc39984350b4e012c80e4023803a006c43f8a3f149228ac52089d90c060c4c011404586de0c840e9807105461d1c6478ca88003006c02280eb00da0004065887f038e099474c8379033e2f6450b40f182a616ca075c0011452032e00d806d00021d2c51380cb096e00047fb91a081970004493406d8002042c50c401f803600041318264800309ac00f800101e22f6400d804510fe032c2a4874b06ba15842ba8577116603ec25b85ab069615f41bc862f025228bc036809f11de16cc07540fb926224a453d8df081e3006c022887f01961524000835d0ac203c425b85ab11ca0de45ec8a0281e3121c49240cb8002006c3a5893b17b228ec18481f8803f09ac085801b008a21fc065821300021d2c19a8feb0ac215d42bb87c31256290452188b3069615f451f862f102201b46ff872d0d1a23bc2d98bbb019e007c50280eb85d20dfa00fc5610afa205441a8783101e392c2ab85750326042c32f81a10682007a065c10b1fea0002055c91f175626e203dc94f02c22a9a03cc99d023501b60a980992249005622188808003006c0228001033e099403d80790aea01b432483731212389435180ab096e1a341588a6d0f76284c0cd8fc1086a0dc480e801517761b140fd8a39019e279c3e0890104021dc2055c001127101e608580011492093c4f1876300f101ee000810b14920114000887f127215841db84b7046101e611090a880db00040858a488057033c7f6401f879e28f2000c01b00020114414887f062e467415d4001805609ac0cf801f0156011425b857f10261db471286a30d1a0dcc48486490aea042c62280011f8210d480e801515e1000643f8e250d1a0ac40008307061a042c515857f10261db440a878300160dcc48486490aee412406790f50206029c8888443088a01b42cf817103e603c2000c57f10261db462288150f06203c3db810b0e0e1c2c36286cd0d92180480e8655140a000406780d920922d32000cd230206099c02682890001007e015826b033e02ac085824f13c63ca42bf880f1c9615d42bb801f061a0c64515904902ce055c06784c1148204e450280eb174601e40658afa803f042c12789e31e5215fc409876d0ab201141b983950aea064c158857702b2281445f84c1148201ec515817f0d9a1504383868d0e7618fc2338011002e007c05085df212a03ea03dc10b049e278c2ba904902ce055c06780eb174616bc03d80799a4601e44218a3c82b315fc4078e4b0216290409cc4e5147d02ae085892a8057006c0d3802b19e20474499402b82b200ac08584b7125500ae0d3819f021615fc02288130eda09ac0158e250d1a09b2036ce250d1a19241b9810b0cce407436288210b3e1c1c82485d5060e21240368bcf06a60a5c5a8402b821615fc408892b10261db440a87830ffa3f94521889b147e1a641158145027231145159049019e2f1c69180ab005509ae00d8265821639fa127c00b008908c62be822190361dcc48389e6833f3f4c085c01b03560114085803f0e9e1d4c085819f008a071c00587950ac21f142be8815106a0e245138209164e27520cfc1ab0e9e067c8ba82b1021601141b5800b10fe0a342b087532152205441a8221096e0c8c45989cf150608c419289e90c063e2418c913d1ae5067e022887f0ea6067c4e68c9d139d067e022887f044212dc2bf880f102a37dc41a8f79021601143a9887f05620e2410486550cca1cf40b58a39096e32747118af882d70c940b5819f1fc6087c146836b11d62f943ef4221808a1d4c49c887f193a24ea104c21f051a0ee20d3c87f0089042e3a7810a8343197c452824f0cea029c21e862f21321502085c1ab008a042c0d0887d0036002c3ca8c9d0ea6284a0d0c10b0a92006c022800b0f2a15840d084b70afa1dd44078815138a1edc41a80d90cbe244c33b8267041226d20d0c01b123e221c498410b942a) (ReplayFast.packedGroup 6 0x1d4c3a8824f0ea206a401282cf0161041e0a8878681630b1c03640258ea20b1c3a98025020e0cc40d4824f00db0bc4015c1e700da0aba012c751066215c410281710f4e198c0ea8adb086a1b840128e5d04e61c7c04885c90306099a012c2050ea200942b881710f4e198c0ea8adb086a1b841c9802b1932051c38f80b10b9614ca015c2c70e3e32842e480910242045401582bd060a36e214bcef509962b9a102cd470ea21d4c3708297091a0a4c0b082050307060c16542978e3e0b5482c829307860582149c293051e0a5a1c2c4cb0bfe3bd40b1815e87031b6c79e437b9a1a13f46f1436b8bda2eba1b4c4bb097208521b2c62b0a810b4e2a682d309c50d2e2508090867b238437786811faa111459c42f99b120be41c043198a0e143423942ff986e30ec3368c3c85f33624336866f1b390b662fd80750b6109e663c8279182a3192128c251074e2532164c36901f703ec21d8090858f044c19842bb9cf63c8422e862885032c5c7958280851b0fb4048427981fe03f4603417f887205fa132c07310c108a62658f0a84130dec1148ec31a61071e8398044815f249c0578a1c8357215c441419ba32602420bfc34b012105de0bf8696812302440bb874d14b105de0bb8a3d036602420bbc17703360de41be8a2d1e9e27020cdc19b140e02440d5875114ad066e04881c70e4e383c3a88a5711320e7c04d8a4d0f9e29446ff820903362702104c177012215b44c88a2d0996154c1c981930a82111419e897f1cae1a3409b82c91d5a01c431b8a1b1c1627ca0d5c177038e24b43938e0f01220dec744809b0f9e29446ff81ab1382353c28e905117861a346fc8a1a835706b4048417794a602440e381770355071e0d88090835706b44e0419b8f9a37dc4968eb9149d05de2b48361125a37ec06b8a4e82d70f948ee83e282af0e4c2b741199c0e174c16c84e908860f9206ac1af02ad034e11686371ae9016606981ab02c2066c0d787530e9e01640ac811903ce085c06a860302d63d9c875817705760ebc5e54177875e42fa08cc75302b203541b2811902d70ebc6b940d5863205da069c1ab02c2066c0d783250ea61d3c069805901aa05ac0ac82170c060c646b9416ba1d605645e5821681ab08540e3826505fe0be406a831904f10466301821681a705840d782150e9e1d4c19283850356066c1b5828d043e0d9410486650e7a034c0b58d3309823b5c7588d8705f218d416340d38cca087c146836b17ca034c21a8f7d0ba2173408c8ed715c908261c2820886cb0a341b58daf010a17141b242399c1a07462ac8220833706bc198412f835e085205dc559032644ec62184cb076601bc05083a9025d00fe0d8802581760e4c83980b1051e074411c836f004a066c053821304560bc42a7863508b61fcc42d91fd007e093a1c8ceb90425067e0b786ef05563bd40cf437f82ca07840f3435982b20d7412740a381460d62078cbd90eb5027e04f857507220ba41bf81a301e10e4604f88ee86cb3bf4435434ba2da0d2c1b28c4a8713180c18c8704870f366c3368d9e8703365c3358d9886870e2c1a143719c0a25fc02391ba815f02bc13142bf8c8623d2136c27b04da0c2415f4083a16e19dc301808286db47f411543698c222f4430b435b961e2a4c57f8ae906b62c2208ac6132002172408a43638c8e0d8a10ec21d182e32941008c9a843b08746088203181d0876107821c86cb104462b436387a23baa1a9cd35234a313c616434b883a2c521a4c8811ee10d1e1c78c7486830d1484f43298aaa31a216fcf4305be173c194428f83620a3a148cec700e63f7a147c1a9051e079c15782130522093c089835b05e10cee469809a85b73e941f18e0718310af624f84a905b5099e1f78c3884c7099c4db81ad04c5099e13182bd12461d5419d89f106fa099c1cf433b84c61d543a6916713e10af60d8826284cf1f346fb8eb913e905de15e830b04cd04762cb817681d7047407543399ff22e7219ac1950a7214f40cb84df004d0cc600f82148653011c1f4425586c23e82015c323005609541be832720a633dc1154255835e093a036c35b042500ae191802b022606bc3ad402b835e093c1be83c5064e084c1ad81e700da00ac0ac8361073e1f3c6ff82551cca0882036ceb5047208840368262864f044c178432383520aba12ec42d007a0f9a018c5fb04b9000600080308227000408942f580020bd2182c0010db10bfe0008b3485f300045c942f180022a0216dc00116fd0b1e0008b82857f00045ab42bd80022d7a15dc00116c10ace0008a78855f00044e542a580022b1a151c00115690a6e0008aaa8513000455f427b80022d9a136c001168109ae0008b3a84cf00045a3426580022d22131c00113f5093e0008a468463000445e422b80022982110c00114e5085e0008a7e842b000449b4213800229aa0fcc00116b107ce0008b6e83cf000450841e580022b320e9c0011685071e0008adc834f454478141a19a4e36a41018d52833f194c345410981320424881419b843e448c71440f78022003c05d80f68323144c79a851480171bd400541718de231f20b3c345107505960008a3682c300044f241578002291c015c0010362044c54080010362289401581b1035200041b08a79139622ac51b402b800206c4512800100560c9c0d8803113ca0c546b840918002)) (q (ReplayFast.packedGroup 6 0x1e0c809822b042a01641278217062e412406785750426129c3c280a707421f443b687d3106a1d6c05480550caa388c0b040a98aea085c02c824f0d8a1bcc39e8b8d1f02089c11088b9038a0ba4876408380b206d2017c083005e0852041c025009b0ac406a402f805e084c000816500b21d2c063904905e21954067876a805f0164731400180020bc4017874b042d00be02c824f00020bc4163815911fe1f4c41a87cd0f7e392c6fb8309053a044c10a8379046200bc12f8393009a43f440682ed05661b1436586c70ae21d2432a821303fa3f7425383370c6618c433b80cf103e180c05b87a91d290136000805905e2044c0da8151005e097c000805905e2044c10a824f058e056447f87d10eda1f4c41a8783061208c40cc8bbb0426033c2539013020a1e14115804d015a02a405887610ed2020c3c787a90b2a196c0ad86cd0f820e240f440b1858e056402c824f02aa0494159807106ae1a64110402f85c6000402c82f102261bec12782c702b223fc3e6830906be08b40f38295043600bc7b4832d17b900be37d8059049e056418482e3065a2f82000c059049e00041878160800318dc02c824f0e4e1c841bc835f04622fc412a87cd0f9e149482981150a9a1edc3d98dff0e56000401781e7118e086c47987c7046a170415086590cba02c434e402f80b2093c1bc8bf10fa620d4017813d0eb500be02c824f06f22fc43e988350f9a37dc05a88e9005e08547ee8212816b0164127837917e21f4c41a87cd0f7e37dc11888e9056600bc10a875b0df63de4157901d04261b1432b865b094e0bbc33c829d054202d2017c1a9055e3de4159400180b2093c31b837917e21f4c41a8255022a414c116823103be034c0f3802f043204bc67c8217027a01641c9828300020a6209ec6550cea19cc24a85fd0cca0094109889503c904be02c824f06be18dc1bc8bf10f9e37fc395868d0fa620d412a811520a6056409786550cea084c7a481e4825f056401782190462016412780d303ce077c1c9828300020cc2058c6fb0eb500be1188059049e034c31b837917e21f4c41a913506be1f3c6ff872b0f661f3412a811520a6149429087270e4208b411b80b10f8e08cc053802f053e0a842e0812f0392078c1018679035e207c404882d0ece198405481e5027a08520e4c5c10462072c3d0875f035f195c109412fa26a202c339875f04060ed2069c63706f22fc43e98835226a0d7c3e78dff0e561ecc12a85250a421f3439087d7118e086c47981e1005e1f1c2e082a103961e843af86590c3d016609780590762007c0ac81af02ca1d4c10b830d0e9e0bc434a8263075e034a0d7c74f05e20ec402c826302c206bc192833102b207241ca8211192e3d6c7b1869b09ea08820a6c14d0eca16ba1d1c603160d08466908f59090a3d8c7e68c3f0422366a1cecd8f1afa060c6c0439b8aae0eea1ccc18d01f50e560e48d208723186c40f438b9616376a1bdccc9192613f465d436d997a32ec0d18cc286d332dc65d818319850d9e6438c7f030632021a1d1bb233227820a7c2d1029d0cfe2b68628864f162c0bf4323837e0bac36a4305801e0f9a17dc13b03ca37b217acd011b4613f46d8429b8536374216ac7810b72075c72442cb83aa0b2a0e3c38b038d0b3e47082be851f044c178800186460a3c000854d059e0df47cf8262859f0ec412742cb827619e2000c00102260ec43ad42bd86ce098a000c001051e3f1411042a58276374a151c5c9164905161e7814502be13bc221808b05f50a6e48c8de88513065c0ca88828503024409d895c84fb00f40b5427b92562ef449d426d94b62264537426b86fa32c45338a6d229e29ba133c5511f2d09661b7825884bb456c42b832c840b26846da41fd87220aba0fcc409079907d620483ca83e710241f940918c0a02420f7c41b012101f603e809083cb127c04841d5896a02420e9c419012106ee20b8090834f104c04841a3882202420cec40f0121060e206809082fb102c0484171883a024209dc601012104e61bd8dca824739b4140400b8ae2002a090c719034d03de07b903081f316a40fa40f18b920972073c57102e103363a682c681630de422b4089801e219a03dce2f236a03ea03cc07900f500963a88025011100ae1b682f0804b13fc3a580250ea602241ca80cd005603c417a402b8112068c06780b1005608541d286550e96009437083a10f9a1f3c7258dff0272129c28b83eb016f124c293848e811307f4015c0b10dc20094000802b0242039c3a98359064e1e9c32a81a901f204ec0f28b5d054a0e6c0dd86e9016e115413e808906d2048a09dc37d004a0c9c0ac86e10ea60d642b8839f0f9e37fc73282130f9a37dc1be856b033a41ec11041218ea6093c0be83270056048409d811504423c340b2417d804a0562090c753004a0c9c01587a70caa06a42b886e102423cec1f5817d02b2414c11591fd10a6217c434818282fb0a2413581f304f615ac24c843f220a399c2454121864e1d4c012835900561e9c32a812103e62d7413d4121864e414c01587a70caa06a401285710ea61b84090826d23fa214c0c18309053605f40e9418383f20a8c0bec56b09320cfa090c32720a600940ac82210c760592073c17d01ce07bc1a1402b822600ac17841158a9a0882015c0b1035200aa058c753049d009619587510662) (ReplayFast.packedGroup 6 0x132c29e853b004a00840898189030a145c11387790862173c104874108be05ec440828f0c4a0b740bb418b930225f44a1898312ee05561be809a82030c446d240f789960a32042c353043a03f407f8c091802080c6014021810a18740128085031a03ec0898129004203dc051846304be173c0bf821108e6134403f81d10a16062c0da81010c920a62080c0fb1e421aec853914712623aec0f28dd8810b04a410880f703a2061c0c681ad0452021407d817f08c6173c23b83d307f23d34013819708e6142c26881c100fe1894052805501e502160c3871d044d008607b818700420214321822302aa00840898101065905560c580f7010a1cc410c86490042061c0c6812f04520552080c0f7031a03ec231817f010a1ce439886490316044c094828f0532457c8a38be52076360c16a82be810b021410880f703a2061c0c5818d17d208ac2658e5704323f9c85c85f720220f7408c4085830e008407b81d1033e062c0c681ad02520214190822701f605fc08084630b9e01fc79080a30a161aec15942278b8a088a042c021010a03da0cfc21122e104060bf80fb0b9e01fc0e8821108c63d3423b822907f20f4c0e08027201a1894052868501e502160c6811304220cb4097845f033e3344042807f07a203ea010c21101ee061c0c5818d035a044c094822707021c7401080fb0b9e01fc07d847705b208a47be829905fe1afc0808d8285b33e9481881d521ad0b561fb81d481ef009407b42c7913224ea07bc20901ed08a66a890c681ef063410880f70c2e028c07d916b02d3082c11440f7830e06340d6811302d203ec0bf85cf07f2192c31182c70642200407b820b04560f5c806850a81ef19441b785cf0c961894797851907d2304c16f80f7116a0a4a163c18d02d203ec2e78f2f02260b1a167c3871b150b1e668832c8567451c853405980b20a62158cddf1bae068c6e742af9b02360c0be8d7c854302846db8db5034636ea050c0a11b8e060c6e940a182fa06ec6e54001814200020acc15900010a7e41e800081ab0354000429d8652000214bcd450001027e04f800084fb09f4000428f85aa0002133c26700010a36415800084bf0cfc000425586860002127c2d9000108e67248000846f16e4000423593c200020b5c16b000108ce1b8800084630d8c000422b9c560002113c711000108864738000843725fc0004219a376000210bd1df0001085677580008427393400042118ada0002105c551000108263a68000835b06b400041fd897200020f7c757000107a63a8800083cf162400041e38b0e00020f0c585000107462a98000839735f40f78c388393162c000415782ae00020dacd8f05fe06ce0b88d82836300042b68713052d06be00085530bd61f742c086668353165c1f3419d80d221820cdc4370335020e041800083330c9c00041738e3a05966908165131d05a61f8808682cb07fc1058c2882c322041c2415b82a605ca00ac055002a142a050c0a1013239320acc75102b206c449c415986c245dc3e68df71d7229b20aacef7059d04be000858b025d04f60ea81e519c904be097845e81d73aec0758693165104be0b7812f031a2ed2097c00102de397437a8301064204f407d8875064a0c1c088812f0dd206b40d88e2b02aa39bc00782db02b218f41a981d51d7505664ec89b504d624820aac5f319a104f63748616825f05bc000856d0b1604bc7158f830dee3d94737800f1e06046607d81190147028c5d2412f80021d343748d470ca504a60d88000822b0de46a1411383660002083c28d1b950416017836481b315d42a040d58aa6209a069cab716c62d4c4ad8b5a819f179c19140c79b6e31340ce8dc68177142c7b840b583a63162058c58f09ce02b62cb801f803e005c737409f81f6027c06d40a397ee05c45fc409f9c92188c431401b8b1a179c00d88448107162c07d406d98b2069c6e6405983620a3a026cf3f1ee21d22025c777009d00fe6de81ef1bb900be05185408057074c6de401f8b320f6c2244001805e00ac00f800104c600fc02c824f022601b2017c059003e044c0ac804d004a1d6a015c1a9003f020c0178059049e085400f815902c20c541d087d10eda1f4c41a87cf1bfe0004131822b005612bc1b9874b042e3e241d1862f0d1a1a640e8873a805f085401784a7042500be10a8059049e007c0ac8161062a0e843e8876d0fa620d401781650002098c5ec82170eb639dc1d1402f842a007c0ac8059049e0c241bc800104c623fc3e78dff005e079c05682b322520abc1098161094e027c02c824f042a007c0ac88ff0fa21db43e988350612000413182170eb61b3402583730471027e3a582f10056246c04f8220815b02b40128059049e085400f815911fe1f443b687d3106a0c241718161065a016419b8213004a085c10a801f02b21d6c25383a30d3205a405d8220815b01641278215003e056447f87cd1bee07f2054c025065900be1098059049e085400f815911fe1f343db8df701b207f40b08059049e085412f82e3003e0d6427c837f0bb5000602c800102ca00bc0ac833103520abc16382f1049e02a402c875a8153041c60d402f815200bc10b8059049e044c0d482f102520aba054c059049e00040b280832092033c05481e70412084a054c21500b2093c0178217062e00040b280832092033c10983a10fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x185c108851108663d0c74188c301721e02017c94d136605644cd4021803e051c00e8211025206240c084610a2e14bc29d853d0bda1cf430b84330b92031436e83e901ba3ea48d388c2803f082c1088021005e06240c081491dea2fa42fb80410c2e028c08c850b01f6007c1194041805e06045f482111dea05240a58189004200741fc83a9008203ec1ea80c48083065c2fb820b0fc6086c46f8529038900be01084cb003a086414685d3005e0f5c02087e304422fa40628efe8083132c146802f07ae086410582110202108c1fc804110e6143c806818f09d2111c1818209063d010610c84cb051a174c017810107ee0fe421183d70042082c0d6821102520074115818702de3bfc0cb84e9088e39c404e81c503821a9c341804100a63c7c14982f880a708441c98055020a0dd443a825704e61a7a020c4cb04160844361827900820e4c02a810504e60dd41218c1d13aa07ec4ec40419e3e397c020825101a629b42538af680833a1c65a80fd01fe302c3358c0c805f132c14682190042084430b827d04ce04040518011001e21bc27440218996084401090b904320a3430b83dd070a04042fb8f3302310086265820b042206240c0814b02863bd40109083079e051446f80fa804308440c48617014603ec12f83db0886058200ec211004a05a4017801d0996420c8e082190c2e11cc0c480a2803b08240898169003a191c01785d1004217142e780fb03120b74020802500a606b409482991a4235c4669818b013e042c065873d059d027e08d8b3c803b05a4012809f02f6007407080c101d23c5c28b8239030a0f4c151817e81d305a40078013002200942f98e6f11060f4c16440e182d208440bd802f01c201fc26882ad02bd03860b4821103a205ec0d681291e2e144428b8f4d09a2087477f401d82d208440e8809f02f600bc0d6812902ae429c079834d02a61a2c7be80e91e9a03847628eff003903a60b482110a76118c78b8aa10bde03ea070c09f02d20304089817b214e0d3c1a28157047201241498252813f03840b4864d1c62110c31280e902d2074404f800f022600946688375004206b409480f50e821ae414c8be481eb04740ab82951cbe03d204fc03b1766325c04f40f5823a021c07a83c306b503a6089821102d2074401284431e9a33443128375023a00bc010812901d2073c0ee8a8f07261d0414a81771dfe009c28b818f211a3cca0bbcd21023a005c72f808701ea35c41e18cd315dd0386089821102d200940178053004206b4094862f193203e40bb81cf098a088c00b821d023a38c4113822901e6000402a83c50a12080c0c480e0845319343128e31023a14ec012802f0042029476c82290a0a429c1a6834515c108a60438430844f32640e7853b005e05a401280210c2e39bc7d2817f047206240eb82dc843b005c10e4223804205a4017817701f2326477f802704463df40bd801c844700840b4802f02ee326477f8113004a073c29d84c500a604a431780c304720f147d288830407063c09b815504c6080c11182c305a6290a111c37d1b6630c42a68a668407292c6d98a6e82ab24e4495893b02aa24ca0e7c1690422057e046815e82ef051c83882dd0c9a110c147415f804a084477f80270a260fe409086171f4a03ea046c1d1032e389a017c21102d20744012802102521734398808d1dee194c63b86bb19320dbc268819f030205b416b81cf1d8a009c76e81a5005d02361088169004a1cc42e684cb070a1bc47718c990d8202340af861700ca04620b4c025004205dc0b48bcc82ef05dc0898a3f022605dc5208053022600940bb8203113e28140738086840704a40898177040600940108edb1491080e101892f094e2d92101c4af093226620b4c7311ebe19440b4814b06de0d545f2824705ad05de029837d004a18bc0bb8209040609b406b856b1d721e5c3cd8df71bfe1dbc3e6849b0caa22c454183a10622334451d420386fa21dc1cf87cd1bee40841364177825224bc029837d04120b1a0b4c21102d1014e0d68129123e014c0d68113041226fc4e78361138622647bb83790caa33444de4053835a04a448f817700a60094111822704060fdc043420383a20844219846308ee0f4c1018540844f08440c284030a25088e0bb821100a6009401081ad022604a408083f704460614550819f0dea2a2c7be82991ae1088e10880fb08ee0f4c2398203866a2e520bbc21100a6009430b81010242028c23980fa824308447b28aa0820311840c2817e80a7009401081ad022604a431784cb02ee014c0978209138e04044a38ac1158604ec34981d51ba604846ec4101938e04044a6894f036b04544a24101836a2b4456f8ab9094e04020dac9c70a9a44c442d8835059627320bbc1ad0996271c0128021025218bc5e68209123e270c4e689cf0a9e12bc3498ed31f0d014e26884cb004a00840d681770a0a0fdc1fc8f7d1dee014c201810b1399014e089802509a20afc2658f7d1dee1414283853d0a5e00840d68129042213ec4e6810b0b8a328400a8cd1052a397c1738053128a129c559417789a613440d6812902ee10cc0bf847707a606d40b685091dfe080c10ecf7d1d8a039c07942038a7608244318ed50c4a429c0d280a4836b05dc21983c5035a132c4e384d1098a0094010862f031e08a409b82bf139a273c34982d282ef) (ReplayFast.packedGroup 6 0x84427d8bfb03a211742a0850b0a0e379c68782eb037e1eac3d687910ef601440278cdf198a011c0d482e080c310041ff8597060900fe2fe803e80bb0174641400d801a368a02fc1cb1b1d017664081a3190d016e2df89e28037031c00d8c4702fa312a01ac1e503aa255a019c18505e9006e06381a703a636d2006cda903063682004cd651bbe09846614005825206240c28005005a2fa428b846108de14f426880090036003401a842b1106007402b8d2f1aba23b466c81f721420bdc01982e31e36089418e91211ba1015e3c08f430172035201ac00d001200140c28129005a04bc0fb8d5c801b006c0048005030a04a40168be901e200f40c68189035a0034667803521123c8470382dd19ea35946518d19024a06dc01982b50b7608343d2895101a22a1a01ac185000a04a40168be901e20024006842b003a359c6b2866f1abd003600d818502520014016846109a214f428b8be901e211bc01e818d031213ec5d4806703ee428417b8093004e0b8c78d8225012a448416e80351a1a337469b805f024a003201ac035199a338c10682b723dd00d62ee803519d6344c019831c806b017c065401b801200140c28129005a2fa4078818d031213ec00d8d5319aa34046d18da903ee049402f85dd05c60322006cf11036e00cc006401b801206140c6812f03ee354a004c129000a00b40c2818d0312002400d8da2805b00f403484230125006e01e821109f6006c049806500d203c47038d0919b2372c3048dd08037108c4768d0907823362004c005030a0fac5f480f10012343400d842b003a342c3378d0e803734340d181c91a150026002818507d62fa407885e900c2077c01e8189035a04a427d800905ca006c0f983f5025e4224790802d1ffa03840ff8d36805b076c646895301ae2a2200dc2e503be1fa43f687910f5e05740f5812503b50026002818507d62fa423785e900c206e40c6818909f63354092800903e6220c3f680950ed200b40198c7b1a4e471c6b8400981e236a40d181c91b4900160e4800500b606140c68189035a04a427d801d0012015c01a8dd51abe336c68588a3003616f402e879d08a2031201ac05700120074002805b030a062427d80a1014a00d46708d111bca01742de844f018900d60c2801d013e13ec0948189030a016c002801d0012015c05080a500ba00d4018866b0806337c28b80c50b6a0daa01ac05d0bc606e42258451089e04248818cdf198a025401a812504c21d843d481ec818b00d40928f1303e90286004801d000a0284052cd670cd635a2050c009030a06340508dad05ca3442050c18d030a007405040a3894e24ba050c09f05ca19ac6d5409f8cd6343a02bc009003a001402d8189030a06340d6812909f6388400d81bb02fa015c04f8517239e028204fc4030061015e6ef84031b9d006e6af8dd719b6342c4518cbd00ba178c0928261105e0572004c1850012100c074400983ce00940c280af018a0074002805b031203dc0c681ad022604a410884fb1e9a1cf428b8aa1060201a479884d11106082402b801b089e3a1c45180d30011006e6b38dab1bba343c6f3805d040e0b94380801a80af0824497809f00ae0a4c14c900704de10d405280a7048a028c57e85d9094e1a342ad8a6c818b00740c28237015f1cf47ea4057965a35c454f8af280130c04524899312ba0c3c8c44005831206140c681f7025e001441b845f0852009407b82091a8e1cf4329810b09ba29d2002c189030a07dc0ba812f1106025414482e300b6063427d800519c236b46888035024a002421385171b9e17e402f80c4801313ec00e8dd71bca16f422781f50fb61e340ae805700be331c6e78429001100160c281f7025e00142148427003a00c6334866d0cd63772004c03105f100160c281f7031205d4097888305120b8c02d80f7031a044c09484fb0a2e118478d86c5214217e417b82f30dde131429d80af001200146d18cd500be1784065c12501933bbc0f940af844a2364143823d053100261388cfc800b089404a800500ae017c65d82711b01001617180c519b217840f987e50fd2391c3d1879102ba00240028127019633342e18ea703f2112c2a580af19c6138479687fb0b9a19f41c88cde815f333434682b705ba073411680c9015e319a065cc6d0195031601a812502ba1e3c3c8878b0ec21fa409f8591036e07cc69788791ba1016e0c2818d031213ec6d08d0319ae049407a810103ee04bc0628db500b6017c6df815d0bc21e443f481f280b7040402d80dc818b040406280311af904060c2818d1b4203d40c48cd71a06049427d8d5700ba05743c987910f5a1fa415484031a06017427d85171b6a17a40f991ce81eb340c17182e503ee355a062c18919ae0614681818d1b422fcc09484fb01ea078c213812f22ca03144008d2b0a16355c0ff8f1d1b8103d606e801d1b6e36fc3358dbc81bb32dc09480dd0072072400e8db71b7a03d4241866f1b7503d60c280e98e7a145a06ec12918fe03740e48db681c3081c7fe40dd892a03f400e80db078d032e0e48430802f004400b8092818b14ec09040a395762d2c70e8b64813f27645828b0315e60454580409d85ce2bd4253895280a7316c69e82011ad5008601080410b92430c0c684330c2d01060108c99003e007410882091e32145c2888187030a05b426886bb05ba)) (q (ReplayFast.packedGroup 6 0x213c138822d120a0da404b80b30efa1dfc00387a5039a00dc2da8d05038207c4673402d8252005c0488113001606640c683c3052601640d081c91ba607a409e81c700d9005e094800b0332005c00281ad1bfa0724016403b9a6e07fc6b2402d831a04a4150805d06da000c01e80fd1de62baa005c0a7007617ec031802d008e002c0299160814f044c023806307a200b40058053007607f40e881c10202110c05e80a708fd018e023800b00a600ec03185f30bee17ec05f8103078502fe0fe839880c7011c005805303fa018a043c3b100b1018e07d80052059014e2f78421042608542218f73010d002e02381fd00a600ec005811300c603ec23b83d1017a17ec5d88fc1038102f602c8c6280c701640c68005162e0f0a029c113008e10842f7800b007607f40e8805303821604308805900c6029e00e8b1680c7100c0b9405383fa1714210852d046e1b940318403088a014c05e82992305018e58b88010dea11c2029c1290185002e01d804703fa074406080b901ea018c2f78f7d0dca16047b981c100a62c5c005880080a707f43728237080602e4060805307f2009c05383af07620592053c53f0172030400580a702ca0924149812b117d029e64c832c80a7171c14f829d03fa100c2fe80bf014e3f7c00c8113019605340d788d1060e0424022805312560e843e78dff02aa3e42029c29f00a60e843e78dff04d62c6a029c98d00a5042632a80770212271c1358b6b1c3a2d3a084c10907421f4c41a867704d6129c4e241098212042c5a98b711c3a2b02085c69300a504265aa8b731c3a2b0a065c2c5053a171c201814d01ee2c7c47b80ca81ef0a4c049c3930095018e07a80b9017e030401d804703fa024c0348027022606340c48005035a2c5c0ce80630786012c126834d0dca4792049c0f50126011a07ac1d1008e030405c802d08421194082803b162e458201dc04703a203dc1e987810076119405c80f5020b08441fc8aa481eb03dc01d91c708ee011c07a83cf005a3fa40828e550032135c0f0833908e904160fe85f305f100ee07b8781008e0f440fe810107ee0fec01d410183a207047be91c8807703dc3c0804701ea00ec0878e25059a21d41e983cf005a3fa40fe8e5510c23c3c094832b035a061c08086d30ffe04140d28152820b04a40778285173e1b0c12880790aba1a4c499410182260744461882704ba009a07bc04703fa03d41cc803a81c3074407040f583fa07442f784210b960704070c4430b02075c11c403b808e07f407a8069084600ec0028e550b2e076407480e081eb044c02381fd03a203ec7f483d107a61e045cd8d4b09b23f0c4618fa71ede07042f985f7020103a61238245042901fe0e0890503b1011e094807f22ca011a03fc29700fe0014023c04701530a5c041407f9cba38bc8b040479bea04a407480f50be601fc02380f70bae3c8426c8742808f3cc40078f3f042200b472e8047042e0aec5cd8f27059a0862023c46b1e6201cc79f802d1cba2f0460e80471e4a0eac373836f022202a207ac1c901d203d407b85d71e4213643a185f702070ec4080c157052503de0168e5d22c103d60168e5d0da64582075c3191ead03a60e4802d013d01fe2e7807e813f027c6c7402d825200b200dc4330035027e0d98c38813b074472a81c10032110c85a409383fa03ea032c0d1092a019404e8093001e023c04f840107390276094802d00ca03440c28113025200144f185bf1b1e19b439e8d908127034424a80650126038404e409380ca04a404980690739027603280d1092a10c40028185031a04a44678b1701a60272068c1c91b050196094811301d6019406880f101d1034627d8c6b030a16fc0688d8280cb10bc6c18185085a10bc27d8c6b031216fc07a860d0b8a40dc0f080650dca02340d540658252019207ac36b0b7d03c6216829681d700144f140e9892a100c15740e181f610c4002818d162e2cb206ec27b123d034e0c6830081a310bc8e7400982760022067c59b2191032e5cc899f04a203ac03c40c98656185a063c617030a0a4461740c58726198c2e2886300fe0904126819f024502ee23983e8816b322c0de8c808163044c09489e2815b044c49540a583a211fa051c129012502861088190813f001407d409592ea26144aa830b12ed01de4998155129e251c0da894c80db01b418d830f132501b64cd83131309019603284990145019649884af14b5017e266867f046900c601882b080a30a5402f404f9d4e390401b404b853222ec149403f80ee2532008c011039200fc0d38dd4802300440e4806d1b9100fe00881c900da3142015c53704a9004600881c9016a3752008c03f1bba012c0088bfb236a39d477d800f231a097c0158ec6809700fc6e185ef1df6341c8da84fb009e39746ac801103a22fec30b86fb0056142c6f386130b963714696867b0402033a015c7131fa900460278bfb0022012c0158db8809704a425f40119c120844025816b0022003c737886f0b2e0f842748232809f00fc6248c5f0b9246d473a800f07ce06c4763403f807e3162023c1d108ba02ea01fc047007d012e0588cf2808f05c42fe8dd5008e101427b84051ace3d5c7b88e091562343c6f3846b198a06fc0258c88808f05c46ea8bfb04220aec69c820f008e082c265854108ba02b4620404799da39746b381031912) (ReplayFast.packedGroup 6 0x30405c8051004e220c846801501f6006c49a806304ca031411b843d127a279c4ac802312bd00a60d681e102520164046803903d207f41048041072e220c00a801b00aa1d0401e802700ba0fe40378075206e00a4025910c807b07f401e80c1003a036a02ac1e100b202340208397110607a400a820900aa00a202cc03903fa1b94323805880730f4402d803900b301ac80e805c8073016c02c846307a2074401c805c80b7078409480590c5e016c23980811241016e1e8806d086a087c3a280590c5e0f4c020820903d214f434484d1115222fc125812300b6169c02b406d82521cf402c84630c8207443338f1f0fba17cc58e805b021a03cc28b84d7007101ae0bd8fbe80b30f4402c81ad00b9019e0138ec50132035202ec1e1025201041cb81e9041224141a3807680b30f4c1e881fd03a21cf402c85a90b42189c7e08001020202e4013805d00c600e40bc84d680c707a41048041072e00a202ec1e10252010410483d103fa040405c83d3072e07a40e8810500e601d40a6809d06aa070c03b4059825201642118041072e07a41e987450be6199c02e805f802a248202ec14d0b4e056a02cc05b035a016202dc1e903fa054c4418c2e80b304a40fe900700b2207473880a480b304a439e908d00d616fc49a4057825224ec0948ebb00a21cac42f877300a704a448f893918aa249a028c1291f55013e09489308093078409d8617009a041a023c3ff020d01160948920808304a4056403f825200fa01ec1fd0111007e089801e807710c415040398326036201bc113147d00ce10584ee805b12bc31a8a491f12180c4188e011bee0cbc8108361148100ae02f86f8805304a449e895d12be255419d8958804306340bf4017825203ca00ac1fd0005003607d819d0861002e0948050800f072415040038002166c067817f05920f4c001800718c607441278b17100232e419e4007841200042cd82c9079e0f4c0e8805905260004067817f0b360e4c0f0800700162c5c65c82730029002e329817f025200042d18bc1183a061c31e832d033e3aec1558f2b047a0212003c2a7038e382c4008bc0800700042cd82c90f02001c149823b0726000a003c0010b360b2443a8781019e05fc7f483cf07a604a42d18d4b1e4e03e47958eb70002033c0bf859b05923fa42d188750f02389407c8f2b173e3c7c12880790aba0bfc6c1869301fe24ca001c59b03a203a426c86d3048621d423f853f2075000600581290006001c0fe81ad001a10c400d80e10b963d4c7b98289000231b401080e91d5e0a12006c00703fa000c005804910ea1e041b7800d02a6005c0bf808b0512232445f802182260a4c03240178016044c09480030bae01243c08007079e003400b81fd020221d4305802113c617c42f685eb03c2345407b835102ce16fc69280ba802f001c1e7800310ea175c0e881fd0252044c005846509b201940bf801706a207840f480410a82278c1b584d7026216fa00bc00703fa002c00185d709b201940bf81e103d242f2006c007079e000c3c088750092175c0fe81ad0252044c0058e8b01e6011410f800d02fe050400b805701de387c0149043005609fc03f862d1aa2016a015c283185e0cac0c7814f05722e72014c21f03a211fc12c853f04ea0b446108536802f001c09481fd035a03cc001878110ea3a2c022800d0282002c0bf86d31efa17ac1c98618801b04a40e8800703fa06b4001808b0f3a39c423f86d300c9001e00181290016001c612800d10ea1e040d68e8b01e601140cc8f2110ea06b40a58129184a185c06486b10056063a006c1c90035001e00581c9000e0a5c15040078392000c09481130016175c79081e90c2e007c0cc89e3203e061400384350e7a0a4c2df40078252044c07b80648007001c14b800d000e000c36781ad0252019c23e85f10312044c0fe808f0002005c02c8f7d1d8a1b9408b401780ca0032001c00d00060192000c0011bf9000e00680070016072400180170bda03c40d6811300b20a4c094800513c606240c68029049a092c11c84451bfa061445a837b01a60e2c17a80b505ae03f404a4029835a044c02c8293031204a437280db0f3a02e414b8185116a04d44414017835a044c02c8017052604a40e08f7d0b92036c3ce80928007044c02c8017045a0a4c094800513c60634225829704ee17ac8f58f7300063a4c39e8185040a0a6c17a82b7009d005e2cc85a10886241432087e723d608da006c00b001a001c0e4801b0b920dac0f48c2f002e006c2e4836b0205005e00d85c91dfa1844094811302ca00a400b89e28053061c6a84017830e16fa006c0070016072400d85c90c2e184c2f8871d11a1001e0058007001a05fc235819a801b06140898129000a278c0c680070072002c0d6879d001a019c05181fd0862000c1e88477002e0bd42fc90a11142070469f884f00c9005e0338113025200144f1800b041a019409c8059109e17e4729400d8342005c01d4007801606640c68007001a068400bc20d1c6d00360cc818d00760682003c00b03320194003800b03fa10c41e88199022604a400289e3031a0a4c02c82710202000c2fc800d041a00ca006c113025200144f181850271001e00581990312063400281130896005c048802d00ce028c0098029007a0d9c00682a119ba34dc24a82b5036e03441498059035a))) (q (q (ReplayFast.packedGroup 6 0x7a4004800700220e4c4e2800b0412273c014813b005e185c3178677000a04bc0738fc10caa26f4170815706f20c440cd8881229e0f6c4e34011800e00244e2800b002e26e400e801105f607f465e4011800e08244e78bf5107100360f48026800f0024008801f0276006c005800d000e00c41c1865f0cee20c44198df70f6e392c6ff82fd04d200ac05b8151066602c41f58be9022608245218f6b1495001e0048025003e0e4c008813b0036044c104802d005e00842688006805f07a40048049016100b60f486171bbd009600481e9003e185c008813b00361954089815704120094003c9d90022001c0008036804b168c37580470161004600f801b001600342b5837d00220094104802c803f002400d8033005e007c104838c8067044c019803704122764003c1e90226001c5254033801207a40fe81130036002c4ec86030002033c6e9403182262812016c0ed13d1006e089801a80470f3c0fe90b309ea1b94346862f1d59006e004801b005a1c9c13182bd148218dc08f837d226e09b404d87cf0fa6287c5338dff106a1cac8358028803707a4004802d0e4e044c520837d06c209b48bb809b0f9a299c6fb81c9003629a47bc8a310046009e30b8026805b082453740278012009c1524009835a00240f4802d14da00bc1048a82805b07a44e64007805a001a017c95b000d00ae1a5800680530b2c003402783aa001a012c07d000d00860f08042803f32c4003401d825202aa00cc1292061004e0948e8a80232f5c003400f9c02001a006c0d7000d002e25380068013044c0f48a48800f044c094892b0252002449c81ef035a04a4003892f072e0372004c1ad001204a41cb8007125e033406e400982521bec003892f124e014c1ae87cf1bfe3d44104893a800f04a40048007008207a40058397035a017a005c08700c900260e481ad03d2002400f81290082001c1cb804f00160e4c3a282951b22197c492400b825201041cb820903d2013c49a8049005d00260058025001a185c04181290082001c005802504c6013c0f28009001a185c1cb8f210392007404f8d3500220a5411780e71906469c737400980160094004800d800a002e0948041072e24d410481ad001607a4027802f07260122005c12900820e5c003800b052a0192005c1e1000e01041cb8297001a01341c980610015003614b81988013185c0cc400783c20034004800703d2185c00c800f080e3d5c2838749068a0d3c1a8800501063c84075825a801f003c0098005001e00340544013800e00340e4807a801f001c004800d00c20784004800d1e42006466880210026003c06083df014201ac3a4834108d20072010c12900120034003804104120e5c0f483e70b2e0b845dd807680330784094800d000e010410481e900121cf479f8f3100e6067c28a8001098a00641e2895912be32ac4ae4019800e003479881e900d2185c041400783d2003430b819902520034004800723e238d47908019041207240c28005031224d416e8ebb05361cf40184007801a001a00cc00d0392185c0104009801a0a5c0f481e10082003400c8027041200a40cc8e5d156205340268f3f06ee0e3c1c980091bee1f34028839e801304a401f8009128100a609489351c5e07240c2838b0272079409d89a6804f07841c2401b8392007a00cc00d0032006c33f80010392009a00dc70f0c2d00660e481e1001a07a430b87410e7a241400c83db068e05ec1a4801b0b460004013c12903d20a0401a8dd28037185c0bf8189005500660f0821b009a00ea006c1e103fa07a400c83cf0036008c0068741119e345441086f9099a00ca006c019079e07f4006829f00660e6c3208647099a133c06080b90382009c0458bd0801b0784094801b00320f3c0f481fd041200343a481a502a600e481680fb0052258a01cc1e1025200343a481a502a60ddc80e890503fa00641e7801b008a1a340118935041207a401c8bd1038213348b990b3026e04a40208051073e1f3401e8df700e23de44a1403d825224a201cc0cf0d7a00a60728882801b07f400c83cf003634ec0064023879e07a40fe820900461cf40148039007a01162cb85c7205900f60f086bd086a0c8406f40398b463a4c8164029879e07f414f80e30c8e1882011c1e1071e0f3c0fe89050e921b441a386f3119e3df42e3829e803700640f481fd003d00660f081290032006c0e88f4d1efe1bac0008920803307840948023120a0064118834703d208240208397035a01da00cc1e1003600640ca81e903fa00a42d184d51caa11d4067803a8053000402240238252006c00c819503d2074439e8745004600f449a8861005200e4099823d0b7d00e60f08129003600640e881fd004600f4430820903d21d140ca8475007634540d790731d263aec01c402983c20064430819503fa00a201ec1e11e9a058c057403983c204a439e8019032a07a40fe893510c20a6c014c13108ea031c01d402383c204a410481e900361cf43a2802303fa08c435d81011a2a17cc218817f0052230c288893500723aec0c2829a807306148ad402983c204a40ca820903a2118c2398f4d025a04c40998935053608fc7918eba80473c7c15690730ca5006e020820903d207f401c8029035a006c06d82311d5218bc3108f1f1152015a00dc129035a00a439e8039008208241cb81e903fa) (ReplayFast.packedGroup 2 0x7f409d802f0cee19540ab89b50dd60002001c007022607a40028011072627140058209139e003400986770cf2195431b815704c6087c14589b50bf2000c00086ed2109004e00382c1001100160038009138a002c00c8013000a0b040f48113000e07f410489cf0cf218bc31b826300ce022c00a89b4800b)) (q (ReplayFast.packedGroup 1 0x2cbc00082c1001d00060038009138608244e78001106620e46ff87731792271c0e4800d0046052c1d0831713750006004800700220e4c4e2800b0006) (ReplayFast.packedGroup 0 0x6b40898007137e00240038209139e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27576 : (runProg 6 (evenMask 217) (s27576,get4 s27576 0) p27576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h78 h80 h84 h103 h108 h120 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z5102 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1813 u103 103),Z6717,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2645 56)⟩,⟨⟨(R Z163 u12 12),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1195,(R (R Z5185 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1975,(R (R Z7002 u44 44) u108 108),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨Z1410,(R Z5383 u84 84),Z1410,Z1410⟩,⟨(R Z2211 u44 44),(R (R Z7346 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3061⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4835,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1565 29),Z5802,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7653 u24 24) u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6795,Z1847,Z1847⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4148 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R Z5227 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2037,Z7099,Z2037,Z2037⟩,Z2976⟩,⟨⟨(R u80 Z399 80),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u76 Z1442 76),Z5501,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2299 45),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z750,(R Z4868 u103 103),Z750,Z750⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5998,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1131,Z1131⟩,⟨(R u45 Z1885 45),Z6831,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2770⟩,⟨⟨Z292,(R (R Z4171 u14 14) u78 78),Z292,Z292⟩,⟨Z1335,Z5265,Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),Z7150,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2996⟩,⟨⟨(R u76 Z488 76),Z4770,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z5620,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7554,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5063 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6238,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7752 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5160 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1954,Z6871,Z1954,Z1954⟩,(R Z2813 u63 63)⟩,⟨⟨Z320,Z4234,Z320,Z320⟩,⟨Z1359,(R Z5322 u84 84),Z1359,Z1359⟩,⟨(R Z2159 u44 44),(R (R Z7274 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u76 Z541 76),Z4799,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5700,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z7606,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨Z941,(R (R (R Z5081 u14 14) u78 78) u84 84),Z941,Z941⟩,⟨Z1759,(R Z6451 u24 24),Z1759,Z1759⟩,⟨(R u49 Z2587 49),(R (R Z7820 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,(R (R Z5106 u14 14) u78 78),Z999,Z999⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,Z2652⟩,⟨⟨(R u76 Z172 76),(R (R Z4132 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1199,(R Z5196 u84 84),Z1199,Z1199⟩,⟨Z1996,(R (R Z7017 u44 44) u108 108),Z1996,Z1996⟩,(R u113 Z2939 113)⟩,⟨⟨Z380,Z4534,Z380,Z380⟩,⟨Z1414,(R (R Z5394 u84 84) u103 103),Z1414,Z1414⟩,⟨Z2231,(R (R Z7363 u44 44) u108 108),Z2231,Z2231⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4840,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5820 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7663 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u93 Z1088 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R Z6806 u24 24),Z1854,Z1854⟩,(R u113 Z2720 113)⟩,⟨⟨Z250,(R (R Z4156 u14 14) u78 78),Z250,Z250⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),(R Z7110 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2984⟩,⟨⟨(R u1 Z421 1),(R (R Z4756 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1451 76),(R Z5559 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2306 45),Z7516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4881 u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6006,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2515 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R (R Z5145 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z1920 u103 103),Z6843,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2780⟩,⟨⟨(R Z297 u78 78),(R (R Z4180 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,Z5282,Z1343,Z1343⟩,⟨(R u45 Z2090 45),(R (R Z7156 u44 44) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3007⟩,⟨⟨(R u76 Z500 76),(R Z4776 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z894,(R (R Z5067 u14 14) u78 78),Z894,Z894⟩,⟨Z1734,(R Z6354 u24 24),Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z7771,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3980 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5166 u14 14) u78 78) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,(R (R Z6925 u44 44) u108 108),Z1962,Z1962⟩,(R u56 Z2841 56)⟩,⟨⟨Z340,(R Z4296 u84 84),Z340,Z340⟩,⟨Z1370,(R Z5337 u84 84),Z1370,Z1370⟩,⟨Z2179,Z7310,Z2179,Z2179⟩,Z3035⟩,⟨⟨(R u76 Z545 76),Z4813,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),Z5723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z7614 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3327⟩,⟨⟨Z959,(R (R (R Z5086 u14 14) u78 78) u84 84),Z959,Z959⟩,⟨Z1763,(R Z6482 u24 24),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R (R Z5110 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1824,Z6735,Z1824,Z1824⟩,(R (R Z2676 u84 84) u120 120)⟩,⟨⟨(R u76 Z185 76),(R (R Z4138 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1241,(R Z5203 u84 84),Z1241,Z1241⟩,⟨Z2001,Z7059,Z2001,Z2001⟩,Z2950⟩,⟨⟨(R u80 Z390 80),Z4616,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1420,Z5419,Z1420,Z1420⟩,⟨(R Z2236 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3082⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4844,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5835 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u108 108),Z6812,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2738 56)⟩,⟨⟨(R Z268 u14 14),(R (R Z4162 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R u56 Z2047 56),(R Z7116 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2988⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),(R Z5564 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z7535,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4895,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6070,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2519 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5150 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1937,Z6858,Z1937,Z1937⟩,(R Z2784 u120 120)⟩,⟨⟨Z302,(R (R Z4184 u14 14) u78 78),Z302,Z302⟩,⟨Z1350,(R Z5290 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3021 u63 63)⟩,⟨⟨Z512,(R Z4786 u84 84),Z512,Z512⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z7580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z927,(R (R (R Z5073 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨Z1750,Z6378,Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R (R Z7779 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,(R (R Z5172 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1966,(R (R (R Z6975 u24 24) u44 44) u108 108),Z1966,Z1966⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z349 u103 103),Z4364,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1383,(R Z5352 u84 84),Z1383,Z1383⟩,⟨(R Z2184 u108 108),(R Z7320 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3042 127)⟩,⟨⟨Z550,Z4823,Z550,Z550⟩,⟨(R u93 Z1533 93),(R Z5729 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3337⟩,⟨⟨Z980,(R (R Z5091 u14 14) u78 78),Z980,Z980⟩,⟨Z1788,Z6510,Z1788,Z1788⟩,(R u113 Z2605 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5116 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1831,(R (R Z6757 u44 44) u108 108),Z1831,Z1831⟩,(R (R Z2680 u84 84) u120 120)⟩,⟨⟨(R u65 Z221 65),(R (R Z4144 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5213,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2033 56),(R (R Z7088 u44 44) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2962⟩,⟨⟨Z395,Z4652,Z395,Z395⟩,⟨Z1428,(R Z5446 u103 103),Z1428,Z1428⟩,⟨(R Z2240 u108 108),(R (R Z7494 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u128 Z3089 128)⟩,⟨⟨Z724,(R Z4851 u103 103),Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5974,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),(R Z7674 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R (R Z5135 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1869 u108 108),(R (R (R Z6822 u24 24) u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u56 Z2750 56)⟩,⟨⟨Z283,(R (R Z4167 u14 14) u78 78),Z283,Z283⟩,⟨Z1323,Z5256,Z1323,Z1323⟩,⟨Z2067,Z7137,Z2067,Z2067⟩,Z2992⟩,⟨⟨Z469,(R (R Z4765 u14 14) u78 78),Z469,Z469⟩,⟨(R u29 Z1473 29),Z5601,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z7547 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5059 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7743,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,(R (R Z5155 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1946,(R (R Z6864 u44 44) u108 108),Z1946,Z1946⟩,(R u56 Z2791 56)⟩,⟨⟨Z310,Z4202,Z310,Z310⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨Z2136,(R (R Z7258 u44 44) u108 108),Z2136,Z2136⟩,(R u127 Z3026 127)⟩,⟨⟨(R Z533 u12 12),(R Z4792 u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5682 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2361 109),Z7592,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3303 128)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,(R (R Z6422 u44 44) u108 108),Z1754,Z1754⟩,⟨Z2574,(R (R Z7800 u44 44) u108 108),Z2574,Z2574⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨Z1186,(R (R Z5178 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1971,Z6984,Z1971,Z1971⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z353,(R Z4438 u103 103),Z353,Z353⟩,⟨Z1406,(R Z5361 u84 84),Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R Z7334 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3049⟩,⟨⟨Z556,Z4828,Z556,Z556⟩,⟨(R u29 Z1554 29),Z5741,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7640 u24 24),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3352⟩,⟨⟨(R Z985 u84 84),(R (R Z5096 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R (R Z6630 u44 44) u108 108),Z1800,Z1800⟩,(R u113 Z2616 113),Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z5103 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1814 u103 103),Z6718,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2646 56)⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1196,(R (R Z5190 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1976,(R (R Z7009 u44 44) u108 108),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4496,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1411,(R Z5387 u84 84),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R (R Z7355 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3067⟩,⟨⟨(R u76 Z593 76),Z4836,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1567 29),Z5808,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z6799 u44 44) u108 108),Z1848,Z1848⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4152 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z5230,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2038 56),(R (R Z7100 u44 44) u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2978⟩,⟨⟨Z402,(R (R Z4753 u14 14) u78 78),Z402,Z402⟩,⟨Z1443,Z5516,Z1443,Z1443⟩,⟨(R u45 Z2300 45),(R Z7506 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 Z755 80),(R Z4876 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6001 u44 44) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R (R Z5141 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u109 Z1905 109),(R (R Z6832 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2777⟩,⟨⟨(R Z294 u78 78),(R (R Z4172 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7152 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z2998⟩,⟨⟨(R u76 Z489 76),Z4771,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R Z5627 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R Z7567 u24 24),Z2329,Z2329⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5064 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6242,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z7754,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R (R Z5162 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R Z6889 u24 24),Z1956,Z1956⟩,(R u127 Z2828 127)⟩,⟨⟨Z323,Z4236,Z323,Z323⟩,⟨Z1360,(R Z5327 u84 84),Z1360,Z1360⟩,⟨Z2161,(R (R Z7275 u44 44) u108 108),Z2161,Z2161⟩,(R u127 Z3032 127)⟩,⟨⟨(R u76 Z542 76),Z4800,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5705,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z7608,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3320⟩,⟨⟨Z944,(R (R (R Z5082 u14 14) u78 78) u84 84),Z944,Z944⟩,⟨Z1760,(R Z6458 u24 24),Z1760,Z1760⟩,⟨(R u49 Z2588 49),(R (R Z7821 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1003,Z1003⟩,⟨Z1819,Z6726,Z1819,Z1819⟩,Z2662⟩,⟨⟨(R u76 Z176 76),(R (R Z4134 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,(R Z5197 u84 84),Z1200,Z1200⟩,⟨Z1998,(R (R Z7020 u44 44) u108 108),Z1998,Z1998⟩,(R Z2942 u125 125)⟩,⟨⟨(R u80 Z381 80),(R Z4592 u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1415,(R Z5398 u84 84),Z1415,Z1415⟩,⟨Z2232,(R (R Z7370 u44 44) u108 108),Z2232,Z2232⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4841 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5823 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7664 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R (R Z5127 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1857,Z6807,Z1857,Z1857⟩,(R u113 Z2726 113)⟩,⟨⟨Z251,(R (R (R Z4158 u14 14) u78 78) u103 103),Z251,Z251⟩,⟨(R u93 Z1293 93),Z5242,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2985⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1455 76),(R Z5560 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2312 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4886,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1649 80),Z6030,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨Z1136,(R (R Z5146 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1924,(R (R Z6849 u44 44) u108 108),Z1924,Z1924⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z298 u78 78),(R (R Z4181 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1344,(R Z5286 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z7206,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3008⟩,⟨⟨(R u76 Z501 76),Z4777,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),Z5654,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R Z7572 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z907,(R (R Z5068 u14 14) u78 78),Z907,Z907⟩,⟨Z1735,Z6358,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,Z6950,Z1963,Z1963⟩,(R u56 Z2843 56)⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨Z1380,(R Z5338 u84 84),Z1380,Z1380⟩,⟨Z2180,(R (R Z7313 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3037 127)⟩,⟨⟨(R u76 Z546 76),Z4814,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),(R Z5725 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z7615 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3331⟩,⟨⟨Z960,(R (R Z5088 u14 14) u78 78),Z960,Z960⟩,⟨Z1765,(R Z6486 u24 24),Z1765,Z1765⟩,(R u113 Z2602 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),(R (R Z5112 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,(R Z6736 u24 24),Z1825,Z1825⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z190 u84 84),(R (R Z4139 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5205 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2002,(R (R Z7061 u44 44) u108 108),Z2002,Z2002⟩,Z2958⟩,⟨⟨Z391,(R Z4624 u103 103),Z391,Z391⟩,⟨Z1422,Z5432,Z1422,Z1422⟩,⟨(R Z2237 u108 108),(R (R Z7380 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4846,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5866,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2502 49),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),(R (R Z5131 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u108 108),Z6815,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2747 56)⟩,⟨⟨Z270,(R (R Z4163 u14 14) u78 78),Z270,Z270⟩,⟨Z1316,(R Z5250 u103 103),Z1316,Z1316⟩,⟨Z2048,Z7120,Z2048,Z2048⟩,Z2989⟩,⟨⟨(R u65 Z452 65),(R (R Z4761 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1470 29),Z5578,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z7536,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4901,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1659,(R (R Z6074 u44 44) u108 108),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z7730,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z5151 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1940,Z6859,Z1940,Z1940⟩,(R Z2786 u120 120)⟩,⟨⟨Z305,(R Z4190 u84 84),Z305,Z305⟩,⟨Z1351,Z5293,Z1351,Z1351⟩,⟨(R u109 Z2122 109),(R Z7235 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3022 u63 63)⟩,⟨⟨Z525,(R Z4787 u84 84),Z525,Z525⟩,⟨(R u93 Z1493 93),Z5660,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z929,(R (R (R Z5074 u14 14) u78 78) u84 84),Z929,Z929⟩,⟨Z1751,Z6386,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5173 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1967,(R Z6976 u24 24),Z1967,Z1967⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R Z350 u103 103),Z4378,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1401,(R Z5354 u84 84),Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z7323,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3043 127)⟩,⟨⟨Z551,Z4824,Z551,Z551⟩,⟨(R u93 Z1535 93),(R Z5730 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),(R Z7637 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3339⟩,⟨⟨Z982,(R (R Z5092 u14 14) u78 78),Z982,Z982⟩,⟨Z1789,(R (R Z6542 u44 44) u108 108),Z1789,Z1789⟩,(R u113 Z2613 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z6772 u44 44) u108 108),Z1834,Z1834⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4145 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5214 u103 103),Z1254,Z1254⟩,⟨Z2034,Z7089,Z2034,Z2034⟩,Z2965⟩,⟨⟨(R u80 Z396 80),Z4676,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1431,Z5449,Z1431,Z1431⟩,⟨Z2241,Z7495,Z2241,Z2241⟩,Z3093⟩,⟨⟨(R Z746 u16 16),Z4856,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5978,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7675 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,(R (R Z5136 u14 14) u78 78),Z1122,Z1122⟩,⟨(R Z1870 u108 108),(R Z6823 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2754⟩,⟨⟨Z285,(R (R Z4168 u14 14) u78 78),Z285,Z285⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨Z2069,(R (R Z7138 u44 44) u108 108),Z2069,Z2069⟩,Z2993⟩,⟨⟨Z479,(R (R Z4766 u14 14) u78 78),Z479,Z479⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z7548 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5060 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6142 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z1948,(R (R Z6866 u44 44) u108 108),Z1948,Z1948⟩,(R u56 Z2793 56)⟩,⟨⟨Z314,Z4210,Z314,Z314⟩,⟨Z1356,Z5304,Z1356,Z1356⟩,⟨Z2144,(R (R Z7265 u44 44) u108 108),Z2144,Z2144⟩,Z3028⟩,⟨⟨(R Z534 u12 12),(R Z4794 u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1500,(R Z5684 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z7597,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,Z6426,Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R Z7801 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩⟩,⟨⟨⟨Z151,(R (R Z4122 u14 14) u78 78),Z151,Z151⟩,⟨Z1190,(R (R Z5180 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1972,(R (R Z6985 u44 44) u108 108),Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨Z354,(R Z4440 u103 103),Z354,Z354⟩,⟨Z1407,(R Z5364 u84 84),Z1407,Z1407⟩,⟨Z2189,(R Z7335 u24 24),Z2189,Z2189⟩,Z3052⟩,⟨⟨Z557,(R Z4830 u103 103),Z557,Z557⟩,⟨(R u29 Z1555 29),Z5744,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7641 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨(R Z986 u84 84),(R (R Z5097 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1801,(R (R Z6634 u44 44) u108 108),Z1801,Z1801⟩,(R u113 Z2617 113),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R (R Z5104 u14 14) u78 78),Z997,Z997⟩,⟨Z1815,(R Z6719 u24 24),Z1815,Z1815⟩,(R u56 Z2647 56)⟩,⟨⟨(R Z166 u12 12),(R (R Z4130 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1197,(R Z5194 u84 84),Z1197,Z1197⟩,⟨Z1984,Z7014,Z1984,Z1984⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4522 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z5388 u84 84),Z1412,Z1412⟩,⟨Z2229,Z7356,Z2229,Z2229⟩,(R Z3074 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4838,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1580 93),Z5809,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7661 u24 24),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z6800,Z1850,Z1850⟩,(R u113 Z2714 113)⟩,⟨⟨Z244,(R (R Z4154 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1286 93),Z5232,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2039,Z7101,Z2039,Z2039⟩,Z2979⟩,⟨⟨(R u1 Z408 1),(R (R Z4754 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1445 76),(R Z5524 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2301 45),(R Z7509 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 Z758 80),(R Z4877 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u128 Z1641 128),(R (R Z6002 u44 44) u108 108),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2513 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z5142 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u109 Z1906 109),Z6833,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2778⟩,⟨⟨(R Z295 u78 78),(R (R Z4178 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨Z2083,(R (R Z7153 u44 44) u108 108),Z2083,Z2083⟩,Z2999⟩,⟨⟨Z495,Z4772,Z495,Z495⟩,⟨(R u93 Z1484 93),(R Z5629 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z7569 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z6246 u24 24),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7760,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3978 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R (R Z5163 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,Z6890,Z1957,Z1957⟩,(R u127 Z2831 127)⟩,⟨⟨Z329,(R Z4258 u84 84),Z329,Z329⟩,⟨Z1368,(R Z5329 u84 84),Z1368,Z1368⟩,⟨Z2170,Z7307,Z2170,Z2170⟩,Z3033⟩,⟨⟨(R u76 Z543 76),(R Z4805 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1507 29),(R Z5717 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3323⟩,⟨⟨Z953,(R (R (R Z5083 u14 14) u78 78) u84 84),Z953,Z953⟩,⟨Z1761,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R (R Z7823 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5108 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1821,Z6727,Z1821,Z1821⟩,Z2668⟩,⟨⟨(R u76 Z178 76),(R (R Z4135 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1229,(R (R Z5200 u84 84) u103 103),Z1229,Z1229⟩,⟨Z1999,(R (R Z7046 u44 44) u108 108),Z1999,Z1999⟩,Z2946⟩,⟨⟨(R u80 Z384 80),Z4600,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1417,(R Z5409 u84 84),Z1417,Z1417⟩,⟨Z2233,(R (R Z7377 u44 44) u108 108),Z2233,Z2233⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4842,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5829 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z7665 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5128 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1860,Z6810,Z1860,Z1860⟩,(R Z2731 u125 125)⟩,⟨⟨Z259,(R (R (R Z4159 u14 14) u78 78) u103 103),Z259,Z259⟩,⟨(R u93 Z1299 93),Z5244,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,(R Z7112 u24 24),Z2045,Z2045⟩,Z2986⟩,⟨⟨(R u65 Z441 65),(R (R Z4758 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1461 u84 84),(R Z5561 u103 103),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2313 109),Z7526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4887,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u128 Z1650 128),Z6046,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2517 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1137,(R (R Z5148 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1930,(R (R Z6856 u44 44) u108 108),Z1930,Z1930⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z299 u78 78),(R (R Z4182 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,(R Z5287 u103 103),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R Z7208 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3009⟩,⟨⟨Z505,Z4781,Z505,Z505⟩,⟨(R u93 Z1489 93),(R Z5655 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z7575 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z908,(R (R Z5070 u14 14) u78 78),Z908,Z908⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1175,Z1175⟩,⟨Z1964,(R (R Z6952 u44 44) u108 108),Z1964,Z1964⟩,(R u56 Z2846 56)⟩,⟨⟨Z347,Z4350,Z347,Z347⟩,⟨Z1381,(R Z5347 u84 84),Z1381,Z1381⟩,⟨Z2182,Z7314,Z2182,Z2182⟩,(R u127 Z3038 127)⟩,⟨⟨(R u76 Z547 76),Z4815,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),(R Z5726 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z7620,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3333⟩,⟨⟨Z962,(R (R Z5089 u14 14) u78 78),Z962,Z962⟩,⟨Z1770,Z6498,Z1770,Z1770⟩,(R u113 Z2603 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u24 24),(R (R Z5113 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1828,Z6737,Z1828,Z1828⟩,(R Z2678 u84 84)⟩,⟨⟨Z194,(R (R Z4142 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1251 u120 120),(R Z5206 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,Z7082,Z2030,Z2030⟩,Z2959⟩,⟨⟨(R u80 Z393 80),(R Z4628 u103 103),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1424,(R Z5435 u103 103),Z1424,Z1424⟩,⟨(R Z2238 u108 108),(R Z7489 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4847,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5954,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),(R (R Z5132 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1867,(R Z6818 u24 24),Z1867,Z1867⟩,(R u56 Z2748 56)⟩,⟨⟨Z276,(R (R Z4164 u14 14) u78 78),Z276,Z276⟩,⟨Z1321,Z5253,Z1321,Z1321⟩,⟨(R u56 Z2049 56),(R (R Z7121 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2990⟩,⟨⟨Z455,(R (R Z4762 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1471 29),Z5579,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R (R Z7539 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z7734 u44 44) u108 108),Z2522,Z2522⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,(R (R Z5152 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1943,Z6861,Z1943,Z1943⟩,Z2787⟩,⟨⟨Z308,Z4198,Z308,Z308⟩,⟨Z1353,Z5295,Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R Z7241 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3023⟩,⟨⟨Z528,(R Z4788 u84 84),Z528,Z528⟩,⟨(R u93 Z1494 93),Z5661,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z7582,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,(R Z6402 u24 24),Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4018 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R (R Z5175 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1968,(R Z6977 u24 24),Z1968,Z1968⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4422,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1402,(R (R Z5355 u84 84) u103 103),Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R (R Z7325 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3044 127)⟩,⟨⟨Z554,Z4826,Z554,Z554⟩,⟨(R Z1552 u78 78),Z5735,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7638 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3341⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1791,(R (R Z6574 u44 44) u108 108),Z1791,Z1791⟩,(R u113 Z2614 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,Z6793,Z1837,Z1837⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4146 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R Z7095 u24 24),Z2035,Z2035⟩,Z2970⟩,⟨⟨(R u80 Z397 80),Z4688,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1437 u12 12),Z5476,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2297 45),Z7498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z747 u16 16),Z4859,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5982 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7678 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R (R Z5138 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1871,(R Z6825 u24 24),Z1871,Z1871⟩,Z2768⟩,⟨⟨Z286,(R (R Z4169 u14 14) u78 78),Z286,Z286⟩,⟨Z1329,Z5262,Z1329,Z1329⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7145 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2994⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4768 u84 84),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1475 29),Z5605,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5061 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,(R (R Z5158 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1951,(R (R Z6867 u44 44) u108 108),Z1951,Z1951⟩,(R u56 Z2794 56)⟩,⟨⟨Z315,(R Z4222 u103 103),Z315,Z315⟩,⟨Z1357,Z5305,Z1357,Z1357⟩,⟨Z2156,(R (R Z7272 u44 44) u108 108),Z2156,Z2156⟩,Z3029⟩,⟨⟨(R Z536 u12 12),(R Z4796 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5688,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),(R (R Z7598 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨Z934,(R (R (R Z5079 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨Z1756,(R Z6449 u24 24),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩⟩,⟨⟨⟨Z160,(R (R Z4123 u14 14) u78 78),Z160,Z160⟩,⟨Z1193,(R (R Z5181 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1973,Z6987,Z1973,Z1973⟩,Z2916⟩,⟨⟨Z357,Z4458,Z357,Z357⟩,⟨Z1408,(R Z5368 u84 84),Z1408,Z1408⟩,⟨Z2209,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2209,Z2209⟩,Z3054⟩,⟨⟨Z558,Z4831,Z558,Z558⟩,⟨(R u29 Z1556 29),Z5750,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7645 u24 24) u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3372⟩,⟨⟨Z988,(R (R Z5099 u14 14) u78 78),Z988,Z988⟩,⟨Z1811,(R (R Z6638 u44 44) u108 108),Z1811,Z1811⟩,Z2628,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,(R (R Z5105 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1817 u103 103),Z6720,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2648⟩,⟨⟨(R Z167 u12 12),(R (R Z4131 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1198,(R Z5195 u84 84),Z1198,Z1198⟩,⟨Z1987,(R (R Z7016 u44 44) u108 108),Z1987,Z1987⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4532,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5392 u84 84) u103 103),Z1413,Z1413⟩,⟨Z2230,Z7357,Z2230,Z2230⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4839,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5818 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R Z7662 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z6803,Z1851,Z1851⟩,(R u113 Z2719 113)⟩,⟨⟨Z247,(R (R Z4155 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2040 56),(R Z7107 u24 24),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2982⟩,⟨⟨(R u1 Z420 1),(R (R Z4755 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1449 76),Z5527,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2303 45),(R (R Z7515 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3158⟩,⟨⟨Z776,(R Z4880 u103 103),Z776,Z776⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z6003 u44 44) u108 108),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2514 113),Z7706,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R (R Z5143 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u109 Z1917 109),(R (R Z6841 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2779⟩,⟨⟨Z296,(R (R Z4179 u14 14) u78 78),Z296,Z296⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R Z7154 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3003⟩,⟨⟨(R u76 Z499 76),Z4773,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),Z5644,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z7570 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u127 Z3256 127)⟩,⟨⟨Z883,(R (R Z5066 u14 14) u78 78),Z883,Z883⟩,⟨Z1723,Z6350,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3979 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,(R (R Z6910 u44 44) u108 108),Z1960,Z1960⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z332,(R (R Z4284 u84 84) u103 103),Z332,Z332⟩,⟨Z1369,(R Z5333 u84 84),Z1369,Z1369⟩,⟨Z2171,Z7309,Z2171,Z2171⟩,Z3034⟩,⟨⟨(R u76 Z544 76),Z4810,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1509 29),Z5720,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),(R (R Z7613 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3325⟩,⟨⟨Z954,(R (R (R Z5085 u14 14) u78 78) u84 84),Z954,Z954⟩,⟨Z1762,(R Z6470 u24 24),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5109 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1822,Z6734,Z1822,Z1822⟩,(R Z2675 u120 120)⟩,⟨⟨(R u76 Z182 76),(R (R Z4136 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1230,(R Z5201 u84 84),Z1230,Z1230⟩,⟨Z2000,(R Z7056 u24 24),Z2000,Z2000⟩,Z2949⟩,⟨⟨(R u80 Z387 80),Z4604,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1418,(R Z5415 u84 84),Z1418,Z1418⟩,⟨Z2235,(R (R Z7378 u44 44) u108 108),Z2235,Z2235⟩,Z3080⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4843,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5830 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2497 49),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5129 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1863,(R (R Z6811 u44 44) u108 108),Z1863,Z1863⟩,Z2734⟩,⟨⟨Z263,(R (R (R Z4160 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨Z1304,Z5245,Z1304,Z1304⟩,⟨(R u56 Z2046 56),(R Z7114 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2987⟩,⟨⟨(R u65 Z446 65),(R (R Z4759 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R Z5563 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4889,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6058,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2518 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1936,Z6857,Z1936,Z1936⟩,(R Z2783 u120 120)⟩,⟨⟨Z300,(R (R Z4183 u14 14) u78 78),Z300,Z300⟩,⟨Z1348,(R Z5289 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3020 u63 63)⟩,⟨⟨(R Z510 u78 78),Z4782,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5656,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z7576 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z926,(R (R Z5071 u14 14) u78 78),Z926,Z926⟩,⟨Z1749,(R (R Z6374 u44 44) u108 108),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R (R Z7778 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1178,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1178,Z1178⟩,⟨Z1965,(R Z6974 u24 24),Z1965,Z1965⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z348 u103 103),Z4352,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1382,(R Z5349 u84 84),Z1382,Z1382⟩,⟨(R Z2183 u108 108),Z7318,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3041⟩,⟨⟨(R u76 Z548 76),Z4820,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),(R Z5727 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7635 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3335⟩,⟨⟨Z979,(R (R Z5090 u14 14) u78 78),Z979,Z979⟩,⟨Z1771,(R (R Z6506 u44 44) u108 108),Z1771,Z1771⟩,(R u113 Z2604 113),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1830,Z6742,Z1830,Z1830⟩,(R (R Z2679 u84 84) u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4143 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5210,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2032,(R Z7083 u24 24),Z2032,Z2032⟩,Z2961⟩,⟨⟨(R u80 Z394 80),(R Z4632 u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1426,Z5441,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z7490,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3087⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4849,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z7673 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R (R Z5133 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1868 u108 108),(R Z6821 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2749 56)⟩,⟨⟨Z277,(R (R Z4166 u14 14) u78 78),Z277,Z277⟩,⟨Z1322,Z5255,Z1322,Z1322⟩,⟨(R u56 Z2050 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2991⟩,⟨⟨Z459,(R (R Z4763 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1472 29),Z5593,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5058 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,(R (R Z5154 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1945,(R (R Z6863 u44 44) u108 108),Z1945,Z1945⟩,(R u56 Z2790 56)⟩,⟨⟨Z309,Z4200,Z309,Z309⟩,⟨Z1354,Z5296,Z1354,Z1354⟩,⟨Z2133,(R (R Z7250 u44 44) u108 108),Z2133,Z2133⟩,(R Z3024 u63 63)⟩,⟨⟨Z531,(R (R Z4791 u84 84) u103 103),Z531,Z531⟩,⟨(R u93 Z1496 93),Z5675,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3302 128)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z6406,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩⟩,⟨⟨⟨Z139,(R Z4020 u103 103),Z139,Z139⟩,⟨Z1184,(R (R Z5176 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1969,(R Z6978 u24 24),Z1969,Z1969⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R Z352 u103 103),Z4426,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,(R Z5358 u84 84),Z1404,Z1404⟩,⟨Z2187,(R Z7332 u24 24),Z2187,Z2187⟩,Z3045⟩,⟨⟨Z555,Z4827,Z555,Z555⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨Z2435,(R Z7639 u24 24),Z2435,Z2435⟩,Z3351⟩,⟨⟨(R Z984 u84 84),(R (R Z5095 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R (R Z6602 u44 44) u108 108),Z1799,Z1799⟩,(R u113 Z2615 113),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1844 u44 44),(R Z6794 u24 24),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2705⟩,⟨⟨(R u65 Z232 65),(R (R Z4147 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),Z5219,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2036 56),Z7098,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2975⟩,⟨⟨Z398,(R (R Z4751 u14 14) u78 78),Z398,Z398⟩,⟨Z1440,(R Z5483 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z7501 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z748 u16 16),(R Z4860 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5986,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7682 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5139 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1873 45),(R Z6826 u24 24),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2769⟩,⟨⟨Z289,(R (R Z4170 u14 14) u78 78),Z289,Z289⟩,⟨Z1330,Z5263,Z1330,Z1330⟩,⟨(R (R Z2079 u103 103) u120 120),Z7148,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z2995⟩,⟨⟨(R Z483 u12 12),Z4769,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1476 29),Z5606,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5062 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6206 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7750 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R (R Z5159 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1953,Z6869,Z1953,Z1953⟩,(R u56 Z2797 56)⟩,⟨⟨Z318,(R Z4224 u103 103),Z318,Z318⟩,⟨Z1358,Z5310,Z1358,Z1358⟩,⟨(R Z2157 u44 44),(R (R Z7273 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3030 127)⟩,⟨⟨(R u76 Z539 76),(R Z4797 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1502 29),Z5699,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z7605 u44 44) u108 108),Z2382,Z2382⟩,Z3318⟩,⟨⟨Z936,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z936,Z936⟩,⟨Z1757,(R Z6450 u24 24),Z1757,Z1757⟩,⟨(R u49 Z2579 49),(R (R Z7819 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4124 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1194,(R (R Z5184 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1974,(R (R Z6994 u44 44) u108 108),Z1974,Z1974⟩,(R u113 Z2921 113)⟩,⟨⟨Z360,Z4462,Z360,Z360⟩,⟨Z1409,(R Z5370 u84 84),Z1409,Z1409⟩,⟨(R Z2210 u44 44),(R Z7341 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3056⟩,⟨⟨Z564,Z4833,Z564,Z564⟩,⟨(R u29 Z1564 29),(R Z5791 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7652 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3378⟩,⟨⟨Z991,(R (R Z5100 u14 14) u78 78),Z991,Z991⟩,⟨(R Z1812 u103 103),(R (R Z6642 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2639 56),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27576 ok27576)
