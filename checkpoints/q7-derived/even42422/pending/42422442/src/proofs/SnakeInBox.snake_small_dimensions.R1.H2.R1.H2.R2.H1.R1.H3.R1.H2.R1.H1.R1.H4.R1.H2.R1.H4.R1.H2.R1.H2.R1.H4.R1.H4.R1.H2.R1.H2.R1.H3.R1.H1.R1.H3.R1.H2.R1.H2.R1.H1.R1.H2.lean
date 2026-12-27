import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056435) (lf 891809492369981448) (lf 57349)) (node (lf 95119232770189) (lf 900827139401121836) (lf 13154844740) (lf 95119232770189)) (node (lf 119311039013061) (lf 1135002771930857512) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 9298077853035035983936) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140924423) (lf 3522845) (lf 91268860657676) (lf 1140924423)) (node (lf 11363716799950764785684) (lf 900825483422752832) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62128917192721) (lf 7379508371979579588652) (lf 62128917192721) (lf 62128917192721)) (node (lf 15772246187) (lf 138554572243056) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3162451) (lf 12349243412) (lf 1543675923)) (node (lf 1548467) (lf 17046683715) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 7379517380278345973806) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856946257) (lf 16845537300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 55528357437477) (lf 131954482479139) (lf 107763145932836) (lf 55528357437477)) (node (lf 1663171) (lf 918833285130780688) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 8855355988668131672116) (lf 16980353229) (lf 16980353229)) (node (lf 66528440377399) (lf 1130537660848177232) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 1335435) (lf 14093884496544902398014) (lf 7969876220142187741192) (lf 1335435)) (node (lf 61026049810447) (lf 810743601377476654) (lf 8560181070686570725444) (lf 61026049810447)) (node (lf 1663051) (lf 918839882200645672) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 9298077857433082495048) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3391789) (lf 118756651761676) (lf 2885787659)) (node (lf 134702322458773) (lf 13422362691) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 7379562415175108132908) (lf 7718232147) (lf 7718232147)) (node (lf 110016382146554406048989228) (lf 9372081019704308629600) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147925139) (lf 3514795) (lf 90170020102166) (lf 12147925139)) (node (lf 499765) (lf 1117024657037197347) (lf 499765) (lf 499765)) (node (lf 66526963769417) (lf 9298059828740921819182) (lf 66526963769417) (lf 66526963769417)) (node (lf 1085498367919587536) (lf 1130512369261789222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8412526040113556504708) (lf 109964249595920) (lf 9003074047650059616292) (lf 8412526040113556504708)) (node (lf 1630279) (lf 918839882200645648) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 9298167918430513791028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672215) (lf 16846258284) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8707836055084459556872) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 918841538447507508) (lf 8707800060372300988486) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 1135019264605519912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738633) (lf 9372062992111659581512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217707533) (lf 3522875) (lf 8560036925811680657422) (lf 42334217707533)) (node (lf 105015777091751) (lf 963882476215304259) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449541) (lf 112161729380396) (lf 16443449541) (lf 16443449541)) (node (lf 130307497500845) (lf 1130531058946473992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877333) (lf 3244397) (lf 118757322850326) (lf 5972877333)) (node (lf 4228309039) (lf 105557411561488) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 9371909855430677545006) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 138004682637422) (lf 2007157) (lf 2007157))) (node (node (lf 8486322024707295297670) (lf 138546787147792) (lf 8707836071577133973542) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1135019264605519888) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 7896125297933001785398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957162926262) (lf 8559928836122088685576) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 82472767504396) (lf 2617368583)) (node (lf 7717953587) (lf 900819985864613942) (lf 8707908156658962727000) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 1144037459110920232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803301) (lf 9150666036628746534988) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215980696489771014) (lf 3211591) (lf 82473304375316) (lf 1215980696489771014)) (node (lf 136901614297269) (lf 14362001475) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106488855) (lf 8855446056262632734764) (lf 48934106488855) (lf 48934106488855)) (node (lf 13503521126143666995246) (lf 1130533258238197772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1826959) (lf 3424633) (lf 1044931881579905060) (lf 1826959)) (node (lf 175926223028284) (lf 1080958476085461008) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728715) (lf 9371765743541136310324) (lf 1728715) (lf 1728715)) (node (lf 139104664576181) (lf 1130534361507938372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15772000427) (lf 123151745089571) (lf 1044949474571255888) (lf 15772000427)) (node (lf 48933703852041) (lf 1135043453861691408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 8855446061760190873654) (lf 1876069) (lf 1876069)) (node (lf 136905641238713) (lf 82472499068936) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548871) (lf 14020088513050675216444) (lf 1071953477465128968) (lf 548871)) (node (lf 130304007577765) (lf 13087637548) (lf 13960151120) (lf 130304007577765)) (node (lf 119310502109321) (lf 12080021544) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 131954281152576) (lf 15369543845) (lf 15369543845))) (node (node (lf 2751602697) (lf 3260709) (lf 1107982274752593932) (lf 2751602697)) (node (lf 134702591025331) (lf 12885450816) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078722576) (lf 8264952087519248678956) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722712141) (lf 139654889193596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10134659219) (lf 3211609) (lf 8707836061681529323540) (lf 10134659219)) (node (lf 1564843) (lf 1080981571400237142) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 8264961095818015064110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138960) (lf 1130533258909286422) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88253503491431971867082756) (lf 94562496643088) (lf 9002902910864219226148) (lf 88253503491431971867082756)) (node (lf 11953832472922519257092) (lf 1116991671687872528) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523604055) (lf 117659824472116) (lf 8523604055) (lf 8523604055)) (node (lf 66528440148023) (lf 1130533263338471512) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678942) (lf 107761266884616) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 1008913530592428078) (lf 8560226106682844512324) (lf 97318524510375)) (node (lf 15772262603) (lf 13422362664) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 131954818023496) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3408175) (lf 6051207674188580175886) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 1080973869248479267) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990867) (lf 8855301941074556616748) (lf 1990867) (lf 1990867)) (node (lf 132507057873069) (lf 9372081032898448162936) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691175955) (lf 3228003) (lf 91269531746326) (lf 3691175955)) (node (lf 1024061) (lf 1144046259834699888) (lf 1024061) (lf 1024061)) (node (lf 12691900407449987498056) (lf 8265060175009817395246) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1085498367650955440) (lf 1130533259983028262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 56628540153895) (lf 1335312) (lf 882802295128490022) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 918844280247222288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321425) (lf 9372026952319524274228) (lf 15101321425) (lf 15101321425)) (node (lf 136905775308983) (lf 1130538762775740532) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 9076842994153359736840) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 13087703092) (lf 118760544075846) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 16107044904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 131955086458956) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 3440961) (lf 7674737325460087685134) (lf 112711552835723)) (node (lf 135802102669479) (lf 1080976068271767619) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 9298077842039919706156) (lf 14832672917) (lf 14832672917)) (node (lf 8855504637150434525356) (lf 1130538755527983112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056275651919880) (lf 3285391) (lf 130851950936086) (lf 1261056275651919880)) (node (lf 12953575599) (lf 123151745089552) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 9371954891426951331886) (lf 778323) (lf 778323)) (node (lf 68727597867109) (lf 138001864130628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 57727112224777) (lf 139651063988240) (lf 9076843010646034153510) (lf 57727112224777)) (node (lf 57729796874311) (lf 16107044880) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 9298077847537477845046) (lf 1876163) (lf 1876163)) (node (lf 66528440393817) (lf 7674512142180183867400) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 7231862344203410636812) (lf 4765048839)) (node (lf 12148170899) (lf 12214362166) (lf 129756868477016) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1144050653250650152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621465828) (lf 9372062994310682837068) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 3342663) (lf 8560027921910960783380) (lf 11745222795)) (node (lf 1116998273120780468) (lf 15033983072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 9298239971626505338924) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192058031) (lf 1130494775464869902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1335331) (lf 3219847) (lf 972878685588357156) (lf 1335331)) (node (lf 12953575609) (lf 810743593928343568) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 8265006135112823734324) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 16845930564) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8633859947400709554314) (lf 131952334995496) (lf 1044953872617767000) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 900814488306286632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 9150666024534118629430) (lf 7047258149) (lf 7047258149)) (node (lf 1121531563521933496) (lf 8707601867903835865096) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204357) (lf 1139548161054703804) (lf 936849886690279432) (lf 1204357)) (node (lf 130303739076749) (lf 1080958476085461027) (lf 1062977067757174888) (lf 130303739076749)) (node (lf 128107132035209) (lf 1144013269854748712) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 9298167925027583557696) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 107761535320076) (lf 79791760605864921497911300)) (node (lf 103916265447589) (lf 1116998271643877440) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 9371756731943835041836) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930661) (lf 9150666042126304673878) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 3490139) (lf 6125057705276382412822) (lf 14161207443)) (node (lf 2056363) (lf 1135024762163740739) (lf 2056363) (lf 2056363)) (node (lf 9076798001593970114710) (lf 9371765740242601426990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 138000521789476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99517413499013) (lf 107214463729680) (lf 8560262117887677497380) (lf 99517413499013)) (node (lf 13758963909) (lf 918834384642424848) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 138550545711156) (lf 17114587351) (lf 17114587351)) (node (lf 69826975162455) (lf 16846094424) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2483101701) (lf 9408965512754617893054) (lf 9076689871766028861448) (lf 2483101701)) (node (lf 97318524477583) (lf 819754099167117364) (lf 8707836088069808390212) (lf 97318524477583)) (node (lf 1679437) (lf 1117002666804314152) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 8855401035659521736776) (lf 16577781959) (lf 16577781959))) (node (node (lf 909820592747806859) (lf 3391797) (lf 7231862345302922264590) (lf 909820592747806859)) (node (lf 30239992635415) (lf 1135017065582231619) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352197) (lf 7527172396562072010796) (lf 14564352197) (lf 14564352197)) (node (lf 139104396091621) (lf 1130485978969063432) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 3178857) (lf 972878684648833046) (lf 12282159251)) (node (lf 12685058221) (lf 1144050653250650179) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 123156980039726) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852679219) (lf 16845684774) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120682653817520134) (lf 117653516083216) (lf 11812519974) (lf 88859811120682653817520134)) (node (lf 127008023044231) (lf 1080973869248479248) (lf 127008023044231) (lf 127008023044231)) (node (lf 1013431976714764496) (lf 7527136373262611120182) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310323415) (lf 828739306377019400) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 129751499767816) (lf 13221666949)) (node (lf 132504104607917) (lf 1080971125033140276) (lf 8707836094666878156880) (lf 132504104607917)) (node (lf 112713566560397) (lf 1008923970718318632) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487820840) (lf 8265105227498765598796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 918828891447050372) (lf 3547567) (lf 8707836058382994440206) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1117004870861127756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854691476) (lf 131952938975276) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999))) (node (node (lf 156134677839884) (lf 3178869) (lf 828753601907441700) (lf 156134677839884)) (node (lf 1564855) (lf 139646432772112) (lf 1564855) (lf 1564855)) (node (lf 12765696389844770111562) (lf 9372062977818008420398) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13724936103172250681444) (lf 138004548485228) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1333122667058069512) (lf 100066497314856) (lf 1507504) (lf 1333122667058069512)) (node (lf 57729259986953) (lf 1117010363385823248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 131953610063926) (lf 1892547) (lf 1892547)) (node (lf 1693419988264484952) (lf 6124994647185017716744) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 8707601870102859120652) (lf 13355786375)) (node (lf 16308920467) (lf 1080963977066709046) (lf 135254426697816) (lf 16308920467)) (node (lf 62127843418185) (lf 95669054717996) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621449416) (lf 136353804124246) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44531361898509) (lf 3293515) (lf 828753600833699860) (lf 44531361898509)) (node (lf 516157) (lf 16643981347) (lf 516157) (lf 516157)) (node (lf 103367511405016791359471638) (lf 9372080991117006307372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144046262788374758) (lf 1130537656418992142) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 417827) (lf 3441021) (lf 12349374500) (lf 417827)) (node (lf 12953526449) (lf 1008901980485435408) (lf 12953526449) (lf 12953526449)) (node (lf 8389369933) (lf 7896107282434980642868) (lf 8389369933) (lf 8389369933)) (node (lf 16980549861) (lf 1130533262130511942) (lf 16980549861) (lf 16980549861))) (node (node (lf 11068316684945203691532) (lf 139646432993320) (lf 15570698344) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 1080958476085461032) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 7527172407557188288576) (lf 7852564549) (lf 7852564549)) (node (lf 1121530463204868280) (lf 828753600028393480) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1107986672530669576) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1135001675037114412) (lf 16376070260) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 1008906378532012072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 7896125307828606435400) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3326247) (lf 8707800028486463782924) (lf 109960357789828)) (node (lf 134702591025317) (lf 1144021520621748288) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430988) (lf 7896026213243641315372) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792429645) (lf 9372062999808240975958) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3556941843) (lf 3408225) (lf 8560027923010472411158) (lf 3556941843)) (node (lf 4362575917) (lf 1144031961552699459) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 7896107279136445759534) (lf 6510288983) (lf 6510288983)) (node (lf 132507057856721) (lf 16845668388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810742502000967812) (lf 105557613084688) (lf 118758262374436) (lf 810742502000967812)) (node (lf 13490495621) (lf 1116992771199516688) (lf 13490495621) (lf 13490495621)) (node (lf 53332555800657) (lf 9150548929844295155764) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204444672243) (lf 1130538761970434152) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 8707800026287440527368) (lf 4630618117)) (node (lf 131403384971407) (lf 900818892459933748) (lf 127556503011396) (lf 131403384971407)) (node (lf 44535388872717) (lf 963882476215304232) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9371954905720602493000) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 3359035) (lf 8781388847497343172622) (lf 5167489035)) (node (lf 11437512780695877238806) (lf 13691543628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161584277) (lf 8855337969871575646252) (lf 14161584277) (lf 14161584277)) (node (lf 139104396091565) (lf 1130511267736879112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3342697) (lf 7969930271034297679894) (lf 14429642887)) (node (lf 1564735) (lf 94560953106448) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 139649654702126) (lf 16711950553) (lf 16711950553)) (node (lf 16577880275) (lf 138002669371472) (lf 16577880275) (lf 16577880275))) (node (node (lf 819750800901554310) (lf 131948912074768) (lf 12349390886) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 13690830864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 8855337975369133785142) (lf 942183) (lf 942183)) (node (lf 9372063017957968363734) (lf 76974940848136) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 828740406157099020) (lf 1006706695)) (node (lf 131954281685166) (lf 1135014320561684532) (lf 127557308317776) (lf 131954281685166)) (node (lf 130306155323533) (lf 1144031961552699432) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205353373736) (lf 9371909871923351961676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3260741) (lf 6051207677487115059220) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1144026463994478659) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 8265105209906579554348) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 1130511268005314572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1279072875734794252) (lf 3309941) (lf 8560036937906308562980) (lf 1279072875734794252)) (node (lf 2089151) (lf 900814488306286608) (lf 2089151) (lf 2089151)) (node (lf 2056413) (lf 7896026217641687826484) (lf 2056413) (lf 2056413)) (node (lf 13724936103172250566708) (lf 1130512371275055172) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7181033515) (lf 112155286634531) (lf 972886382975057990) (lf 7181033515)) (node (lf 57730333745221) (lf 1144037459110920208) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 8265105215404137693238) (lf 1925283) (lf 1925283)) (node (lf 136905775456473) (lf 7969669054559328321544) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 90169349013516) (lf 11208417415)) (node (lf 64324987412517) (lf 1135007169977540662) (lf 135255500439656) (lf 64324987412517)) (node (lf 62127843418129) (lf 9150368781461153497132) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906726091) (lf 136354475212896) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389073414974177288) (lf 3539277) (lf 1044931880506163220) (lf 10035389073414974177288)) (node (lf 516139) (lf 16912769148) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 7896017207143898185774) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788341934) (lf 138000521658388) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1466531) (lf 3359103) (lf 8707745998485074772004) (lf 1466531)) (node (lf 614467) (lf 1144009971319816208) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 9371846808334429126708) (lf 15101305037) (lf 15101305037)) (node (lf 9298276040563618513076) (lf 1130522267685158992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11068532865973856010252) (lf 878300894926897196) (lf 16376004724) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 819750793317302312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 112163071557696) (lf 16443580645) (lf 16443580645)) (node (lf 1007731) (lf 9076545756577952743432) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 90117) (lf 2056427) (lf 936845488643768328) (lf 90117)) (node (lf 130303739125925) (lf 918841537910636588) (lf 13289062470) (lf 130303739125925)) (node (lf 128107132035269) (lf 1144009971319816232) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 9371864829330008408128) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899020807) (lf 3178789) (lf 101166882062348) (lf 4899020807)) (node (lf 11363716799950764670996) (lf 918839882200670272) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12396716473473078755400) (lf 7527082324569524437036) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224444023324234301610) (lf 139654083887216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3277139) (lf 9076689878363098628116) (lf 3422724115)) (node (lf 1548459) (lf 17047249022) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 7527091332868290822190) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856913489) (lf 138000521674774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139809902597) (lf 136350381572163) (lf 7969885242734605287460) (lf 29139809902597)) (node (lf 1728707) (lf 12080021520) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 9150503893848021368884) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 1130538760359821392) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1597579) (lf 14093884496544365527102) (lf 8560172030501967134728) (lf 1597579)) (node (lf 61026049777679) (lf 878300895061114926) (lf 9076689904751377694788) (lf 61026049777679)) (node (lf 7181279307) (lf 12885426216) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 9371864833728054919240) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3457325) (lf 8707908114877520871436) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 13423370312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 7527136367765052981292) (lf 5839151123) (lf 5839151123)) (node (lf 110016824868412175078228012) (lf 9298276037806919712880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925125) (lf 3539297) (lf 792724803948953622) (lf 12147925125)) (node (lf 8389107765) (lf 1117024662070427760) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 9371846805035894243374) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919587504) (lf 1130517866820010022) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1368103) (lf 112155286855696) (lf 129753378816036) (lf 1368103)) (node (lf 12027736550504451858498) (lf 12885426192) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1585320401457315920) (lf 9371954894725486215220) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204444672183) (lf 1130537662861443182) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10000343173) (lf 3326211) (lf 9076770936559321677832) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 12080021539) (lf 114362497499206) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 1144026463994478632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500738601) (lf 9372081006510169096264) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167489029) (lf 3350935) (lf 936845489046421518) (lf 5167489029)) (node (lf 105015777091735) (lf 1008918477656555596) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564237461) (lf 7896125292435443646508) (lf 14564237461) (lf 14564237461)) (node (lf 139104127393965) (lf 1130533257969762312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 3260781) (lf 8707908120375079010326) (lf 5972877321)) (node (lf 8523341879) (lf 109955994943504) (lf 8523341879) (lf 8523341879)) (node (lf 761939) (lf 8855446057362144362542) (lf 761939) (lf 761939)) (node (lf 68727597867123) (lf 138005085290612) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 22542605918217) (lf 138551552344080) (lf 9076770953051996094502) (lf 22542605918217)) (node (lf 57729259987013) (lf 1144026463994478608) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 8265060179407863906358) (lf 1892581) (lf 1892581)) (node (lf 9372058511608756486326) (lf 8707502788712033533960) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 6125057699778824273932) (lf 4764852231)) (node (lf 7717969971) (lf 918834390481076278) (lf 127557845188696) (lf 7717969971)) (node (lf 8117504253868195217548) (lf 1117024657037197352) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 9298239989218691383372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 828752501322055700) (lf 9961448974183116652550)) (node (lf 136902151184567) (lf 14362894422) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426915254295) (lf 9150593961442522431532) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735787) (lf 1130537656284774412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 122058542596238) (lf 3449251) (lf 11812503588) (lf 122058542596238)) (node (lf 175926223028284) (lf 1116987273641295888) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056403) (lf 7379562419573154644020) (lf 2056403) (lf 2056403)) (node (lf 16443662517) (lf 1130537660042870852) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745452171) (lf 123156241842216) (lf 1062963873080770640) (lf 11745452171)) (node (lf 57729796874249) (lf 1144050653250650128) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 9150593966940080570422) (lf 7315726437) (lf 7315726437)) (node (lf 136905641107641) (lf 792723703497785352) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050138345532) (lf 1107982274484158472) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 963864889196724268) (lf 1044953873154637912) (lf 103915728511117)) (node (lf 128106595131529) (lf 963869282075574312) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 136352327729216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 4899086345) (lf 3309861) (lf 11812306956) (lf 4899086345)) (node (lf 99517816152213) (lf 13087801408) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 8855247897879028072492) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722712109) (lf 8855446079352376918102) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 12013707411) (lf 3277145) (lf 9076770943156391444500) (lf 12013707411)) (node (lf 2056383) (lf 1117010366271782998) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571222) (lf 8855256906177794457646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 1130534358420930582) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88255274378863047984037892) (lf 107213926793232) (lf 9076689887159191650340) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1135006070465789968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 123157382692916) (lf 15101321431) (lf 15101321431)) (node (lf 69826975260759) (lf 1130534362850115672) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1089541) (lf 1148555360443678910) (lf 7674737322161552801800) (lf 1089541)) (node (lf 97318524510351) (lf 1116999921649516590) (lf 8707800059272789360708) (lf 97318524510351)) (node (lf 13758980235) (lf 963880277192015912) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 136352864600136) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3457327) (lf 82472901722126) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 1080973869248479299) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 9150449846254446313516) (lf 1728659) (lf 1728659)) (node (lf 139104127639757) (lf 1130480481410842632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691175943) (lf 3260771) (lf 972874286602321942) (lf 3691175943)) (node (lf 12953559221) (lf 1135043456478969976) (lf 12953559221) (lf 12953559221)) (node (lf 15101272279) (lf 8855355985369596788782) (lf 15101272279) (lf 15101272279)) (node (lf 1085497268139327664) (lf 1130534359494672422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 30239724199943) (lf 548880) (lf 936845490657034278) (lf 30239724199943)) (node (lf 127008023060679) (lf 13422362640) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305049) (lf 9298276004821570879540) (lf 15101305049) (lf 15101305049)) (node (lf 140204310421719) (lf 16846323828) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 127552476479496) (lf 11074117765)) (node (lf 106114751783085) (lf 963869287243235380) (lf 127556637229126) (lf 106114751783085)) (node (lf 114912724082885) (lf 16643981352) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 136353133035596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835717) (lf 3473729) (lf 7969930266636251168782) (lf 112711552835717)) (node (lf 135802102669463) (lf 1080976073842098252) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443285653) (lf 9371864818334892130348) (lf 16443285653) (lf 16443285653)) (node (lf 9298240007368015970476) (lf 16845438984) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533648916) (lf 3408241) (lf 134150485868566) (lf 153937533648916)) (node (lf 1581247) (lf 131948911853584) (lf 1581247) (lf 1581247)) (node (lf 778315) (lf 9298239972726016966702) (lf 778315) (lf 778315)) (node (lf 68727597867061) (lf 138001998348358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1333088032240467976) (lf 94568939094056) (lf 127554489745446) (lf 1333088032240467976)) (node (lf 44535120453641) (lf 16643981328) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 9371864823832450269238) (lf 1876131) (lf 1876131)) (node (lf 66528440295513) (lf 8707529810309797806088) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 7305649320498383061004) (lf 9597689991)) (node (lf 16308936883) (lf 13087719478) (lf 9076870059731589120088) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1144052852273938472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 9372081008709192351820) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3457353) (lf 8707601874500905631764) (lf 11745222791)) (node (lf 136351858475188) (lf 16107044899) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511432038939215151174) (lf 9372026947921477763116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735727) (lf 138000521609230) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 303139) (lf 3375485) (lf 1044936279626416164) (lf 303139)) (node (lf 12953575601) (lf 819750793317302288) (lf 12953575601) (lf 12953575601)) (node (lf 6510321741) (lf 9150449850652492824628) (lf 6510321741) (lf 6510321741)) (node (lf 16712114405) (lf 1130517868967493702) (lf 16712114405) (lf 16712114405))) (node (node (lf 1417261) (lf 138549404860456) (lf 14496956504) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 918828887084204072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 9298239977124063477814) (lf 7852630117) (lf 7852630117)) (node (lf 1121531563521802424) (lf 9076536749378697986056) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1335429) (lf 1139548161054572732) (lf 972878683709308936) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1080971124496269356) (lf 15570763880) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 900819985864507432) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 9372062987713613070400) (lf 7047274567) (lf 7047274567))) (node (node (lf 9195012228) (lf 3227943) (lf 108861046964236) (lf 9195012228)) (node (lf 103916265447573) (lf 1116998268757762112) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 7084369473998944649260) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727060930637) (lf 9298239994716249522262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 945853788350218387) (lf 3539291) (lf 828752501456273430) (lf 945853788350218387)) (node (lf 1126004373065187498) (lf 1135024766928781398) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1777753) (lf 7527136368864564609070) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 1130511269615927332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229502117) (lf 100066497314832) (lf 8707836070477622345764) (lf 125906229502117)) (node (lf 125907840344261) (lf 12214255632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 139650057355316) (lf 1827031) (lf 1827031)) (node (lf 69826975162423) (lf 1130533264412213352) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 108860778528776) (lf 4630585349)) (node (lf 131403519221927) (lf 864790095440904244) (lf 9076770969544670511172) (lf 131403519221927)) (node (lf 44535388921925) (lf 1135017065582231592) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 9150548940839411433544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3424565) (lf 7305649321597894688782) (lf 1155085)) (node (lf 65424633159703) (lf 1144024264971190307) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449555) (lf 109962706092076) (lf 16443449555) (lf 16443449555)) (node (lf 132507057823949) (lf 1130494775062216712) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429642899) (lf 3211625) (lf 12349259798) (lf 14429642899)) (node (lf 16980091061) (lf 1144050657881211000) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930391) (lf 131953073193006) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986896947) (lf 16845832368) (lf 7986896947) (lf 7986896947))) (node (node (lf 88859811120685952352403462) (lf 123156241842192) (lf 936849888703545382) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 1117002666804314128) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 109963377180726) (lf 843877) (lf 843877)) (node (lf 140204310323383) (lf 7969624018563054534664) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 135249057988616) (lf 13221798021)) (node (lf 105564995961004) (lf 1116991674574110772) (lf 9076770976141740277840) (lf 105564995961004)) (node (lf 121510062301381) (lf 1080981565829988392) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 8855401037858544992332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112161729912970) (lf 3178821) (lf 9076770939857856561166) (lf 112161729912970)) (node (lf 7010591510958326464662) (lf 1135019264605519939) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070428668052) (lf 136350985551916) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129856929839) (lf 1130494775330652172) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 156136825323532) (lf 3195253) (lf 7231871364596804927524) (lf 156136825323532)) (node (lf 17114325175) (lf 783720896249823248) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 9372080992216517935150) (lf 1827037) (lf 1827037)) (node (lf 13724936103172250681396) (lf 138004682702958) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1400875) (lf 105564055535656) (lf 891820490170613828) (lf 1400875)) (node (lf 48933703852101) (lf 1080987063388209168) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 136351656640566) (lf 1892515) (lf 1892515)) (node (lf 1693419988130267224) (lf 792716006916276232) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 8781388846397831544844) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 1116992774085738550) (lf 8781713156148537688168) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 7895990184446622285868) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976939) (lf 138552827412566) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 3391821) (lf 101166882127892) (lf 44531361898505)) (node (lf 499763) (lf 16644333688) (lf 499763) (lf 499763)) (node (lf 103367511432038939215052822) (lf 7379508373079091216430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372026984762366017710) (lf 16845488142) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351843) (lf 3473789) (lf 7305793448880598712356) (lf 1351843)) (node (lf 869299194305118384) (lf 1080959575597105168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761933) (lf 8265042163909842763828) (lf 761933) (lf 761933)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11068532865973856059428) (lf 139651063988264) (lf 1071986465498316908) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 1116987273641295912) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 109964048269376) (lf 7852564517) (lf 7852564517)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 69826975227999) (lf 12349145096) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1135014320024813612) (lf 16510287990) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 1135007169977434152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 8265060189303468556360) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895238) (lf 3457321) (lf 114358605185036) (lf 13422895238)) (node (lf 134702591025301) (lf 918844280247222339) (lf 134702591025301) (lf 134702591025301)) (node (lf 131956429430984) (lf 8264961094718503436332) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792429613) (lf 9150666047623862812768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 172037) (lf 3440993) (lf 8707601875600417259542) (lf 172037)) (node (lf 532541) (lf 1144031966183538774) (lf 532541) (lf 532541)) (node (lf 66526426882121) (lf 8265042160611307880494) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507057856689) (lf 138000521805862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1026919682631049378) (lf 107215269134352) (lf 8707908128071660404772) (lf 1026919682631049378)) (node (lf 15369609413) (lf 1135007169977434128) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738600517712) (lf 9371909858729212428340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775538391) (lf 16846225512) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 9076734907762302648328) (lf 2483200005)) (node (lf 131404458746023) (lf 900818886352986164) (lf 129755526299716) (lf 131404458746023)) (node (lf 59928820162573) (lf 1008918473160097832) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642343) (lf 9150666034429723279432) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957189) (lf 3391803) (lf 9002749776382260445198) (lf 1140957189)) (node (lf 11437512784544503480342) (lf 13690830915) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443400341) (lf 9150485875051465343020) (lf 16443400341) (lf 16443400341)) (node (lf 132507057627309) (lf 1130512367248523272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429905047) (lf 3359083) (lf 114359276273686) (lf 14429905047)) (node (lf 4362592311) (lf 95660598951952) (lf 4362592311) (lf 4362592311)) (node (lf 16711885001) (lf 8265105211006091182126) (lf 16711885001) (lf 16711885001)) (node (lf 16577880243) (lf 138003206242392) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035927981531652258) (lf 136350381572112) (lf 8560226090190170095654) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 1008918473160097808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 9298059833138968330294) (lf 942187) (lf 942187)) (node (lf 9372063017957968363702) (lf 6051171642093026263048) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 6051198665889813790732) (lf 2617319431)) (node (lf 131954281685164) (lf 1144013272338382900) (lf 129756331606096) (lf 131954281685164)) (node (lf 130306960629957) (lf 1080987063388209192) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803303) (lf 8855446073854818779212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25839664226315) (lf 3293509) (lf 792716007721582612) (lf 25839664226315)) (node (lf 9076653869361651826838) (lf 1144026468625399884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 8855401020266358947884) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826438324271) (lf 1130512367516958732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237135) (lf 3252619) (lf 8707610890496253411364) (lf 1237135)) (node (lf 1581121) (lf 918828887084204048) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 8264961099116549947444) (lf 1827027) (lf 1827027)) (node (lf 16712114419) (lf 1130522266879852612) (lf 16712114419) (lf 16712114419))) (node (node (lf 90068884478223274941366282) (lf 112163272884264) (lf 1044943977013116998) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1117024657037197328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 8855401025763917086774) (lf 1990851) (lf 1990851)) (node (lf 136905775456441) (lf 8559964864919107715080) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 792724803277864972) (lf 13355901063)) (node (lf 64324987297813) (lf 1135014320695902262) (lf 130857722298476) (lf 64324987297813)) (node (lf 62128917192777) (lf 9297942734051098345516) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726059) (lf 138553498501216) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250851340) (lf 3178833) (lf 11812372500) (lf 1225023080250851340)) (node (lf 417835) (lf 16912449603) (lf 417835) (lf 417835)) (node (lf 135804250415255) (lf 8264952088618760306734) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144045712696983726) (lf 138001058529300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1351717) (lf 3383707) (lf 8781532974780047196196) (lf 1351717)) (node (lf 680003) (lf 819754091852234768) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 112162266251316) (lf 16980386013) (lf 16980386013)) (node (lf 2023543) (lf 1130531063778312272) (lf 2023543) (lf 2023543))) (node (node (lf 97318390292645) (lf 819749701120606252) (lf 16510222454) (lf 97318390292645)) (node (lf 128107668906183) (lf 900815587817930792) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 7896125303430559924288) (lf 15638241477) (lf 15638241477)) (node (lf 1007723) (lf 91268592222216) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 286725) (lf 2072701) (lf 972874285662797832) (lf 286725)) (node (lf 103915728511141) (lf 11544059948) (lf 972891881070067792) (lf 103915728511141)) (node (lf 114912455598217) (lf 900818886352863272) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 117660629778496) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899020805) (lf 3195173) (lf 936845488912203788) (lf 4899020805)) (node (lf 101716973740197) (lf 918841539252813888) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 98967589650476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941613) (lf 138555109113976) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3359063) (lf 7969930269934786052116) (lf 5570224147)) (node (lf 2056381) (lf 1008923977362178134) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 100067235512366) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 1130511268676403222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29140078338053) (lf 10939072528) (lf 8560181053094384680996) (lf 29140078338053)) (node (lf 1613893) (lf 1008905279020367888) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 9298077846437966217268) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 16846028880) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 8707745983091911983112) (lf 1335443)) (node (lf 11142328850567594852390) (lf 918829992434565166) (lf 108864805060676) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 1080969471201902632) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 117661166649416) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3506477) (lf 129751768203276) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 963880277192015907) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12470512451469747699730) (lf 105564659515436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104396091627) (lf 9372063014101892137072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 98966046916740) (lf 3162467) (lf 8560036930209727168534) (lf 98966046916740)) (node (lf 499757) (lf 1135039060579942512) (lf 499757) (lf 499757)) (node (lf 8120967257) (lf 112161863598126) (lf 8120967257) (lf 8120967257)) (node (lf 8892402629997261095088) (lf 1130522264866586662) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 30239724216359) (lf 112163272884240) (lf 134151425392676) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 963875879145439248) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1585320401323098192) (lf 9150666023434607001652) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775440087) (lf 1130538762373087342) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 118756383326216) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 12080930868) (lf 8560262136579375169606) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 14362001448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731139051561) (lf 117661435084876) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167751181) (lf 3375425) (lf 11812323342) (lf 5167751181)) (node (lf 135802505339063) (lf 1008918479804039244) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449493) (lf 8265060173910305767468) (lf 16443449493) (lf 16443449493)) (node (lf 9298240007368016167116) (lf 1130534357481406472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972860937) (lf 3162479) (lf 127553416003606) (lf 5972860937)) (node (lf 8523341871) (lf 112155286634512) (lf 8523341871) (lf 8523341871)) (node (lf 761931) (lf 9150593962542034059310) (lf 761931) (lf 761931)) (node (lf 66528306159669) (lf 138005219508342) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 57727112241189) (lf 139648916504592) (lf 118758396592166) (lf 57727112241189)) (node (lf 40136939708425) (lf 14362001424) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 8855355989767643299894) (lf 1925349) (lf 1925349)) (node (lf 2039929) (lf 792714907404632072) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 3408145) (lf 792723703766220812) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 918834384642531382) (lf 8781713147352444665944) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 1135039055815114792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 9372026965513663807564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1215997189231337482) (lf 3260743) (lf 7231862348601457147924) (lf 1215997189231337482)) (node (lf 136902151184565) (lf 15033720928) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426781003799) (lf 9298167914032467279916) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192090799) (lf 16845471756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1843393) (lf 3539321) (lf 882806693040783396) (lf 1843393)) (node (lf 21475369022) (lf 1135001672419213328) (lf 21475369022) (lf 21475369022)) (node (lf 2056395) (lf 7527136372163099492404) (lf 2056395) (lf 2056395)) (node (lf 139104933028069) (lf 1130538759554515012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15772016811) (lf 123151745310760) (lf 1071971072335528016) (lf 15772016811)) (node (lf 57730333745161) (lf 1144052852273938448) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 9298167919530025418806) (lf 7852597349) (lf 7852597349)) (node (lf 136904835801273) (lf 828752500516749320) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 11812274184) (lf 1106053)) (node (lf 130304007577741) (lf 1008900885470511148) (lf 1108004267937939544) (lf 130304007577741)) (node (lf 128107668971721) (lf 1008905279020367912) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 138551351017536) (lf 1892455) (lf 1892455))) (node (node (lf 40134926016521) (lf 3326245) (lf 12349177868) (lf 40134926016521)) (node (lf 134702322573477) (lf 963875879145463872) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 9150395803058917769260) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792478797) (lf 9150593984532266614870) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 3359067) (lf 118757188632596) (lf 14161191059)) (node (lf 1466539) (lf 1117010368419266646) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 9150404811357684154414) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 1130537656955863062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414891845003001860) (lf 98966985670672) (lf 108862657576996) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 1144013269854748688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114603743) (lf 131953475846196) (lf 17114603743) (lf 17114603743)) (node (lf 69826975260727) (lf 1130537661385048152) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 872488965) (lf 1148555360443547838) (lf 7969885227341442498568) (lf 872488965)) (node (lf 131403519221931) (lf 1135002774548742190) (lf 114362363281476) (lf 131403519221931)) (node (lf 15772246155) (lf 1008916274136809512) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 138551887888456) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3277107) (lf 6125057700878335901710) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 1080973874818842696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 9298023798844391161900) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 1130481580922486792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838659591) (lf 3309923) (lf 11812388886) (lf 5838659591)) (node (lf 12953559213) (lf 1135043458626453624) (lf 12953559213) (lf 12953559213)) (node (lf 14564384969) (lf 9298077843139431333934) (lf 14564384969) (lf 14564384969)) (node (lf 1990771) (lf 1130537658029604902) (lf 1990771) (lf 1990771))) (node (node (lf 56628540203047) (lf 1597456) (lf 972874287676063782) (lf 56628540203047)) (node (lf 118210990497927) (lf 963880277192015888) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305041) (lf 9372062981116543303732) (lf 15101305041) (lf 15101305041)) (node (lf 140204310421687) (lf 16846340214) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8781713103371979554824) (lf 13221601413)) (node (lf 132503030849709) (lf 1008913530995081268) (lf 129755660517446) (lf 132503030849709)) (node (lf 114912724082829) (lf 16912449576) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 138552156323916) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 94567463469188) (lf 3506497) (lf 9076734911060837531662) (lf 94567463469188)) (node (lf 135801968418967) (lf 1117004868713644108) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854691524) (lf 117659287601196) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9298226494919463764140) (lf 1130481581190922252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153937533648904) (lf 3457393) (lf 135249997512726) (lf 153937533648904)) (node (lf 17114341567) (lf 136347495235600) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 9372026949020989390894) (lf 680011) (lf 680011)) (node (lf 66528306044981) (lf 138002669437008) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1333122667058085924) (lf 107213926793256) (lf 118759605272664) (lf 1333122667058085924)) (node (lf 57730333745223) (lf 16912449552) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 117659958689846) (lf 1925351) (lf 1925351)) (node (lf 66528306077785) (lf 81372987424776) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 10134560903) (lf 3358995) (lf 7969732107153134878732) (lf 10134560903)) (node (lf 12282388627) (lf 963870386754863158) (lf 130856380121176) (lf 12282388627)) (node (lf 1712209) (lf 6715398563727063498796) (lf 1712209) (lf 1712209)) (node (lf 1117020816129425608) (lf 123159664394326) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95667109314694) (lf 3162443) (lf 90169885884436) (lf 95667109314694)) (node (lf 136352328261814) (lf 16107044931) (lf 136352328261814) (lf 136352328261814)) (node (lf 103366625961301253300994070) (lf 9298276000423524368428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203773485231) (lf 1130511268139532302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 319523) (lf 3391869) (lf 1062950678135930916) (lf 319523)) (node (lf 12953559225) (lf 900815587817930768) (lf 12953559225) (lf 12953559225)) (node (lf 8389402717) (lf 7527172400960118521908) (lf 8389402717) (lf 8389402717)) (node (lf 136905641205941) (lf 1130522267014070342) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 24741897609229) (lf 138551552344104) (lf 1062977067220303976) (lf 24741897609229)) (node (lf 114912455614661) (lf 963864884028997672) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 9298276005921082507318) (lf 7315693637) (lf 7315693637)) (node (lf 9187586568371679461560) (lf 90169080578056) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597573) (lf 1139548160517701820) (lf 1044936277747367944) (lf 1597573)) (node (lf 8707709976289488486564) (lf 1116987276527599660) (lf 15839199340) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 918834384642424872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 9372081002112122585152) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3260711) (lf 7969930265536739541004) (lf 109960357789828)) (node (lf 134702859493557) (lf 1116999922857476160) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159329734856) (lf 7527091331768779194412) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727060930605) (lf 9372026971011221946454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3318163) (lf 7231862349700968775702) (lf 1220629)) (node (lf 1548349) (lf 1144031961552699427) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 105564793733166) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074417) (lf 1130512369127571492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 125905692565637) (lf 107214597963792) (lf 8781623046772594769956) (lf 125905692565637)) (node (lf 112713432342661) (lf 1008906378532012048) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 8265105214304626065460) (lf 2089183) (lf 2089183)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7969930263337716285448) (lf 1409392645)) (node (lf 131403519221903) (lf 864790088998453300) (lf 118760409858116) (lf 131403519221903)) (node (lf 51132727140421) (lf 1144024264971190312) (lf 51132727140421) (lf 51132727140421)) (node (lf 15503777959) (lf 9371909869724328706120) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957195) (lf 3359031) (lf 7969732108252646506510) (lf 1140957195)) (node (lf 11437512784544503578662) (lf 1144024264971190339) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352149) (lf 7896107278036934131756) (lf 14564352149) (lf 14564352149)) (node (lf 132507057823917) (lf 138000521560072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 3228009) (lf 107762206408726) (lf 118209782145171)) (node (lf 16980091053) (lf 1144052854756982908) (lf 16980091053) (lf 16980091053)) (node (lf 136903762043081) (lf 136351119769646) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577896691) (lf 138001864065092) (lf 16577896691) (lf 16577896691))) (node (node (lf 100617059360903) (lf 123158389325840) (lf 972878685722574886) (lf 100617059360903)) (node (lf 963880284776317062) (lf 1135017065582231568) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 876645) (lf 7896107283534492270646) (lf 876645) (lf 876645)) (node (lf 140204310192311) (lf 8559919828922833928200) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 6051171644292049518604) (lf 7231862348606289805445)) (node (lf 131953275027628) (lf 1135006073083625524) (lf 118761215164496) (lf 131953275027628)) (node (lf 130306155323589) (lf 1117010363385823272) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 9150548943038434689100) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891447050372) (lf 3195205) (lf 118756785979406) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 1135019269370642508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269451923604) (lf 138550008840236) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 69826572574823) (lf 138000521592844) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 156136825651220) (lf 3228021) (lf 7305658340891777351716) (lf 156136825651220)) (node (lf 1564847) (lf 810742494416699408) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 7527091336166825705524) (lf 1810643) (lf 1810643)) (node (lf 13724918087124272316468) (lf 138005085356148) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154485291) (lf 109962102112296) (lf 1044942877501489220) (lf 3154485291)) (node (lf 57729796874309) (lf 1117015860944044048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 138550679928886) (lf 1990891) (lf 1990891)) (node (lf 136905775554793) (lf 828744803935240200) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 1482805) (lf 1116999922186387510) (lf 9003074085033454960744) (lf 1482805)) (node (lf 62128917192781) (lf 8264925065921484406828) (lf 62128917192781) (lf 62128917192781)) (node (lf 109412288176133265261412394) (lf 139652339056726) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361882121) (lf 3457357) (lf 882802293920530452) (lf 44531361882121)) (node (lf 499755) (lf 16643981379) (lf 499755) (lf 499755)) (node (lf 135804250415315) (lf 7527082325669036064814) (lf 135804250415315) (lf 135804250415315)) (node (lf 1080995317913796782) (lf 1130493676355878932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1368227) (lf 3506557) (lf 7969876235535350530084) (lf 1368227)) (node (lf 565315) (lf 1116988373152940048) (lf 565315) (lf 565315)) (node (lf 1024093) (lf 8855337974269622157364) (lf 1024093) (lf 1024093)) (node (lf 16980549813) (lf 1130538759688732742) (lf 16980549813) (lf 16980549813))) (node (node (lf 11068532857727317475340) (lf 810742501865848876) (lf 15839133804) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 1135001672419213352) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 8855337980866691924032) (lf 6778560549) (lf 6778560549)) (node (lf 1024123) (lf 7969741112153366380552) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 7305793433487435923464) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1144008874291871788) (lf 7674737355146901635140) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 1144014369366392872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798663) (lf 8855355999663247949896) (lf 7986798663) (lf 7986798663))) (node (node (lf 13422895236) (lf 3244331) (lf 8707836057283482812428) (lf 13422895236)) (node (lf 103915996881045) (lf 918844288233209928) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 8855256905078282829868) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792233005) (lf 9298240000213807661152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 434197) (lf 3473761) (lf 8781388851895389683734) (lf 434197)) (node (lf 8389140541) (lf 1117015865977405536) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 8855337970971087274030) (lf 5973401673) (lf 5973401673)) (node (lf 132507057660081) (lf 138001058676774) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1026915284114751620) (lf 109955994902544) (lf 9076843009546522525732) (lf 1026915284114751620)) (node (lf 13758931077) (lf 1144014369366392848) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600517712) (lf 8855446060660679245876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775538359) (lf 1130534364192292972) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 114358336749576) (lf 4630683653)) (node (lf 131403384938639) (lf 918833290969448500) (lf 7969930297422576746566) (lf 131403384938639)) (node (lf 59928551661581) (lf 1080976068271767592) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 9298239987019668127816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3020038157) (lf 3473723) (lf 9076536752677232869390) (lf 3020038157)) (node (lf 101717107957927) (lf 13691805772) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482329) (lf 9298059827641410191404) (lf 16443482329) (lf 16443482329)) (node (lf 139104127590605) (lf 1130517864806744072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 3178861) (lf 8707836062781040951318) (lf 963870385950048390)) (node (lf 4362592303) (lf 98959536488464) (lf 4362592303) (lf 4362592303)) (node (lf 136904298930377) (lf 8855401021365870575662) (lf 136904298930377) (lf 136904298930377)) (node (lf 16309182643) (lf 138004279984232) (lf 16309182643) (lf 16309182643))) (node (node (lf 1035923583015338118) (lf 136347495456784) (lf 114360350015526) (lf 1035923583015338118)) (node (lf 1646665) (lf 1080976068271767568) (lf 1646665) (lf 1646665)) (node (lf 876611) (lf 9371846809433940754486) (lf 876611) (lf 876611)) (node (lf 9372063017957968232630) (lf 6124958618387998687240) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 792714907673067532) (lf 4764803079)) (node (lf 1466419) (lf 1144021519816441908) (lf 130855843250256) (lf 1466419)) (node (lf 121509793800333) (lf 1117015860944044072) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 9150593979034708475980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25839664226311) (lf 3342661) (lf 828744804740546580) (lf 25839664226311)) (node (lf 9076653868811560468630) (lf 14362001443) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 9150548925446248644652) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438291503) (lf 1130517865075179532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1564823) (lf 3277175) (lf 91270471270436) (lf 1564823)) (node (lf 175926223028284) (lf 11543085072) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827019) (lf 9150404814656219037748) (lf 1827019) (lf 1827019)) (node (lf 136905641320629) (lf 1130531062973005892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745468587) (lf 1335336) (lf 13288996934) (lf 11745468587)) (node (lf 57729259970569) (lf 1135039055815114768) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 9150548930943806783542) (lf 1990819) (lf 1990819)) (node (lf 136905775325369) (lf 8707538817509052563464) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 828753600296828940) (lf 13356032135)) (node (lf 11363464594523139899412) (lf 1144014371850010678) (lf 135255768875116) (lf 11363464594523139899412)) (node (lf 53331750363153) (lf 9371729710346070769708) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943819) (lf 139653010145376) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851336) (lf 3211601) (lf 936849887495585812) (lf 1225023080250851336)) (node (lf 11585104751533025017898) (lf 16913031292) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 135804116164807) (lf 9150395804158429397038) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 1130512368053829652) (lf 1974385) (lf 1974385))) (node (node (lf 29140078370853) (lf 3408255) (lf 9002893903664964468772) (lf 29140078370853)) (node (lf 1614019) (lf 864790088797028368) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 7896125296833490157620) (lf 1810637) (lf 1810637)) (node (lf 69827109511283) (lf 1130533262801600592) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 97318390292621) (lf 819749694678155308) (lf 936856486981271620) (lf 97318390292621)) (node (lf 119310502125705) (lf 963865983540641832) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 8855355995265201438784) (lf 15638241445) (lf 15638241445)) (node (lf 2072827) (lf 101166882029576) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90119) (lf 68727329366109) (lf 1044931879700856840) (lf 90119)) (node (lf 97318390243469) (lf 11543273516) (lf 1044949475108126800) (lf 97318390243469)) (node (lf 128107668906181) (lf 918833285130780712) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 123158187999296) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134925950981) (lf 3227941) (lf 1044931879969292300) (lf 40134925950981)) (node (lf 101716973740181) (lf 12886237248) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226405969936) (lf 7896017206044386557996) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68727060930667) (lf 139654620758136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10109185075051545919507) (lf 3490135) (lf 114359142055956) (lf 10109185075051545919507)) (node (lf 1564851) (lf 1080981565829988419) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 7896026214343152943150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171728) (lf 1130522263792844822) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 55528894341157) (lf 94568939094032) (lf 8707755005684329529380) (lf 55528894341157)) (node (lf 11953940561512800755778) (lf 1080962874132037648) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8523620447) (lf 9371864822732938641460) (lf 8523620447) (lf 8523620447)) (node (lf 66528440279127) (lf 1130531064315183192) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 1597587) (lf 140204310388927) (lf 9076680864566774104072) (lf 1597587)) (node (lf 11142328850567594852366) (lf 13087653934) (lf 7969930296323065118788) (lf 11142328850567594852366)) (node (lf 12175328511995280900106) (lf 918844280247222312) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257863) (lf 123158724870216) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3359023) (lf 6051198666989325418510) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 963880277192015939) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761491) (lf 8265006130714777223212) (lf 1761491) (lf 1761491)) (node (lf 132507057873101) (lf 9372081028500401651824) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3195235) (lf 9076545764274534137878) (lf 1237015)) (node (lf 8389107757) (lf 1144046257687216240) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 7896125293534955274286) (lf 8120901705) (lf 8120901705)) (node (lf 1085498367919390896) (lf 1130531060959739942) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 30239321546759) (lf 286736) (lf 101166882275366) (lf 30239321546759)) (node (lf 12027736542807803314182) (lf 1080969471201902608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321433) (lf 9298239976024551850036) (lf 15101321433) (lf 15101321433)) (node (lf 136905775440055) (lf 16846274670) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8707908112678497615880) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 12080144436) (lf 9076770970644182138950) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 15033172008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642313) (lf 123158993305676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 12349194254) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1080976071694614604) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482309) (lf 8855355984270085161004) (lf 16443482309) (lf 16443482309)) (node (lf 9298240007368016167084) (lf 1130537656016338952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 153933104447496) (lf 3244399) (lf 129752439291926) (lf 153933104447496)) (node (lf 12953575607) (lf 327696) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 9298167915131978907694) (lf 1007709) (lf 1007709)) (node (lf 68727329415221) (lf 2056368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 57727112241161) (lf 139646432993296) (lf 8707908129171172032550) (lf 57727112241161)) (node (lf 48933703852103) (lf 15033171984) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 9150503894947532996662) (lf 1990885) (lf 1990885)) (node (lf 66528440393833) (lf 828743704423596040) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 828752500785184780) (lf 4764917767)) (node (lf 12282405043) (lf 918841538581725238) (lf 9003074076237361938520) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 1144046255204073512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 9298276018015710412876) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1215997189231337478) (lf 3293511) (lf 7305649324896429572116) (lf 1215997189231337478)) (node (lf 105565532897460) (lf 15033172035) (lf 105565532897460) (lf 105565532897460)) (node (lf 65427317907479) (lf 9371954890327439704108) (lf 65427317907479) (lf 65427317907479)) (node (lf 140203907735783) (lf 1130493675953225742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1835200) (lf 3187075) (lf 891813892295540772) (lf 1835200)) (node (lf 21475369020) (lf 1144008871808172048) (lf 21475369020) (lf 21475369020)) (node (lf 1126021967398977738) (lf 105565196386356) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16980582645) (lf 13154345028) (lf 16980582645) (lf 16980582645))) (node (node (lf 15771984011) (lf 123158389325864) (lf 13960085584) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 810742494416699432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 9371954895824997842998) (lf 7047258181) (lf 7047258181)) (node (lf 1121531563521933528) (lf 7969732104954111623176) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138821) (lf 1139548161054703836) (lf 882806691161735176) (lf 1138821)) (node (lf 130304812884133) (lf 1008913530458210348) (lf 14497022040) (lf 130304812884133)) (node (lf 119311039013001) (lf 1135006070465789992) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 139650862661696) (lf 7449944167) (lf 7449944167))) (node (node (lf 4899282953) (lf 3162407) (lf 7969876222341210996748) (lf 4899282953)) (node (lf 134702322573461) (lf 1080969474624847936) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 9297969755648862617644) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792478765) (lf 9371954913417183887446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3391835) (lf 8707908119275567382548) (lf 12013723795)) (node (lf 2056371) (lf 1135024764781297750) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 9297978763947629002798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107217) (lf 16845553686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274414894044026257412) (lf 98960543219728) (lf 114360215797796) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 900819985864507408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843423) (lf 136351522422836) (lf 1843423) (lf 1843423)) (node (lf 65428660084791) (lf 14496522328) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1409359877) (lf 1148555359906676926) (lf 8560181037701221892104) (lf 1409359877)) (node (lf 105015240155303) (lf 1135014320159031342) (lf 8560262135479863541828) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 1080973869248479272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 139651399532616) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3375413) (lf 828752500919402510) (lf 13624500363)) (node (lf 1499191) (lf 1117002666804314179) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 1130484879457419272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838921751) (lf 3342691) (lf 936849887629803542) (lf 5838921751)) (node (lf 16980123837) (lf 1144050655733727352) (lf 16980123837) (lf 16980123837)) (node (lf 16711885015) (lf 117659421818926) (lf 16711885015) (lf 16711885015)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 88859811084653856798556166) (lf 117658683621392) (lf 1044931881714122790) (lf 88859811084653856798556166)) (node (lf 127007083520135) (lf 1008916274136809488) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101272273) (lf 9372080995515052818484) (lf 15101272273) (lf 15101272273)) (node (lf 135805995245751) (lf 792710509358055432) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 9003074032256896827400) (lf 11074183301)) (node (lf 132504104607919) (lf 1080962874132160564) (lf 8560262142076933308496) (lf 132504104607919)) (node (lf 130305886871749) (lf 17046683688) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820872) (lf 139651667968076) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112159649513604) (lf 3522881) (lf 114358739402766) (lf 112159649513604)) (node (lf 135802505322647) (lf 1117004865827602499) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679371776148) (lf 123156845821996) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9298240007367613317292) (lf 1130484879725854732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153937533632520) (lf 3482023) (lf 792724804888477732) (lf 153937533632520)) (node (lf 12819292335) (lf 138546786926608) (lf 12819292335) (lf 12819292335)) (node (lf 1007699) (lf 9298276001523035996206) (lf 1007699) (lf 1007699)) (node (lf 68727329300533) (lf 138003206307928) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1333122667058085896) (lf 98966985670696) (lf 127555698294888) (lf 1333122667058085896)) (node (lf 48933166964745) (lf 17046683664) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 123157516910646) (lf 1990887) (lf 1990887)) (node (lf 1693419988264583256) (lf 6051207670890045292552) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8560027917512914272268) (lf 11208302727)) (node (lf 16308953267) (lf 963877534855512118) (lf 134154915053656) (lf 16308953267)) (node (lf 53331750395977) (lf 7379481350381815316524) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117024664621465800) (lf 131955757547606) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9346855575561) (lf 3244363) (lf 792724803814735892) (lf 9346855575561)) (node (lf 136352328261812) (lf 16107724912) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038939215151126) (lf 9372062976718496792620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452463) (lf 1130533258372415502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 352291) (lf 3416479) (lf 1107986674409717796) (lf 352291)) (node (lf 12953559217) (lf 11677319184) (lf 12953559217) (lf 12953559217)) (node (lf 794717) (lf 109963242962996) (lf 794717) (lf 794717)) (node (lf 16712114357) (lf 1130531063107223622) (lf 16712114357) (lf 16712114357))) (node (node (lf 59926403915789) (lf 139648916504616) (lf 1071984266475061352) (lf 59926403915789)) (node (lf 119310502125765) (lf 1008900880973791272) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693605) (lf 9372080996614564446262) (lf 7315693605) (lf 7315693605)) (node (lf 1121531562716496056) (lf 792724803009429512) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 1062950676256882696) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1116999921515298860) (lf 15973417070) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 963870381587218472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 112163608428616) (lf 7986864231) (lf 7986864231))) (node (node (lf 109960357789828) (lf 3309863) (lf 8560226075896518934540) (lf 109960357789828)) (node (lf 101716973625493) (lf 1135012670153392192) (lf 101716973625493) (lf 101716973625493)) (node (lf 131955422757064) (lf 100067101294636) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722466349) (lf 9298276023513268551766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 172051) (lf 3375457) (lf 7305649325995941199894) (lf 172051)) (node (lf 4362575925) (lf 1144031964036055126) (lf 4362575925) (lf 4362575925)) (node (lf 66526963769431) (lf 109962840309806) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507191877809) (lf 1130531060825522212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125906229436549) (lf 105564055535632) (lf 9076770951952484466724) (lf 125906229436549)) (node (lf 15369576645) (lf 1080963973643681808) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 8855401024664405458996) (lf 1843297) (lf 1843297)) (node (lf 113038991888536552793096246) (lf 1130537662458789992) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 8560226073697495678984) (lf 2483134469)) (node (lf 131403384971431) (lf 878307492533633076) (lf 8707908145663846449220) (lf 131403384971431)) (node (lf 59928820162629) (lf 13690830888) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 9298167929425630068808) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3020005387) (lf 3424567) (lf 8560027918612425900046) (lf 3020005387)) (node (lf 11437512784544503578646) (lf 13690830883) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443400389) (lf 8265042159511796252716) (lf 16443400389) (lf 16443400389)) (node (lf 139104396091597) (lf 138001058430984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 3309929) (lf 108861718052886) (lf 12282159239)) (node (lf 1135012671898681516) (lf 1144052856904466556) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101272265) (lf 138550143057966) (lf 15101272265) (lf 15101272265)) (node (lf 16443662515) (lf 138001998282822) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005875364007) (lf 131952334995472) (lf 1062950678270148646) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1144024264971190288) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942181) (lf 8265042165009354391606) (lf 942181) (lf 942181)) (node (lf 135805189939383) (lf 9076428662987640897544) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3293449) (lf 792711609138135052) (lf 1105927)) (node (lf 1080969475564880044) (lf 1135006070465912884) (lf 8707908152260916215888) (lf 1080969475564880044)) (node (lf 114912724033677) (lf 1135024762163740712) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487591464) (lf 9298122895628379537484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112161729912964) (lf 3227973) (lf 8707908115977032499214) (lf 112161729912964)) (node (lf 9076653869361651925142) (lf 1144026466477916236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854576788) (lf 139649520484396) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129856897071) (lf 138001058463756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 156136825651212) (lf 3277173) (lf 7969741127546529169444) (lf 156136825651212)) (node (lf 17114325167) (lf 819749693805658128) (lf 17114325167) (lf 17114325167)) (node (lf 1810635) (lf 100067638165556) (lf 1810635) (lf 1810635)) (node (lf 13724936101522781798452) (lf 2056376) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154468875) (lf 109964249595944) (lf 13154779204) (lf 3154468875)) (node (lf 44535120437257) (lf 1135030259721961488) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 139650191573046) (lf 1925315) (lf 1925315)) (node (lf 136905775554745) (lf 7674521149379438624776) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 9076536751577721241612) (lf 13355835527)) (node (lf 29140480991253) (lf 1135007172595253302) (lf 134155988795496) (lf 29140480991253)) (node (lf 53331750395921) (lf 8855220876281263800364) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960235) (lf 131956428636256) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224988445433233416) (lf 3490125) (lf 972874286468104212) (lf 1224988445433233416)) (node (lf 516147) (lf 16644595832) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 98967723868206) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788374702) (lf 1130494775867523092) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1400995) (lf 3539325) (lf 8560172045895129923620) (lf 1400995)) (node (lf 581699) (lf 1135002771930857488) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 9298059832039456702516) (lf 1843421) (lf 1843421)) (node (lf 16443547829) (lf 16845946950) (lf 16443547829) (lf 16443547829))) (node (node (lf 11068532865973856059404) (lf 810742495423397932) (lf 15973351534) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 1144008871808172072) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 9371846814931498893376) (lf 15906709733) (lf 15906709733)) (node (lf 1040507) (lf 8707610875103090622472) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204363) (lf 14093884496544902529086) (lf 7674728314962298044424) (lf 1204363)) (node (lf 1433647) (lf 1144021519279570988) (lf 7969885260326791331908) (lf 1433647)) (node (lf 8560262142083443753096) (lf 900825483422728232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 9150503904843137646664) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3309867) (lf 9076770938758344933388) (lf 1006739467)) (node (lf 134702859460757) (lf 13423108168) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 110016824881924623630630988) (lf 9298276029010826690656) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3556941829) (lf 3490145) (lf 9076536757075279380502) (lf 3556941829)) (node (lf 4094074925) (lf 1144037463741677664) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 9150485876150976970798) (lf 8120901719) (lf 8120901719)) (node (lf 132506789224625) (lf 1130511269750145062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1026919682161262724) (lf 109955995164688) (lf 127554355527716) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 900825483422728208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 9150593965840568942644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672231) (lf 1130537662727225452) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 8560262102494514708488) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 918833285130903604) (lf 8560226107782356140102) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 1117004865827602472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 9372026963314640552008) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167521805) (lf 3506491) (lf 90169483231246) (lf 5167521805)) (node (lf 135802102669491) (lf 963882476215304227) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832836757) (lf 9371846803936382615596) (lf 14832836757) (lf 14832836757)) (node (lf 139104127590573) (lf 1130522262853320712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675913) (lf 3195245) (lf 9076770944255903072278) (lf 1543675913)) (node (lf 8523358271) (lf 100059182333968) (lf 8523358271) (lf 8523358271)) (node (lf 1117015867454570696) (lf 9150548926545760272430) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9224480056519836713138) (lf 138004548419692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 138549404860432) (lf 8560262118987189125158) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1117004865827602448) (lf 44535120453701) (lf 44535120453701)) (node (lf 942147) (lf 112162400469046) (lf 942147) (lf 942147)) (node (lf 9150697582724241866934) (lf 792711608869699592) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 6051207673089068548108) (lf 1543626759)) (node (lf 3691421747) (lf 864791194952532022) (lf 135253889826896) (lf 3691421747)) (node (lf 130305886822541) (lf 1135030259721961512) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 9298167931624653324364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 7674521155976508391444) (lf 9961448974183116652550)) (node (lf 106115288719541) (lf 14362632278) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254343) (lf 9371909854331165917228) (lf 65426915254343) (lf 65426915254343)) (node (lf 110621361578709332567834670) (lf 1130531059214909452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1564815) (lf 3342711) (lf 972874287541846052) (lf 1564815)) (node (lf 175926223028284) (lf 1008900880973791248) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056415) (lf 9297978767246163886132) (lf 2056415) (lf 2056415)) (node (lf 16980549875) (lf 1130533261996294212) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611234443) (lf 1597480) (lf 972891880533196880) (lf 11611234443)) (node (lf 57730333810761) (lf 1144046255204073488) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 9371909859828724056118) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905641238745) (lf 9076473698983914684424) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1122313) (lf 3490077) (lf 7674593209172499939340) (lf 1122313)) (node (lf 11363716799950764785700) (lf 1144021519950659638) (lf 135256305746036) (lf 11363716799950764785700)) (node (lf 62127843385361) (lf 6715425585324827770924) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943787) (lf 136355548954736) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250834952) (lf 3244369) (lf 972878684514615316) (lf 1225023080250834952)) (node (lf 1564861) (lf 17046986878) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 9297969756748374245422) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 1130533258775068692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24741763391493) (lf 3506559) (lf 9076680879959936892964) (lf 24741763391493)) (node (lf 1630403) (lf 900818886352863248) (lf 1630403) (lf 1630403)) (node (lf 2072797) (lf 8265060178308352278580) (lf 2072797) (lf 2072797)) (node (lf 66528440377431) (lf 1130534362313244752) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 130304007577771) (lf 864785697394393132) (lf 1044942878038360132) (lf 130304007577771)) (node (lf 128106595147913) (lf 1008901980485435432) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 9150503900445091135552) (lf 16443613413) (lf 16443613413)) (node (lf 2089211) (lf 882802293115224072) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p38407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ffe33b86f4a7fb1c3431186f4a7f71364157813ca7f31c34980537f83ca0c4a46ad37f11a94fde01993cea7eb05b430f82b303614fce0b6862103614fc6314932aa7df239c9f181aea7db0ddc30e84df07514fae1199326a7d31cbc3cb53e7a5c223829f2c7bd0f7e18ac2a253e3922a225a9e9c8e727a6193a9f0c55d08c14f7e32793dd843e1bf412c53db841a117c06853d98c561f0c9ebc5d50df54f569e88654a7a7245449b53d1a6c624c29e7c3750be20e32287c7bb0dda177a286c50d0ab6143a97ec07d25f94f36253850aa7971cd430285dea79301249ca53bd85664ef242bc61d09d20ea216dc91510ad0b6616c830705b54f1e2fc87df0cd94f162fc87e10cd94ef60b693bca78720b437d53c181be4efe449886392b6218a9dec61500ca06c29ddc7350fae1efa1d9c37f07654ee6209809a855b01dc1db42a9855a0c0415452df80fa4b7a9dbc4f707654ed60208093002e03429d9c7a326514ec60b9804b03311b3e08481248d971b3c2e286caa75f0c1417f882ea75b122c2bc846aa7571fd42b880c126921a740fb89731147253c45153a98c2619529d3c1d5044d4e9630481a0a74712e42b353a1814a03329cfc6050ef14e7616282bf0625426606090989c8f0d3c1694939890211e4723418b918624e201bc16b006e07bc0c551e5814a03423e0c12f22991ef63de85cf0f81478e8f191e50dfe47820e0c633038111261a48448a73703b40ef80a50435230617e88d1118122de4b188b6a733085410e81df019d4e5e3dd87b905a214229cac0a5019d4e4e254873ea72323844a9c96912a54e3e0bb81df00514de602e9378a71b006c2ef538b8c420e9e1bb83a6a7130ddc03483a8911322244abc94912ad4e1e1338312a70b05d431785dea7071be442953818c5e01bc0de537f92d221529bec6f912614dee9b188faa6f30ddc1d3809111be259c429537787c60f2475d537583ba08fa9b9c481168d252e3fa894aa6e3177c40087390acd4dbe3118668a6db045c9b5c00b1106259c419536982d64b640c7496d867a0d7a423c96d108e4d9e48c859e92c325c43e78849909225821c5c37507154d96441936392ce237a9b0c16b03154d7e0368094a6bb0dd42f383d507154d6e37a81dd06254d662f383d90ca94d5e3ba881281af16541ac882e81a7034c00780d6a6ab4d142cf53538afa0e4423153518ffe16443da882ca69f199c246872aa69b0d343ff879910594c7619e931ca6971dc43af85de903b1fdc3c1881ca6930c9c34e880aa68f16849a2c3632687247c49088cc902b1ffc1a6858d105a18ac197857b102a19dc99e45458b1a4d02224c1dd04960912221c4430a8a11229a0c7ff069a20ba99fc58110294cf63fe8813102a1cd42ff85dea677093c391409d82e601143038299033d026e04e800d013520e6036809a906f002c41c8836a67319f421743bb80f60eea99bc7ff0f3220b42ad873ea66b1684411933392f2245a998c91b10e7258c43943bb86fe141431883baa65f0d5c418532d8bd2062a995c175058e06fa994c3531055131e38f83f70cdd12de25b84c70acd4c9e0ba862903794c961378312a64715f423353218ede1fb298fc26705a94c7618e8362a637259c4985319821204f2418c7ff10610ed61bf83b4a62f129c2b3494592ce2512420c84112b14c5627f8566a627221449953118c12014c1cf530f922a236a986c71f04b122164b48884876b13e41fa83b4a6170fdc446c627260d21160858312845f21144464229845e08a4189490b9292242a984c37f07694c1e1bf83b6a5fb0dfc97e53058aea15bc67253038c061b22980c6770de14bfe3ff81c10c5e18cc41852fd8c6a0eda97dc633037d4be639d87bea5ef17543bc52f58afa133a979c63125e30dfc1dd52efa5b61682976c37f0c6a0eea975c1750c6a0702974c5790916118a973c6850e0d4b9625384d49283256c4a052e38ffa2052970c96911a94b7e31a81be920b25ec48252dd90f22462450c96f11414b6e9498918920f248448352d991b6245444552d7865a4aea96ac6850e15242646a896912114b4e459896310f520ae3ff882aa5a323544b48932a59f1d2c1918808a59b19dc36352cb9166258c4b8467183ba0902337c66f0b8619c2964c5cf0baa1bc2963c5c30b8a1bc2962d28712e94b0e059868525754b0631587ba929b048c1ce84d69097212c4a652a3864a4a8a4b5c97912d54ace19092b2a57f0b741868248a57b05dc0bc8312a577077410c52b98856159a95bc7fd066a1b0c40b52b58c921c22492c7f512494ace3fa85750e962022958c33b252d4abe463887992de21e2434d29b06bd21364268868a55b231c458c96f11614aae1c083830acd4aa6065819104354a9e142929ea54b04543a084d0a54715d434a880aa543099c94fc1dd06620c4a94ec57502a94a6e94988c690a3214448284eea5330cf419d8d00a52f097c15b49258aea202237cc967111d1bde37b85cd0df1233e1af884f909e233a41ac835124a1702455c94f1155229e4bd88a6a52b129c268494b8e0e202c4a5929392de25b24bcc97b12f14a460598218a51f0d8c946c97912f62312945c33d25130c6c1b180bd119a055c943c84d10fd4a1607d836790f225bc432436586ce0bc41b252838ade0c6c0aa45a5885211822d1c5a50a82168a940c33b06c9) (ReplayFast.packedGroup 6 0x51cea3992a2a7cf4f9c1d4549f899e504e2b084628cb300e495186132825195e82f9119222e445430980630072504c95145b38cb216cc32b549da0be1384836549b9262193aa4cc0712611253e038894ea92f16540b15495885602c295fc34f257d225e41f8896a7df018c9f793e305a218a40de821f01ce218443192e111c60e9c2d9861d22fe41dc21c838aa7c7018c831915327c6027c070949390c2218c97088e329130e2c2d983a68fbf1f7c26a548181e24192a39c83311a5513ea4080e0a7df018c9c588e310c6038404f9064a7c7418c21c9152a797459421c9066a7574d242f3803d272f24cc9709458a6af184c1d353498bce194a996d37b09114bfe9c592cfa7c64fca951c43926b925ee01a896f88720e224b3c601073d258e119895d8c5e06f24adc6350771253e31383b88a1f18ac287494d8c664e5a4a4c04928e524ee30c93ee8dc31864370492f864e4eaa496c17525fd24ae1be9488925301ac0494921879a513a48fc37d2795215e1bb8856922b05ac99649138fea4d22488c7fd26ad205640a8544903b162440e490f8afa2532406c7f51019063e0b5818e831305ac0c4418d82d606321c3c375070d0e261ba8388871f0dd41c741b382da06ca1d4c377075106be0b681ae903f1fdc40f48258fee2092410c7f7104124363fa92a291a31fd496748098fea20221d2c3770749202e3fa880a90471fdc411438d87b20e32440c8d1110121ae468886a917f248445f48f79242247a461c92111ed21d649088749087230c421485d9186217244fc915113d20fe48a883e91cf2454473485b922a216a47ac94f11e923ae4a788ea9137253c44d4867929e219a459c963116522f64b788bc90db25bc43648f392de23ca33ac97b0ce923b64bd88ec820f25ec08348b592f622d245dc949117509964a48264920725244ae442792b6109a41ec95b107923fe4ad88fe894b259c25248ad92ce22b2419c967106519d649d86748b8324bc2e04901925a1702478c92b0b8123be49485c08aa3244c2a848ed921a154245fc9110aa122f64878550894b240425248bb92061292213c8ef084d22b64768426913f23c421342fd917e0bf244ec8bd05f921b645d82fc84cb22b413241db913e076a41ec89d03b5041e4368106801720f4005483b9076002a419c833001520fe41f800a9087210c00554918baa1b1aa47c62d076550e60319438a91b01b4a1153f380d24fca156c37f05594e960b993a4a72720049c940378bde00da9c5c06927154ebe2c693aea6730e0499c533f8ffa4cfa1dac07b07694cae03c932a8e7f200439f41e982ee07a2414c7ff105120b63ff882c905f1ffc41741bd82ea06f20ddc175037510be1c0842e834305cc0d0419f82e6067a0cdc173033506760b9819c837305d40dc468390061a0a409c7fd102520463fe8810901f1ff440743b986fe0ee2139c17904e506660b98198902f1ff440b4925865224921cfc37d073d0b4603c82d0a88b18c4a2253f180f24fc2a0ac07528294d461a9935081af1ffc06b52eb80fa4baa988c37d26214ade2c092b6a917018c03490aca913115c1cf5487861a0c2416a5485805217440de43a38c260ddc9ea83a2a907129c283548190be234aa3fc5b50dc151f631892fb85964eea0d8c61502da4bec0d8421d851e0c4a10bc21706060872a3dc3f3260d51e637f864ea8ef01c49835475813e038a1c6c03d071951ce092801f019951c6038946f8c5a4c1aa09d3e7074d4c6e0378092911f184c447931b27514fee3009412a70301b404952a184b2096c43fc34f254108ee43f82fd124222fa0dfc06f02ea4e043178237047606fa46fc06f280522664618898911f05b41bb888f11be06c49fd83a8a8db10ac23341bf837e51ae15e8312a8d3024c00780eca6fb4df43295467808e10249af5465827a004404954638c5619dc2ef52fba6fa1952168c17505a24beaa30d3d10ca5517e0ba82c90c6606eaa2ec175037e06f415e8228a80705d4a0153b78c624eda1c6c3750bce0e32a2dd2af06b9512e1bb944aa74718cc16493ba899313249d1545986ea0e32a2bc16d0361515616382eca8a708cc0e053ef82da50e411193eea8a303bc04841c180f205d416881c0a89f17943e693a8a5bf05d496f544d8aee16c2a25c4e107514b7e16392dea89301dc97854038c66500aa23c6790acd216603e92ec8317062c42c54118a02504225ac4b50acd51161bf807b0a0a0ee299ac57d09a125a62c39334927f25a449f54438be21d5242fc96710bd251e4ad8946a883011c04a48b992f622e417e543f86e2096aa1ec7350f7150ee1c880cea87318641d354378baa1bd2a1ac04301290ede1bf862707fe0eda4afc17525bd135e3cb895f1131134e269855509ad50ce1968212a8631ea4286542f8086024aa16c3a72857038ca14c86311c5509e2e286f4a84b15842ae8506a8470104049542180820252a03c40b280d507e165813ca8270df40269412a83b0dc4a02941b85de0bb41a8941985260a1c18954178ce61a82a0ac231264d4f8e9f188e6a827117c1cf445d88ba11442b3541189fa159aa07c4fb027950363cc85dea8170fc4335495f9186257a493c969124e170246dc175037d210642088daa813189c1f894078bf619b2052c0a501d9501602480a703fa0332a01c2c9037d50061ba80330719)) (q (ReplayFast.packedGroup 6 0x1be441988ff28ae06cc32480db090d42a68c18071284641b482ac0f128752396a46905501e241b41fe906a90bf018404d83bd231e217c8c2807107e6508ca62917690bf463c04d88e50f9a144c42f91172312105242fc06100e20fcca11809300865304a5e88d310be41e69e5907891cb1f2c030806d291a4e044728011027a45c416594b320ed429e21b935ca0ab41548aa83fd22ad4156773806120aa0ff48c2944f20d541560309191289e41b2773cee707fa51f2773d18307e645d2472c127231a0fcc8bb87cb0f9a45f48b240a381360ef48c780a308260ffc20590b91dce42b485a90b32162522c31093e3215213841d488e111ca4b844818141214e42bc4b79055283a42f43f090ba92df00e44b753e3a91a4e0482a802b08720e249efc8d323434d8c9c55173a7164dec24250b98136028c20583ff08260ef48c790b922aa455c0319193222213841d288e310c64f2c83180412846005c8b99150a32752349c09063005603c49f150b98136028c20983bd231e018485c938b11c2238c9708863295646849e5906d0082508c00b94b7019a08341c385ed23254f2e0788892a343463c04d83bd29564e2c471886311c24b84310806108164f2c9ef80f129a6010c0498017003241e409280cf019a10c410683870bda17c488d91a109c21dbc73854d3a31e018404d83bd2716238497088e310c652ac205862127964f7c078897b21b2050487654d18e2a4dba9efc09b08260ef444993df0086024c00b94cf019e0334218820d070e17b48d154cfa93a2f129efc09b077a463c4bd93df21b3436401e8389086210dc9da820d223525eea68897aa79723a444c88e310c62384970806100da52349c08011005604f49e782af0366088ca6180f120ea41cc2fc871526de0e243f093caa987224c83c497ba0be25ec86c54ab8136102c8c05473841a4ed28bdc5f90c4a1f5433450b98136028c1ff841321720104a11801722ce45ce1b880cf22e6059a8bcc58f0b6145ce2c785790b6142e604d80a307fe102c8b983bd231e41ac01c8061298516d610f81eb04a9028e05190be81c30d4c18940a3814642e404d83bd231e4f6c8c6915d2716038447080f125c216d48bb86e1a0de0104a1180170dc2466c10680cc8dc310dc2f683868b6b45749c593631262238c4a394ab29964f4c8b883710b6a179c32786fd04b608348d145b5a2f2083412d82530dfa1c4410f864f22f616d437053d381e241e2070d19f077a46349c593631262238c43194ab00c6532c8b8837101c2039c10f822304b24f4c37e85e70c9d038607080e7013e087c111907104b21c44839518b855e0acc17687dd231550ee030944ea7b710248cc53d3a2f245ec106871104a9461e951803521c945662188437276a08348c3511386ea01840b694728147028c85f4ba5a5921f0a051c09b2172144c20a8047077a463c051915922aa018c30983a726c624c4a65915b270244445d280f120c6083422f93b4974b4f7c8aa40a3813642e42898415008e463ca55911301464614049801700da44642708bc501e250ec8374893813e0382051c0470136024c00b806d0145111e2bd880e81470ef48c780a301e2166422394d527161384472890b0a51111e88b84472716178c38293d28b330dc4244c59702cd028e1b88061070a0ef48c788932716238c9b1886311fe24c405194cf0911111e82f93db2235028e2cc80e101ce028c04f821f04b21bf432784870bc6111c47c884f06ca14645d2489386e20ef488b94d311265356a1d906a9127463c04f889317894f7630086c49127018409780e110be218c47d889309124f740d954d38a322f12889d16b013642e42898415008e024c036801729560ef48c7916722264e2c270936312622f14078906727b645b4a65c5e30e0a193a9efc4e1178942e68ae809b07e601c41de918f27be42dc85886150bce508c82a92a325c224cc32787032172531e31692f0a7bf026c1f9807107fa463c030917127be46448ba942320da52ce078944ea7bf026c03883bd231e52cc9ef942f00e2508c030816d2996446487494c720dd532e0308615299603c482f94d18282416aa65d4bd0bce0dc4a6554bd871a52f2a67c6fd04b2533610f80e6a7bf01c4a17807128460184a6286150bce5334078809320b60dc4008838d027a234c97082af0df224cc9ef81b2a99b179ca11944f06e2416c1c694cb91a64b8442f893327be039aa62d4c520dd513e04f944f254552ce04d83f300e20ff41de918f22ee52cc038942320d203c4038942320d2027c30a80610126004409e82af01c2217c4318931112606cc10f822322f60dc412c86fd0e22193c2f19178a98b00e4a61c0f1013e10e4a6194c4a98f00f404f8439298d5326106916ca98f0dd40808833298b234c1c454b3a85e52cc88a54c390be0382a60d115297f050487254bda546416aa5dc577099d51f62049172a3134624265814121cd45f688a917f28fa45f2a5cc3fd231952de218843701a208348c95473813e00e4a3954b5a22e445482f8063013e10e4a49d49301c552ce872814122e919668b590670cb245929f4c12102254a8e01c92a2a17b1f143ed90bd05664fa2a58c2ff05b952be02394ad8bf60e7aa55c6150c424612a54c2670549529e31287db0cd9529602394a380e20252a50c03d279d50f631287d52879) (q (ReplayFast.packedGroup 6 0x4bb62fe819aa347066c0cc85c3001a06f28cbc07b2611253e1ff894ea32b17eca0551938c4206ba8c6c10b04e5462e0868124a3130d64416517d88f245f28c3c58d1059461603b946ea3071824200892a871301d41c448af917222bc14051818b9e50da8bfc04b033945f69ef838aa22f013c88b51778bea11aa8bac3130e6f1cdc1394f138c12014c78942a1809e181c150819e815302a499c5173918e0d828b7c5c503d20c4a8b6c67f03d145ae016805928a1459e14c819ea2cb112c2b351598b5e0dc40b35155844611928a9c3ed1255447614b8124a0ef183c3819076a23717ec201892b809a24aa88bc5fd222b0a5c0cf511380f62232876c5f5071542f631390bca1d3186487450eb8e3e100c33550e9805a03d49bc50e788521a0a872c6270cd5438e13382d68c37186c02d80f3044602449c181aea1b31c7c12d50bf8fca103433750bd87ee0ab285dd0b928ba170c0cf819d050a07ec1148313058206e285cc2050522066285ac635037942ce0fd8312a16313642d7853ea0ef51841d3507587164b44329506f8c0e067a836c267069e0b5a835c5c3260d41a60228098a0cf0cc495d50638bfa067246ec8dd045e063282fc045270125ae4b58822a0b717d49b092d928b13c4e46d81bd033e21fc0ce4ef58c12067a773c30904313b46207809a92f71c7c335495d8c1206724a3c20703390ede03883b691c701140cc486380e22232370c0450125195e1fc8094897f08d407644b5846a0292235c03f28b1119630a81c7035d0e96232855708d50e2611e895c837f0d4416b40e58c2624c49b183a6814712fc25a400780ce512a001d0bf014601bc04d83bd231e195c1ff8629081606f410f9423000603c4a40809320d641a44bd802b0c3250e447088e325c2251c1c4945908f251fa001c0a30cae01bca118629037a087c04d840b07fe104c1de918f0dc2018c0038ef501ca000c836809f087200e4a49400380de18a40de821f284603940318ee7293a417c76883a511c2238c970886301c60504001905b279e41d483387e1053606fc1b682ee9dcf018c04f803901c652d443184e111c60e92072c0631dce0394a1483a49deb001c37080630146195c03794230c5206f410f809b08260ef478980631dea238c43180e3013e533a003c6e100c6463c051865700de508c31481bd043e026c2058413077a0b4483193eb000e41b48cb809f0c3a50b2003c06320de001c9f788630072238c9f69076a0df018c834917f013e50ac9f650638146195c037862905a24fc43708063284606f410f809b08260ef48318f13a32a3c4c8365063978a137c8b74f13a872027ca1546e18dc2195a773d17509c2445232bc0a300de026c1de918f20c6018c8b888df2846195c8ce906f0c3a03c41d388e310c63c4c88c84e91789195e051806f2846463c9e9809b077a463c83180630c260e9c47180a322e22384431806f1e2642c420483a12846195c46f942f178a269c2748ee7289e41da858c06f074210540238092a15f0d1c1b948fb807210e447d50a98b3e22f448c48fb890e23f447d92e126c6522283cc267054541ce31981bca0c7026ca5c80a300de026c831809297a314645e840e784de4e4a072d11520d2017ca3a400781ce001c072479789c61e5a838c9330c9d418e02392ed08293c4e16394cd03713bd60319439074a138488e497b80de258ca119072814f19fc05381e891274b44327470d8a4a1c3242fc76f0999028e05191628e1b146474846598c4617dc38686688c8717dc33440a3a17e026c1de918f0c86104c1ff840b014645548ab915300c6464c88884e1074a238447192e110c64f2c83180412846005c06780cd086208341c385ed22b5028e04d86430826028c8cc809b08161f141de918f0dc24e2c47188ff10be03c444986590086024c00b897b0dfa1c6c2928483086210dc067907092f74e2c47092e10f8a25ec06780cd086208342be838708c217b42b2941d22d925ee768907920cd19663e286212716238497088e9113203c478988e311fe25ec37e871b0cb2120c21b90eb0282446a4bdc6212716238497088e9113203c4789897b21b205048718ef520f30dc478ac2ed25420bba4bdc0f127162384970897a9e270184036948d27020044015813d279e0abc83a81b30bf2088ca68907291273c4c834948d222a4594a0e94be90bf0184370918f01360ef49c588e310c6104c449885f0a4a45cc21894cf11cb0104a118017019d217e030948d2985196623b865921d91b8604d83ff2319190e051885f22ba018c8c7809b077a4e2c47088e325c2218c4728643232210248bb93cb0dc1196601e83888c870ef48c7938b11d2226431080630f8a19641b882ed055e4bfc0d98643043e094c9ed8f15041a460482a8437234541564708f17a5c20e1a78ac0632716238c43190789dcf4b84031837721ca41a4080809f230e20da32cc3bd27162384970806322d2102432c91650bce0e1c218843729924ed2472c09b231e0e843e28513082a011c9c088e51e2e4464270916b178a03c40a0906f283a43a2472c7c50f9a45c41b882ef22420504876829b2349217e8ae918f0136028c42f88e51dce46141fe91909dcf3b9c3e283bd21520ff478a911722ce0dc48c590af21ce507482a906aa15f18541ba806102da040401e911320d645649ae88d311ae) (ReplayFast.packedGroup 6 0x852af3c6e50dd2177a8bec47f22f957961df80e491f70efc47d49698fee25a2af0c5812bc1224e1f28892ab530f24ad4557f8c2a55faaa5c31d2a9541de1e49076a9bb0d14a6e54798c1e51e2ad6c5e52b5956ae2f995aaab0f0174ac355278b02549aaacc5fb2ab151f6190947ca1d717ec875515580b6455282dc03f20b5578e01e94588ceb1fec33a44a586f6129245dc37b117509960b8826483b705bc0ed483d82de20f2213c379084d227e1bc889e915b0de44565553864a554aa28c34328a1570619995c0ab7f0ca4adf542180e25082876c03f21d9464e0349192a32b189c8ca53b787b64fda42bc37f276d019e03388568343180c0d055b5851e56d24aec05312b95436197950ca95f102ca57495b80fa256a9d2c0532749518e1a6934128c620b2af0c7fd22c9577e2b584750b4153aea7581f0aaa715ccaa955dd8ade0c84292859f25ba54faa55c3290aea21e4949815529562492a28c58928a1576e3ce87a72aa157662c4833f0f06543c1b255d78b1a0d4c41655d58af2123c2d855d386320d72addc5732b7557462c3859eab9f1dbc26855cd8b0a572e2b7859eab931bac06b55c78a32168aae2c59f2b874ccc41051898b2a4622ae0c769102156fe2ba8156ab7b1b0c99f55bb817e055aadcc3570dd620aaa06c79f281956de1ac859501ae20b4373940ca92f0d64a4b4211808a53e20d0c04b0422068222dc44f08b6159a9cbd3e728b10aee019939685730aec17b82b88dbf19cc36f55b582161cda232c05b08c9224e2f393f70f9a224aa10c3f9284156ce9709176a8f3178ca3c48638816218aad8c6250fb219b298cc06d263156be33b862d0de156b630887c70ca956ae13d818cab5301a483b55a7a5c2566aad2c00d260d568e1c8841ea6fb4df40d755a188aa1b12acfc5f5007e567a49dc06912754e3600e938cab3f0e2c96c9360ab3b1b1406586c6ab37179c1c5556987da55a2accc3ed2b314bbe977880aab331154988559180965642acbc04f29f1565602994f8ab27255c3aa55758e2255d2a21c841288555d6317823327fd1c6e38d86292ae9564630182110339563e3129406ab1b1c6c2fb86c8ab171c6c2fb90e4ab1318ac37a54f9841253e28b3c60722cd561e1e283a6a17f1c7c85f558583860242ac1c079058e06e2ac0d167033e0a5c268557f8bc6071c329557d8aea0ca440550b580fa42d2abdc575101555e61118b6eaaef22044bb880aa1d30f2c87455758bee19aaab9c7a10a0d55863008047080a55829fec67727f955c65d480c516b14bde97b86c6aadf0144367556d80ba0ea2ab5c677270955a63009560aacf18443e58654aacb064410955638c021004ab0c455073d557e3b38812aabb272c05e89849a4b088c692555b8b9a1b32aacc4070fca19b29b4d369071532c65ac80bf1961555e389849691ab0e2c46a8090aaab02fc4c549118afe0ccc4884f138c6a01f47895553818a055aaa8c6a70d66177aaa7c38306fe1422aa6c6010bfe1332aa5c56d29a955262c987a90276142aaa3c3612a8b22dc46455439006550633e8566aa7f15bca3e553d824654ee3b784d2aa7304cc09c8028917b161c3fb856f117954de2538510aa6b129c29684ceaa67078c122553186fa0e04230552f8d621a942ef47618ec21dcc2ef552d8b0e50ec999859eaa57022407f5529883e105c31392f0aa4f1adc23455258ade547aa1dc3432875548e2b7951f25ba167aa90c56f2a3e21ae96e85a085eb168c07d886b124507e62b0855d0a1507d60fc82f503e9547e19280bd02ad547624d83a4aa3748a481b83c5247d466e33c842ea2b73fa48cd81c722b554661ab8ba58f42091e2c8882c8487091c1848242922715ac5d28912aa2f1baca8955158b1a544e1ab882eaa230d7ca87d28d104154362bd92e2aa1718cc0dd55098ada2342a83c1d5125d54162578112aa070cbc971550180ea06e2a7fc64923e153f6459827ea9f716449a054f98c060672a55c115295553de2b8880aa9eb258449254f380f206e2a78c603033553be3d1882ca9db1fdc3fa8e42a9d70bec13f54e98db2207aa1dc5872875539e2b88912a9cb1da44094e47836a391aa71c6b50d52177aa5ec5892979538619f8820a9bf502c27754c38af60cd42c6835325c620b441786ad2985520619a9480a9bb1b6441154db84ce0a9aa67c767299d53662ae8466a9af21a440454d586be4a6c40554d38ac2119aa67c335118715ec409443f918610faa66c6490fa14b2e19192cb101152062bd9480a99318141cf54c58c5e06eaa61c62b267953064bc8822a97f12ac08951af838646ba4b2c84f12c952f63c18820a973180c0cf54b78c921c2aa5ac3290aea1a1440554b3894e1422a55c741054d52760d282b4a9271e146da548b860e0a9aa44c1150551520635c92e2974b25d447b859a915718ac5d2489d84be069444e88ab044951fe31883b2a8fb04740aa52cba5960a02a3ac4a7099951861848214a8bb02cc0ac5437822a133a9f2d3e50c5650da259c4b30acd51463ca8820a89f04bc15b544b868650ee3c28820a85b097c45c541da83a1102a15d2c70c4619aaa14d3cb028d507647a887ca817241c4bf53ef8ef62082461c8c312e94fae303819aa7c710bc2b353db92e64f4e47a8444a79721e4438538384260784362518b809e462a97fc04f0331)))) (q (q (ReplayFast.packedGroup 6 0x314619896a713ce0cc47a394bf062604849c749e58aea0ca4198942f0136508c04982ab042e011c3a08685101a25d494396490afa54d462889e3825e44b20c4cc19066207ac13a815b2d4e5c8c7a3831303be278c015812303112786b4695be83571c4c20b4189824e27944f081ab010243148b190fb01b64db40c441ab9fc650a47f78fbf0312045c0d580db26d55c964bb880c93c7278c4f380292a72042462882ab0f12147c3a094f4ae4715d4194833127025234a17809b0022011c10b82ab027a1a143a0880d0a5a129c4ba92f5250e5922b53c57506520c3410a96a704255c661988191050a0a5c04997192dd652fe4f38f47062652fc9c7571982b65c62b90c20306255c667a3831304025c4eb69900ca1875c3c0a4833106e5415e7df905701ea430ab88cfbf1f5e03c480156a78d0a5a9ab6cc62510613fee0448fed9fda3fea0a4c14906e25c3a0a4d6d904ce052462397132db95c36319807503795b660a4963d2dba311ab62c66926de189441556a98c4a1eeab4dc4110cdd2c7e36896c4945356fc1b380f682935c3c1288e7b2e32099c16a82d3024e04dc098813b2db228a4b6e833104ce5a840f589e713c62ffc6288c5d0a3e5aa4a55843112fa21c45828c610ffe5874189969b03264e3c08a82a500a2052426292350116567c8cc4b05868a52f2514c26705a65b6416a877b06625a84b86969f2e422c7c3d38b0514512c7e95e80891d952c1658f8b05068a1624b88572193ce278c3d35719ae3234c2a14c32928524a72b54c3292c924b14b54571f85160c4ab8ec8b510ed4e6e9ff939aae3714b49075719988e373cb8bc1a523715b66198806d2db2024ab8ad2872b7d5c4e198931b2db30644b6c5711904252ac4be570fadee381aa34c06b28d15c3613387a305a94b5631c92d4ae1701b409e5709ad824cacb2a9496ae0f0cc4806806f2acb5594049570580f2258ab81c34906e55c063148240adff01b40358162a8cb01b4a325565a8465592b7ed6b12d8f5b1c80d56fb86960dcab7cc3bd0ca95bde1ad8166adeb02240d296f3a01a58f48d856f181365baab77c089188d5bb62c494dcadd7022480656e986aa4a7aaf4c6b52bd15b9e3d4813b05ad5b962b8843b1015526e41a949aadc700340dc56e18136406ab6fd50b25d606e403c850c9fdb3fb40e2904aadbb022480d55f784ce5a7c43f88012bed5b6e94e89252cd30454b3456d980860a8a444c8890ea95ac6b588de4adaf0c3415556d5863a2022b69d08b01de4312b68d45b02a15b3e3c294e8abef099c43f834f100657da353c6a721cd5b3631587c2ad970cc4afa82a2ad9303bc80d56c7ac7a46e2997c6ef265d56de06b86e32b6d394623c8e50ad8b1dec41856c3a5564cf2b60c3570dde09043199624ad7f0d5c2ca92ab0bbe59e43778248ad7b516cadd56bb8166086ab5cc359125b1654a62892d2c494a1605f9284ad6f0c2410d56b58d6e4cfab59c31b2b755ac662f81a51a8d5abeadd8e5cad5b15542b08468ad5705e4b3955b9849a07741ab86eb2b7259943198670ad53316ca7b8c3aad4f02ccb52c80b258a56fab51d29310f215d4adf880b01661a1483354d98aa65362b50c80303c20c4ab4fc33103261db4152569d8da21c92426c84d01f95a6e1988313054606449c75699abfe31d2b4bd5ff19355a560e98214ad2709a494f56918aea0ca4b468154acf303acb3c568fa91a058ab46d2c512495a2e451887cad130364a4b5687ab76370a694d5bb1a515a1603c81bcad0703b4a4b564f8cc6064cb2756818afa58cab3fc391074924b60e0892d00ea525aa13c5c3284d59f6097814aabf71dbcafd5631883658c420e567b861a0c0c152567981d200a2b3bc26b0e7d510ea2194a0aceb0a94153804f0339283e19d8362941b283450785de90eb21d4466567384d200a2b38c6ed0dde0d5c3ff966cacdf1db43f4566d86624a7c95e826b0bbd59ae2be83912c021332abbc3270aea55dcaff56698e820aaab0ec7b32c39213642688ccaccf012c1555665848259541225663885210ac0f4566183c60922b2fc04d083d597612e830d056a068c124565b8096418ab2cc0770835595e03a9402acab01d446d565384d60c4ab28c1a51bc5593e1cb87770c1559362e385c30f7d592e18992bd03c2177ab24d5bb1875591e0448c5cac8b4e04a4b50b386620a148595643803e04f2b20c1a5236158fe20f841500e24bc2b1ec06f037158ee0209381012658e60359496ac6f03c484552a783ba0cc49538212ac6b126449c91e6ac670e44230563187261262b17c0ab03d158b68c4958901ad58ae0c88216ac530cc410a9627850a0c4ab12c5951051588e3aa895711e1588637785deac3f57bc405561d8f5a177ab0dc1e121cd57f629d95fcac330cec434560fac1e1c1ab0bc595265d585643c95baac271bb487356118f464622b07c6d101ad5836aff892f90f2581a467c31d29ce24bc4bb82f9119d582e1a88312ac13049c0a65607918e0d92b02c3550491251e0258946ac0757bc49256018ac21182a7bc69329ed57fe2ba951eabfb0e4426955fb8a761fc2afcc90d0aea4b14a8f55f78bbe1e9c0db82d4abeb0c3410d55f38516086aaf8c87f04b157be4bb884f06c957b610b821b03ba0962af5c08902991e9e3ce87a70bbd06fe13381beabd30cc4126819303ba) (q (ReplayFast.packedGroup 6 0xa9249cc9391ced5e1684696c9ad92431abc1c023002a0332bbfc3330eea20420a4c91102915cbe1ce812325e9599e2be84690ac21352b30ce7708fe389aa44d771008a0a8a9d0c3bd21d94e5e95795d2a2db4234bad901aa113174431596610051421e1d5841c829305240b347c18e8252220a4ce7b0f8205241278e772bf25cba4f0c8672a550e3e0448c5a829347440a482df02cd0a1e1b0928d289505260a48166846f17542e687be829347441b487c1046e0c341438289050a2784b84823f02b603ac0a491f921f6458c8d8912d007605ac2f980650202222cbad80932116011c8b691d708620dd41c788d3016a20ca4f0d1d105ca05244f08c4701124034bad9780846f474484391890f820da41b687ff062616549a08239292e0eec3158237257a57249bf81492112599cb69900d1a524e04a178045055542260a4829905365df49dd891f09b213ec8d890c523ba458c87d91f523ae47ac0308621007617bc1e09396a10f47441b682e506d21f040a4977f1bca5c8c62f974b1d3e3a843c290872cce422a843c29927423ebc844906511be1cd483d87bb038a189484353a1a7425d6c006900b28061cd4b54914eaeff47441b682e506d21f040a489e12efe599cbc0c0bd2115599e9d080492ccd5dfe0a489e10e825a32bb6c52d094e339e1c892f493c3326c6738ce32eb21e1480691fb13c25d6c04d87bd0e825db48454e47826e391abbec5ff0d8d5dee0cb82a8ad4b196cb525779a51e208abbbc0891fbd5dd60bb817504815dce2c88830aee30a8cba9819caedf180c363537f90064dfabb6d16d2ed7129c296857d07221332bb4c137026200a2bb3d53300f208faa1bc34906560dca4f0d30519ca27848b683290afa2494a7a89750a26147c293928719b232dc0aa84a7072250dabb2c57d2e85594e4009652aec7012402582a893c32784672576197de5a3462f5533aec209129d0d3a1019a005c0f195332ec308fcbafc62f11b55d7619994e4a62f15f498b516d817a02fc66240ab815645b2badd4230082005c066575981122fbab88c0891831415eb88905701de03cc842573381b25cd2b20c581267e1aacb61544f824e5a226a4cd290129350e43c951e8f835ccc0a4816706960b9416f83711a861f046a48dcf034a311a3e0cd0917fe02f4044908b201a1f04a114d49ae660d2c6a491b09a870d2c63a8c9b17de350cb20540b8f12513a275d40b09d55d5e2578566aeab21cc0a556e786a25b9a561cac3158a00a28bfd75322fe0a8aa77c35329dd5d4e1518607054d5d461a882d4ae9f01ec09e560b84ce582aba6c17b03a607caba5c08918bd5cce4889732ae935a2c0fb5741867e0d8ab99c1671cf634c4195973306525cbc05e81d52bfe21f445181f102f60a941339740ae8f02240a75745817a07540f857438a5e4a52ba0c7f506525cbc05e81d52bfe21dc43e88a303e205ec152825d11720d046e7573f8b26058ab9ed29b12495cce3ba9732ae7710dc876573981122ffab9bc57d08c15cd62c9813b02c55cceb9787412d1a39eab98c6310f755cbe0a48cceae5b0d041a28de6ae5718cc3dd568dad1a57fab94c34d06e55c9eb4581f0ae4b2204b925723817a3392353c6e30d4d5c862ad8553099d5c662b18559099d5c5605e887d114607d2b87c87d017a075445181f0ae0f165495556d98c465b62b52c6330fd14f2e1b380fea35f4f2c0a751618e5e510a8a7d14f22c246bc803514fad4a071c0e4914e926b250449a56f780d601bc11f56c38ffa462406b85950c565b0a0e5c08903955186a308372ad9f0d04b6756dba01a46c40e19162ad4f0cc41429720ad4b3f8c0e28feead470d24b43c24b06e559262e885d70de1052648881488de718bc37956398b2604e40b155658c5219a2a9ac017037152fe05f8152a6db0ca4add51a98db2485a41ec32925390526b87834b029120ee41e883a9fbf1e540978fde9f7f1644a894e0785a258920a4d6f71c0e05247df8c47049607740449706a24719dcb1450ef81124042861c3c320553efe0a481dd049608fc0758fbf2dd6311a80cc3292d453efe19895648313022480c4149adee052486181891c0e352616f8d43837201e4a80945f216a058c2c9912d23ba47ec2748e6c9a77022c293814c83135bdc0c48e069a5301b4b1c49e586525b6a0c4d0c30292062416f82e51b9e311c04489e5201a1f066a2806d00d6058ca4b85931a9234ec3de87850f81279604481a513ca01b4035912302c604bc2c98e6c92e302ccb8a488ba01a43ec09f912c8313430c0a48e7b05be0b94b8c81891f7e222c6f18089201a15d41948331285e026ca1180930556085c02387410d0a20344b8897510924a1cb4386bb0afa3784a9a86491bb2147c3e9488b83d609d4044888b1a8a43bc044900d0aea0ca4198942f28460aac10b87410d0a20344b8897510924a1c694929d0d76350c32487d3028244b2877c0890662049ca14811505561d0480685750652026ca1180930732085c0088685027a2034253852d12ea4bd49438d28911706944f2914f285e026c04990ef077a00ac02391a90bea063c445930f2bc53efeb8c83312d4d314619485752d4927960d28fee83135c641988bff18ba30640c496a713ca3144007812305561d04b418c610f0a3efca7a814326d705047e64fbf8f0a43847f0814529e9) (ReplayFast.packedGroup 6 0x5f36497947caf97283caa282b8af930cd418957c78936479abdfc57d08d25efc23357c58c061b1236bc6d70c761c22be1c0ad085d5eee1ac87ff257a5eec97157c1803e006407657bf8722126abdec57f065a0d343ff92bd2a065eee35696c2af7315f42b3845109a95ede3428216a85b0d04a16567d8a3e59f2a31c59523121ceca3152d3a5a651f2bdac31302f6097426dc321023a136ca3e4d0986523422bd9c04902491cf639e84af04e55ec619f97a2aef30cfcbbc57af8bb6009c13957ad803e004406757ab8d725ea62bf92e2af4f097c08e827caf4b0c5cba057038d0a1d0440656bd86365af294ed29d124a0454b8157a3a8b651f2bd0c9350d415e7e10c81e10df55e7699387eeae670d2c1758372ad5f0b8c1b9555f8afe557a74dc6b92e1d34c669886d91ced3a3674d8e5d2d5e02fc23c887710fa25e443396ed01f65ccc746489786ee225abccc74d2819549e1be83812f06549a3a6c5810e995d8624c909a82331cd43dd41078232041abaac32f10251d3635e8765101d1d163a2874d0b815d2e31385deae8b1d9c4075735801a03b2b96c3512e695c8e3a09710ae2b097c197811d02a221ec45997149aff1a1434b933f1afd5c56b88874105015c462bf8812ae1f15fca81427784ee07c244bc069112e464ab81c7412e855bf6baa887a9c231cec70856b1846a095ab4cc4ab095209ca055c2390155379e6f38de0823f046408f8842a5ef17fc97b5687823a0a02210c7410fd10e3e1c784212f4528a6a789214884305245148c18871f0e3c2108347065a5a1ab4bc2152cff012ca7ec5fd033d53a6137875b272546be0be8d95a1164ec48b14d478392473a1c7cd471cf610840a4857529fa58449a891890f5a36541c794e92c8e047480d8d292cfd0e3e1c78e9b1d160474a3e851f235d36566ce8d9f1b2a0224324851f2036484c9dc920ea9fb53f473b86f7235239f2b3fd01b285e4402b01c11d285153f60a4960319f553a63a5864924325e8490952cb82923224afc8d9ca58717e433485cf0ef1351e0a491d104a24b0c6d08d4719ca5c8c19088a590b62294943811d02a14b0e8e8825106525e8c6f0887d11464b0c42d8ccea587052463a8a2982fa02f451452b3891a59fa77acce70ac24d4a6f3c88112ee4aca42dc17d2e891086210816683b7216c0ed4de5aa8e4ac23b5c76b0eb65882210c42106de47426f1d4eb21e537862ba947c9bb31dac3f84db78e2a035a26ec3290aea21e494984dc9ab7010c0924d09a6da4b14a7b44ddab7e4b0c4054421988e059c210814906920dcc12584dd1b423794672972304be0c840be811d09b60542514d08d276245c226ec42106920dcc1258da314525e8c12f84dc9937043c13944dd829230640be84dc98335d64a7e44dd86461374aff4a298292356c6f08c9b2d2e1a540be9714884310840b3489d80a63bd2210c4212e965bf2210c149084222746ad8c9b1a125a5c191970e913b108444e921914520694bd1874b2d6128a60a48cfb18ea5a6412f832302fa137608e84db90f622cc13e44218fea22740a48c191ab634242ba96fb04a20dacb88811d28fa50a443b887d10f6049c4bc886710e6053c289979d0e96378c3f5877b1bce525c5d280d91bb228a407e84dd0a3a136c05980bf08da36dc4768dc308424d4a6f3cde11bce5cb4a744c19913a052460c92cb0e96580c0d296b1a3725b1ca8581bb0c521fa4b235603ae7253f608e901b220253aea17804300320492965c14919f6069404496c69c2300441394c19a43222763a0889d2ec222743a081491832356c64d8de52d2e0c8c0be80bd10fa21ec45188b329d5368e12797029833052444e93eb18321d049658da31b423394708825f02fa0c7c19d835d255a09fa6d1c7411b460c8c12f94fd2c06329a6d1c1491b465724b5852cb8e820d241b9824f2d624b2cb928ce4a5971d041a48373049e4b2cb58572582fa45c2a7ec17d29fa57fab58c1491b42367464480bd0d2a5c9260cc89d18325ac40b34c19829230345f78bff18be306412f81d5064e57fc1a087f504755ac644e96fb06d60524bd197992d620c8cbcf8c9b1a125a5cb87c17d2e1d5ac667297232d6205f483e93b122a15e7e3a081492e2e5e7abccc1bb03725e642e6801703d15e8e0a48d8aa9fb53f443d489d913a059abd0c5f90ef1368e6d18d69067e35a4b9ec31d21e35cf41ae48af83a622e2454c0bf2e492276b51874102920d2c1b9825121e2074c44e8c0d17fe317c60c832304be0d043fa811d115d227644e892d01ae1b4445496b1237122a60a4979d02925e7c1a081a5044a22a49498924af3f4b2c67d579584be15d408e947d1d434b4c140489d82925e546d08d471bca3a8474e83212e5a1fdc44e579582925e54bce97172c7a542ca8081b900f2058c2c996ef1cfa3f7c73650f182925e643a0814921e2303462f92cb183143c60a4979f1b425ac408e8f1d21e256d4189579f8e820524bca97172f3b356c49285752f3725d4943947caf3354040dc807902c600642af9174af2f004400c8092af2b33ec68492cb823a097c2ba92ca913b1b6444e57938ed6177ab92c57506525c94adf579184320854bc7c04b20dd5e360108013019d5e2e1c1837d09991d66025804905451d4e05e8ca68b6f1d642db8752ac431bb4b105789863207dabc3c2a7009e))) (q (ReplayFast.packedGroup 6 0xc5c1b0581f8b0a145c2cf581d86420552b9cc075264d47561a291aca3a747541ee83d123a552fe2b994beac270c6cb9c4e8d866a3a320f2c1e52c2556ae01d95aaaa7f0c84a9f488f80d2223a977c56d25dd516e18d945ab0371ea428354c18b0e53042cf580789f2601ab9ac37f02ea5cd2c0cd7592322605e81083d5207d6056292851919b9604e1928156ae730c94b9c548582ea5212649d5531925516ea2d8156b023400c0e191aab01f130cb9b580d89820a9ac05d2c529cd4a46a5595bf061a4a42c04d36d19e1601e03d83b8b00b005c00680ccb00718d42ef4bad8a4614645d6580185a2141a8ddc1c9038646ea0f3c1e70d0547568ea83c523b55ffe3b681930c155e4ebac90212f2640fa7ffd0071ffe0f0c80057fd8ac2155c268557b8666205a4bfd57b12fd570eae185a0a983530448b57fb8b0e53829a3c587067e4d1abfcc5a32fef4d0c1b257f588320df41c985deafe7453c1488f3d1d6a5fc60e38f1aafdf0cfc4b457ed861a099cb325739865232b2134c01104d20484bb84bb38a462eca9f4c4ab27d12ece2928bb2ae13023c0a656d781160532b30c26b2cc12e3e5c796d72e125ce25c7cbb3176e54b45c757eb87ba489abf4c6b92efd5ef64d2846f13415ede1c185db0ba21eec283452198d2148461a57af8636055abacd759245e0f149225793878640b2bacc3d107ba487aba2c31d2e815ce65e1846f176d5cd631a9550ae1311bca968b90addf17e42fe82a4adaf5b5c5d955c5867e52728d6c5872b8930566218c3f2a5a30528afd15f235a070c80256d788de2efab63c39f0026177a9f4c26927d15b162e585d90d99556e2e1955aace70a6426a47598eb2033ab30c76327252f4629285190a4638ca25ec52517a112ce25e84b2ac970cc4b25562790f2055a655cdff2aa632aa8dfc8792aa5464691e924f07a240d28abc30705fe0aaa8a8c07120d13fd6b0e883085230a44b1340e18ffe099c0704ff1a4263fd40e281c91fe13fd67f281c722a13f9e8c88fe7038a07247fa4fe79fce071c8ab5191a32240fc0e191beaca314942918c30ac8f183c32951cf861a0c0c15551a7a34e3ff40e391ceac8717f42fc9399042e085402496d6ac8317f4a5356358ada15ac7005631a57a59cc189557b91ee1682a6bc1a52365527618e94d6a2570d04a4e50f7a256401409f90f6a39b14943e850f3a39a3ff40a290f2a9ff148c045847d07cd21364268364a9d7005cb2154638eb65e4a9d2d3972aa54a3e19f928f297939f61ac8e7ca73715fcba242cd859a058a965c95d29e24ec41d251af8afe4d2c409516d865221e494995bf2af602ccbdb42bd86260af411f506f8bee17fc3f44e778c0e1de2166c2cd062538463ee91ea9bcb1c148f34d9d86b258445d2813c859b0b3473b4939867637921c7d06f033e180c408410b8216059a0bfc00f2e69042e085838f12720d340bf832d06e605248c480d72e660afc6ce96a12b1124b62fe96c482170e3c49c834d02fe0cb41b98c4702921ffc1718ba52312035c95e879f0fba1f6c4968e112b120774b848313047e5ebc6d08e7701d65034085979725e258c4044849b2cc23f2481a81411fad38462e296a11c22067a496c38f02fe0cb449c834d06e646243ed879f0ffe4af45d282e3188e052449681dd042a084cb848313047e5ebc6d0946300221b049ca492d9272035c196834d125a453c69497972e164e6ca4b438f82ce0dc40b3893902fe5ef41c74e8d8d7e1d944084e7d8ffe4af4b204e77821e368639d82729b3b1ffc15f82cb062608e4a4b4d958afe13326bfd28f28a124e649c8e7c9ad315d4be649e193c221f249cc1491272362a6a2c1c7236134c617791d0927324e40b34c0d817e4f2cadd493982fe34c473b95bd065a303449c824b2c6924e66238149069624e41758d690c920dc48f897e92e721b646bf91f692730d2c623893924261924b238d451ad25944b63493992725ce436c92171aff19649b785f9102124e680d809b082224e49044d699a8a0c847464d319cee05fc1968149188e34c40ee834904960e3c7a392bd062635a4b99826d057a46c4338823f258e03a407596492c6a4dbc01491f10196071c1098045201935a61258f4703ba0cb41a48313071e0524b5796352dde53ac8068115013614ecb4c8ce69a630e3c1b88d30994f071481b4c198f6e1432606c32d2abd1d4e2c993cc82ff05240bf8d8a83034faca7893b1274a4bfcb33417f82fe0d6c12d8149188e333c0be80bd1b2905fe0a487531ad205248d78d9f2596368464480bd065e36746bf8c19181a45b4653837102fe0604a7f908b0bee034c22c845f0cd255948f391d70c4e46c48be91dca2db052464480bd181a02248b651af82924b2cbf38da098334cfc06990a48ea705246238753235e052460c97592fd30474a75c371201a53ac87d4c19a35e052460c51af988e05240be91af065e5fa48b1837122e146be623817d02920e3c05e8ca786e236523a9c25b194e1d4c8d757e9a7d653c4408438f871e311ab57c3472d5d5f9e197955eafcb4314bf1c22323615f8617491d0afbf0c5c1404d318dee34c48fb57dd82b60922bedc4371c395f663cd84ad0a0d5f5e3cd87a529c54dc63189370afab149c0a757d383aa0c7c43657d186462032be7c5cf27ad07ce450886d04f207caadec3352b79) (q (ReplayFast.packedGroup 6 0x1f6c3ec920f240248640fe862523a216dc90485bb882225ea2dbc5f10b6e13644a7920309c244cc16891b90b7623849708387279e578c21b803f22024854acb91708b77253c9c592028b6f17c41db92030b6e0e1c46993630a2a46e4168806f226650bc0a091008b6f10c421b8439242a51cc84645158c424e22249c7db24021f649078625077a3a72105d22d0782490a086c7d90fb6483c08685fb0fb614520fed461021906a601f818e821b04342fb866503524e6c61941a98fb617f48b887d50fb617f42fd810d0352060c0be810d092617ec2fb86650bc21f6c3ea87c52432480490a91d128b2235c46c894112ae1d442dd86a3086e482486c8e8d175906a62f087c5243248048b8803f0b6e2104a2c410d921617ec2fb85fd0bc21f6c6fa87d90faa1f6c33285fd0bee17ec249890b1d2637c418e85e10ef606a40869201243248548b8833f06ea1d1c349868702d60d7c87688c511a625e441a86d5103d06a6900921522e21a4c34a959e821b043448586250faa1f6c33285fd0bee17ec2f091d12402486490a917106ea1d1c349868702d643b44699363106a082c8dc81a903fa13646dc420bacaa257ca8590c7240608cca1c921683fb070c310901b129e480a086c90b0fb21f543ed86650bfa19842fb85fb09263a4c6f885cb0b921dec3d487a306a24ac455291d1243248547ab91710d261a5413d8e23197e4404b6e857d08d2133402481fd041609642ad810d2cf20b32552c77b0faa1f6c2f086650bfa17dc2fd890b0fb2124c7498df10f521e8c958831d067e4da45528aa706be480490c921522e223143a386930d0e25e4876881f11a61b5441a53698fb21f543ed86650bfa17dc2fd849312163a4c6f8877b18ad4ac66bc8c571ae137c66b19219242a45c4349827b1be24404b6e857d099a11a408697b29d2709d42f08df5a40248548b886930d2a00fc9b44db99b721ea43d18e349b7336d43d08dbc98af0cfc2c4950f2e89242ea3086650cc2124c6fa87d90bf6242ca9e87d50fb617f42fb86650cc24e6c62b920f24020c741548115256236e450792af107936e67498db90f5238c2958c3c107b6480ca51901a9d273a4c95887a30a3a36e2958c51d1c7d3a4e3bd90ee92ff21e441e490b8fb21f542fd96dd0cc219944858d750fb617dc907920107a60f041ed92152412480c749901b284236042be846892171f643ea87db0cca17f433085f70bf6124c9cd8c5728c230bc6fa92192dba483c191877b24024854403947522e2060c9e788d9121625fc9588db90f4638fc877c33f0b1254424bfc77b0f8a43bc294858712fe5382958c33b06460d7c46288b5025e4ac2a30c7d90fb617ec33292010c4a483c74ec3c107b6406ca3b92029d2710f480d9209240650848464c578bf6198433287db0faa1f6471e8c65011e315c04d901298af148c28e8e9d30763a4a249c7d90fb6124c907449d8aee1332249c7db0cca17ec24987d50bee127462b9833175b2ed404496e0893b2eb424985fb0cc219943ed87d50fb2518424e547588da5cdc1e997da893b127490750ef9c7e1e84718449d893a1454718851902ca51d224ec4a7099a15dc2be9475093a3874877852324a943be8778bb0adbb15842ab84ccab87156c2d84e1d9c3a2ec42378bbc9c3b11f423b8e1ca8eb042c5e954618cca026a5d6c5f70fb648543ec86250fb61714330983f0faa19942fe85f70bf6124c5d69474a353161cae14c5b8afa13325d6c09b175a145404d86952dba2d625d6c09b18ae316cc218bad0902126c9044badb06a2eb262dd4610496316c37a96dd16da46a45db584382162ebac1fd475092617ec33287db307e026c62b86932dba2ea2c20c47b09022ea2c1fc5f70fb64852c1ec7a912bd51d63ed87d9241d124e0b28492a8c30cb4a304c5b865a0d342a2837304961bd262bc09b0a2b406c1ed9200892718e43ec87d50fb619942fe86610bee17ec2498c5718b6483c90a8695307a145419694610ada092ca8e80b30afa134c26681150ab61584253973708da51d42c285a106524b740ac547597fa0ca40ac887d10961c2436886d92682316228acbe90a2a15f4a3a8becb07b042c5a458378136411262dc7d90faa1f6c33286610bee17ec2498c57185e316c9078515306a314a62bcc57306e30bc62d8523306e30bcc1f8c5b08de60f2c1bd837307f309c61d8523187a309c61d847b307b127492a4c5798ae30bc61398378d26485262bc09b18ae2d1404590450a3a60ec61c4c5798ae48d4c1e869308e2125c9154c5798ae0f6c1e998370d2660f628e8577099a129c62958378136125c81c4c578136411462b808b1695315e3498471092e4942249c7d50bee60cc2fd86610cca1f6c3ec8c33306e124c62b8b4f0136022c8094c57b066147462b983b8aee51d2249d8331866317c2919833188230cc632849308e24812c1bc6650faa17dcc198c330cc231942fd87d902ca317c23d98370afa134c26681150ac2129c2348c57016616142b7983982a64b742ce53e18af24f842d858378a2a315cc1ac57d28e960ce1978810a52b15dc2959294b06315d42cd92db1249511eaa686c51006511a9a2c31d268a5742c17c9612da955ee3b4957aaf334e6c8c486ab2f3160b629285a2b0570cbcb5a582986b61222c13c627076560969a19740b0471af43b88816b043) (ReplayFast.packedGroup 6 0x250ec218f3c925715942ac95950b6e119a2ded84520d20ef41f183e50b7a19142df864b038e24ac97e8f1e92570dfc1d088030aca157c2ac817300a62574304889d242e4c440f5980326e209d4316843128e63c747978f2b22ce505c79689430e5e564a322c7c50c7e19143e392b12b2e3eaa322c55f06fe05cc2ac88030aca18249b88fac8c7f1f1440087ff1eb618fcbb78f648c7f1f143e38f492b2e3d8a2dfc37f0742200c2b2855f0ab205cc7b4895d0c12227490b931103d6600c9b882750c1a18b421885bf0c7e3dfc7c58fa509823e8c397875512a21be49de83b51e1518fe90b860d0c1218fc32893b70dfa5684aca8fa08c7f4c44218895d03d624cc498893f0df218fc320c6730dfe1a8231fc63f1efa565479c463f8abe0dfc0b985591006159430493712b3249f47c493bd076a3c222dfd4731e5619cc37f97a1276d16f683483a11ed22274b2a829909823d3a004d06930860ef47608eb912ba227498880090c8a178c2f2863f0c823b0c76386bb0ede318a004d0691d72485c3168ec50abe0dfc0b985591006159430493711d920ef49888431113a09d44ae81eb30863b04c2685bd0b7e002475e83df0e063afc2608ec70f8e1d544aa89410d42612a004d84d0b7e41a475c92170c5a3b142af837f02e6156440185650c124dc476498031d660ef4306889d04ea2574c218ec106220c143ff95991256612410c893d128624fca3086f912ae24cc004864d0eaa3adc14c8ec680130024a2b86510f0a27c2c26c17320d23ae430498031d6605b490b862d1d8a157c1bf8559100615949b88ec90c1a0ef402998431d82613475e959930923b0c4a0867311de1cbc76391671d6d61360b692170c1a227413a83df1d7e130476387c70e5e1d544a888350ce6612e76195951d69612690b862d1d8a4c44218895d03d61824c218ec106220c14acc892b04323b0ca309416a0d30dfc40183110aca20042af830b0ab20c3c0b9984507ba6124c0193710bbe18b4834807b00ee01c475882dd04923ab47598ec91d8a0acc1118d04a0d361141ee83bd20d23b2ac24d84507aa0f641ee83bd20d6454475e506b8c0e180c2e185e706ea0c2c18782ad20d6015c03d807d00e23ac47598ebf1d863b1c75686152b0a3b143398223308e3b24bed82d32825611e0b6872f0566170444c81b2b08b3e6cc21c1730bfa5392ac2c8030ffe18b4ac2983f8e2e1bc2a09c8010ffe18c4a09583b8066429ac01c80310020dfcc0158358d1a0014493580d89866032ad0c8030ffa3cfcad08f38afb720043ff87dd2edd5e3e1e194a0ab2f20043fe9596aedf18c427b87b8ae971f349ac529fa42e4a7c2f28f42adc3179cb704f759ee61f1c7ba529f9e720f8c94f8652adc30f74a00518380a60c441829182acab178c2f28f9f1f0256647b955e390021ff414c87e31ced567e7a2872f1e85565e14c8e76ab0b200c188830b0ffe18b48c2823f0df5460e8c19563043154f640087ff0f721eec26c82af259d038e02d80ef01c5543e3c18faca59f4b3c28a54e5900620041bf974aa3cb012c10391e4a8431c74a1054a3805a00bc76752b18f8e4ac42608f54a8eb10f41c554739e463c7c79095991e51508640187fd2841518640187fd0dfa1bfc761942184125dbaa09c4f70f854ede2f186ff0ca14e267c383d11d7d29fe7bb8a759ed20f147654a6f94fe29bc3c18a74a6fb4df475f8f6d078a3d6a9bed37d1d720f3c7ac537d87820f6c75d536992ae22529a2c4f9232d4ac63e58f4ea53f1c0c79b92198c5a3d0290bc803100205cc1be86090bbd46862f58437070d45ae7b78f5d078a3b02875c5e70bca3d8a86cc60525293fd61728da29d3b3a745ee869d17793a7634b869517813a4e30a86549beb15f4a0984d49be30a5c9d84db98c2a4df25d6c33f0ada4d12552c6d912d125ee35d872692170c9c34a92ee91d30cb426e48d9869e3fd2431c3330af6539242ec34d1059214e01d85f3031d210614c978e8b6b0cc494f96a10de9124e24985b520651406280947e8fb31f64420924907964952420c3cf07c2490a3ecd045207a0f1c819420b8416490c91283d3249116d691283db2491124e2499045078a48d2249c3c1079e40a2105c20b246a0efc92a420b87420f1c105428b83fa1f6c31287d9241e0a2c2da84932036218c90183c7241216ec8e84493877a0f3c9019445092516d63ed828b0b6a406c40fc40b013516d63ec87db241e16d424940e3813e088c07145b585161f6c2da920307e251122dac7db05a246e414587db0c4a16d48d088528b6b16d4474938a8b6b017442e815b218e4744875920901e616d4846881f059e45c240fc0312b0916de103895c8b6b03cc016916b013e070c8b8895d2b2a07ac90a843b018d0a2e3ed91d10fb61f6490785b720360a2c249c14322650b3e103965a85171f6c14592010fb2483c3ea92190b6e406c9db88d326c6124c16783bb082d0b3ea22920305a24e2c8dc428b83fa189438f866b0fb648043ec920f0faa48642db901b276e234c9b1849303fa1f141fb9203051614548dc814305a244ca145d01b00ba1c7c9db88d912ae234c37c85f11eae189426c84e122660b448dc86210b6a45c440f804f033e067413a829d051607ec3aa83130e5a0b3c1ac87c2903f406c351c145220116d60e1905b0b6a06ba2dbc4930faa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3e02289288efb018c9ab45f1a6c61be41bb816d27e614543c78795106a31ac3468c42870f3da400287df06ee002440188010ffa1ffc0b98387007a17c42f68c370bfa2c2421b8c271882276c4ec8c430716177c469860d0cbe188c312865d187e30f438086871f4a1df441a4c37870e04542ac8563186e181c26a4c378be217b41c3803d000a1f7c1bb8009100620043fe87ff02e630dc7838f7b086e31044ed89d918860e2c61e86870bbe234c380860d0df23e5441a93850c563c9c7cc878d27e53c1e61b85f1000a1f7c58484370e0a30f261bc5f10d0a0e1c01e800500121bf47cd8c37128e1caa61bc5ed0c26194c49992e1214e254c76e45f1870e04542f897188fdb225c7d045f1870e045400287df001215642b184d50c0e17c40048c370fda3c1a618cf0b186214e46164f0b8a7614dc62e4f07989614ec6144c378a5a30a23f6c7ed188a1ffc3c18c4e8fdb181c40187fd0fda1b341048f450ffe50f479e47ed8ffe3e4ca1e927c8be3200c3fe861327561bf43628fa0870f00143ef8b09070e10e461b438796123c0415085630ab2133400287df00121fb42f88f07086e0e1c97089331f36184c38293489e0f3d5c4c082970c064bfc77082071e7d3ac67cf95911dc517c62f385f11f2d1fb60278eb10bfa1fb4ac88f05928e3cfa758c5fd0012200c40087ff02e610dc61389db188614ec29685df187e30e4312950e9643081c9da4b09800a3e124a9c03928e9225eac88ee48fdb3b84a7c8ed4857710dc21c8eff2b223b3a002c0050a263c2c00285130ab2158c26640059eae001415d8fac8ea320043ff863305921eea15dcf912bc615642b182bb09a9178647092e116410aee3ee8897001220043ff8981052e4bfc2f085c30c060bac3dc82c909b23b4415d8f5d1d823e4c79380330a2a238479e92e1040e0e2c21e8ede85773b2c79881c72a79019e7978652800b225c1d08f570fda0014783841a800b1fb47ab80050dfa187444b83770012578c2078f6905763b0476385e70f8e193c499893125c24d8cbc780671d5e3ac43a88980857700147b488971f36187400485e70576254a3f6cf57000a3e443f68f6892a71bf40048b090c9d1fb63f688970dfa3cec78295e30c3a0ddc2ac85630ea2260426a47518bce00242e1860326561d447638f9f1e5a5004968957e8ea3179c39787c70c9e24cc97089532dc251641c38751306a3b0a79dcf9b001218742f38b090c9e24cc49892e126c6019cb70809b1d613c1e2ac8563013a1332379c8030ffe08cc3794f05808a103c9af4005800a225c7cd8f911f4e3da45848f471e0a3e843ff92c70bce002478389471dca10f4acd88d325c24d8c499806727523c3c79d8f432e0a3cc27a1c1c727023b2a79dc8031002005402293851e5f3b2c786c1c71e613c1e0158039033a081c7724b0996122512782d4211e8d00163f680050dfe2aa65548f46800b00142e187ed1f222c2430e889700122514875864f12663d5c970898116433eac7b4978f1e01260602791148fdb225c7cd40058fda00144c08b09abc63d5a4c0c1731002200c2ef8015033e225c7cd87ff00120ddc30e8897128a43ac4c0827516120a5c7d094211df23cd48b08f4293031bfc4c08b230a6a2ab2584cf33155350847d04005912e180c0028fa10dfe3e6a002c8970c0e251430185e10c3a00240028f930c9e24c49b1806728723c240ad8eee800b225c30389450bc218741bb80090ce600147ae8f630c9e1cbc4998931124e4d8c0b6806728723c7c7828eed26565a141188f32800b225c3f68607128a0024002852f0a5a38ea4a2cf9b0dbf1f1c7d540058c0e17843f6889700123e6c339861d06ee1ffc327893126c625140339439000a20d43978f0d1de201cc554878b1c7e1b7c633840f043e3b1c0de81c71e592aa6718956d081e3b1a002c61d0c9e24cc970800516422aa4acd853d086212623f6c61d0ef6225c1d083770012157c2b18f871eb6141c2f38b090c06181c7c48f8d0dfe19cc39787c70c9e24cc498892726c605b459080671e4a1fb49958f069613179c004880310021ffc0b985df13023e24a108f3a93031bfc339898116522c243c1878b2935225e44b840d1e5715642b184cd1e170a84b8c4a7f9ed24fdc7d548979e8e1c7c44b849692ab38bc36c8e2880130ef44aa800926223caa44bc7df0aca1564a1082cf08d11f7e2b2855908c65644230400992aa002453f87df112e445c150895500120ef490b84c30c4a3cbc22b8f0b0fd619ba797cf6f1d763dac1f08f6c8fbf225c2fe83bd0fbe19bc33686231e165644b2d82071e5e446c3934f6f9ede3af41e38ebe9edf0f2c1e78f789e5f2554795c00914fd3c2e2b285591e162574231871908d11f7e44b8955001215642b18f2b113a1f7c9be4f2b860a156418785630ede13443f282a69e170c442b283050ab21aec233871f0431225e785895500120c14187916b1d823dbc44e83cf07964e247bd88970982130c8ac82a69e1700244aa8f0b1e563cbc75d83cd0b5e3afa797c3d107ca16bc7b64f2b801225547858305061e3cbc75d83cd07863afc7958eb89e5f00244aa8f0b060a0c3c1ee83d107ca3d647b68f2b913a225c26084c302ce0dc41534f0ba6ee3af41e88f6a93e324ac9884955877a026a44bd18312b916f60b6889680130ef42de91510011) (ReplayFast.packedGroup 6 0xe62f6984306fe0014052846d0fbe0024401880102e6015c01e8f5f1f2600cc21c8ee1009600e47ce862d0bbe181c7cf80631e52071c02d8f3f23ca081c777819901e6024442a92e1070d018e01e85ed00723e7403e89631e7d00e601e8f5f0bda610c7c98005014a11b400481730da21c0c30780631e52600c3038f9f11263e2401c82bb0e4a30bc2968858807300f47af80a50bda610c7c987030c1e00140b980631e52600c3038f9f11263e2403e895f0c6a42d402b84391dc2012c004820703324bc413a84f909ee49f483687c7052e00e2031c03d014a015c7af84391dc217b4c218f93000a00cc23687df0012071c30d8eef23ca3cfa01ec057014a11b43ef9591186e00f4052846d0fbe018a02bc0a508da1f7c02b8f5f00c730dc79a40578bda610c052846d0fbe225c002803300fe17b4c2180a508da121c20f87df00121ffc2f3935d11a64b8437c893300c6310c3278057126a1bf4b23464f8bce018c2f680050012193c794861500b63a4ca2b82af0f0a504c93e464f8bce018c2f6800902e6600c3038f9f2b5a49f4bed8f5080c717b400280a508da1f7c00482bb038e30dc7a88f2900c65f6c03e89631f3e49f47ce86110f8e1c0c32744878bda610c00280a508da1f7c0048c27057630dc7c981c725fa3ca215dc5ed308600140b98f3d1e7e071c30198031e35001600282bb30863dda15dc5ed014a11b43ef84870de63b0c61b8eb4807300e415d46f38de63caa49ac37f014a11b43ef8803100205cc3018c372432177a379c071008a1bca44bcf93186e3cf2243c7ed090d1bce1fe8098890f121c1bf80a50012200c40081731d823b1475c85e30c5a10dc2ef86071d8e1bcc44b94cb1e2e24ca44bcec10c2a18447598ec900fa258ca018f328de71f1c3e68ec91d7e5f6c75b4487814a002433987010fda3b0475c85e30c1e10dc75a86f31d564a8c46988d725c2250447f89330d3e532c2438ead112e3acc11890b4912f3ae41ba816d106a3adc3a180631d8d121e38084868de7029475c84370da211b43ef800906220c2c4a391e50b86181c7568ec70de6385c75f889725e201f475982491a49225e27b85351d921f1c72547ed80e21b82379c8972341195ea3c89350c8102962f698451f0a02940028f770cae3b2a052c5ed014a3e1455485e30de61fb47d348fb838e23ea3f6c8030ffe18b437d86f108ca087c37e87ed2fe2002478d88fb80b636e2379c0a51f0a3ccc7a9846590061ffc316983e814b3e140528f331f0a2aa458480a511f63b2c23292e11552178c0048f490066254cacd896f1dad119630786ff0bc600240b989330c9e55fc78e98030c0e3d543e692fd07ea3d3a052cb0911f6183c55486ff0bc60024379893312624b8437c8f4700c61fb40528eb91d8e254ca508eab08ca3aba052c06325c22aa42f18009014a455478f8f2d12a652847698ef708cb081c6f840a595524b84031800914fe178c79680a5043e1192031c2a100c502967b18ef112a601dc0528ee294ff4b843a08a7e8de72aa42f180090c9e1f14acb837f1552002440185650abe15640b986df16421f347d693712fb61d44792957f0de618fa590cec71f5255fc3a88f2c8dbf1f14acb86de961323ec3078aa90dfe178c00280091eb23cdc75d8f4b16124b84499957f0c9e3c843e287512b2e3dd2584c00912a63b6c103884127623dcc14b94a11df925be218820701a523ee00286571eed225e97087cd126651e232bc04500e2195a3f6c55f0ac618d44af807d25be0b2498392f107ea142a379cebf07ea41aa2f6c0051eed178697e95848b734f3c968974a870f528477f82971ea1018eaf197188073179ca50944325c216e483840059612200c3ff8039000a188c37887151e8d00167b480630872225c0028f6900c610dc79f40059ed2018c21b8439000a1f7c0048c371f263b84103894723ca4ec43038eef1ea20a5c2f0877c80c700e47b480050fbe018c1c38f3d00ae3e4c3798f270bda00243ff92c72716251c4708edf25c2254a1c3c00500c61f7c7248063000a1f7c02b87051f41019e401831106161ffc37886f70c5e08fa031c0391ed200143ef800900c61fb4ac88c371dbe019c76683891e360e1c0e3878f1d691fb603180391ed20e1c00287df0012200c3ff872b11f63e6c03387ed23ca3b4c0e3878f1d551fb67748ecd038e2c8475640678bce41543be40638dfa00143f6872b1f361ffc401803911f63da403192a325c224cc03348fb846618bc37d40679ed2179c30980091de61e3c03347ed800a1f7c61b8f4680c7018c07888fa80733e9c0028f690fbe1fb401c8f0700ae3e4c3818e49000a1f7c7b483a10fda00e40048f0700ae3e4c3818e29083210e47708b211e7d015e40187fd2f8900e600287df1ed21fb44b78f692b2200143ef8c37007200f621c8ed480733da400287df186e3cf42f383a10012385c20c803907164b8402b40398c06564401e80391d9e3c164c08ed680af186400488e1074e015c370496f800a1f7c7b487210fdb200c40081730bfa25bc2ef8abd086e10e43f6496f8bfa002440187fd0c523c143628f071e524e2c4708f3f25c2251c4b78ee09e0f10dc3808e489e0b17f40048803100205cc37e8f07086e10e444b8f051dc13c1e7248e17157a19742ef4487887603c42434c3790061ff430182090d99)) (q (ReplayFast.packedGroup 6 0x2ba2329c653154615d44208897157a0df4495c91910f24a4c41e95bf124a55f408a80b30caf1d0432b4897912e24ac48c896f90f24a4cadf843d2af924ae3298aa30aea21062d185a11256210247dc8fb163524ae2c1892a92a7152c2d04943817e507249fc57d2f1524ae1bf83830b0a161c5718b030a6a55ca44bc37d0ca61914900816706e2475a322c8970b5a191244bc37d2459194e5518943127e225c29d892b08da194a495c93f112e254c1948537125625d494395bb136924ae2ba88d11255254e29b8b1c912f24fc289857512a621a448c889692a724fc2ba896f1232254a4b7c46d252655f41be88792b7e02cc34283a51579254e28988978a5a225a4a1c537127d194e562857d0ca5225e44b859e927f11b449ac37d06fe105c00e8015012524ae4da8149149923eeaa7837f02765eda44bc58515c5224e2928519161921a6194885590f24a4cb7295be9083149457b47dfa58a55f224ec37d070615dc24e84cf0f1f1d0408a9690893b0df41c1849c8de71ffc2c692aa8dbf0df41c18879252620f449281150e82135232bc6852ccd194e1c0837d2a62118c342864f81663142322c37d1ed216a4955463f86fe0df41f083cf2439186e020965e8c0f18ac38893fe8be3104438f866e85830b04a3545ed8cee19ec12245e38b86173436445bf8bd2194a0d5c66d03564dba243d1d31ffd0e1e19386950ada202a031c4cf29921342017c3bf27be5cea004cf13000b00bc0028f4d0012018a16dc7a50a0d00e62708f0e800b0b6c002889d00720a641508efb070e0014202809a870f051475b42db80123e4201cc00500123d5c30489810ab2158c2684009800a2274182830f301a00bc7c280050072200c1be88010c124e147d38005242e00e43198fad0012001444e829900a6558c200931108620b6c4ae81eb0dbe3eac7d085e50cad0b6e0029217007218a4017895d070e460c7bd4039805e00144ae803905b6001444e8299090e0e1c2f6840109ee001444e829905b6121c1c385ed0802144c0179217070a178c31b83a10c8a595478685be8bc70014aca8fa1000a227414c82db090e0e1c2f68f3100b6121c1c385e30da20014200851300121ff43ff81c7186630d47d685750dbe30c40d88343298117b60029595005e485c306889d04ea00243fe87ff1f023c8c4f8892b1efa3e0c2f2872f08120fbc3e38ebd1ed6071c3aa85f112a1121e0028407217e27c21c3c02f22b23dea16dc005242e18947cd800505b6565490b862b0c620e1c7988fa702da00142009311113a0a6490b860d12ba07ac0048487000a100400487fd1866071c27bc09b1d95121e2188f771f563e841bb85e50ce6190449e893f106a24cc3a19478870f00bc7c242db800a00bc4ae8039a3063ce2017c005005e00e4204809a85770eac28340a5865221a4abe4039870e00bc00286090ab2158c01c406785c24c8201ec0690e5e4fb49c887548073027401e402f8072001415d802f00ce610c4a195951f25019e0338004805f001415d8039005e019e7b895951e6d00be1c3846d000a00bc4f883ef00c500be0b980050c12600c78d8005242e227424381730c12600c31c8067014a0e1c14c82bb007211b4306800900b600bc04882db126e4a7a243c0050072612a1c3cf3300720014aca8f50857700e40028f472b2a3b0c7a88039000a16dcaca8ee101ea00b423689f1242e18340048063080e3e4c15d8f9d0c5e3ca40e3937885770014aca803908da27c403184071f2614ec30489811dfe014c8b382bb038e04fc7948f0906e2515215dc05d007243a483b85e51d61029601c80f51e7e564476a402f800a182401780a52b223bfc4c08f50814b0014304802d1e0a528a01cc0391d9600144ae868506220c1405282190abe0c2c3c7968e814b0014236803913e202942048eca807300e4052cf5700c7001430480530ab2158cac0403d9302134201cc46d000a485c01c8407007a18bc03180a50b6e24ac1c382bb1e1a3e6a1c3c7051f350aee61e843b1dc902960029217007a18bc01c83ef080e183444e8009014a1c142f180670ca624c49b18f3727163c6a052c0050072101c79e406780fe0c4418597f31e65018e01c8537000a00e4203868508da257403185b70e55018e18883050432015e1288166807b001401c84070d0a11b401e85b71256018c390805680c71c143808f9480af3b9421d8e48807b001401c840708da1a14392895d06220c1410c83ef00fe485c306889d00120c2c79b8f411e7a0ddc02e86730e02178c83b83a715d63cccbf988e1108218ccacf8926807300142b2868508da4c44c0789f100723be409f8f0280730014342846d13e2485c0048039007a18a43928f410e0238a201ec311061609040ad8f1b1dd63d04079957880730014342846d13e2485c311872b02b6019a002c5ed007201f431a9843000a01fc052846d25fa4bc4296841e807300f479a80a50072002400285ed308600f479e870530764b84499957f1e3500f62f698431f3600e400280a508da1f7c00488030ffe1c142f1803d1e3e18540e3805b2afe23ec498821f0df2515c02b843b1db2251c8f285c31dda455437d8f6080af0abc2f69843000a01fc052846d0fbe00243ff8c271886107c28994130c7e3d9461f87950a6a30e201ec009000a00e4052870530764b84499957f1e61) (q (ReplayFast.packedGroup 6 0x127476e85ab0b4e4aaa0d5c6d1035627242b797ef0da23afc0d589c90ca625bc2b78a850b0e25a42d082f11e5d25be4d2896f1335194e76d89c90ca6279c12791e6939326b475f847715792656bde847708fa2a72389cae31e3d06ae4f381ab1605194e4f381ab1606194c2b7846d0da25fbc54546538ca63afc4f3870f0ade1c5c389846d03561b444b189c90b0e25a42d082f10686246453388792b7626524e4c9630656174400e801506960dcc59b983313e6024c46d89c905323fea4b1c32b1dbd194e75f89e70e2e06ac3298a1f166d194e3298ebf13ce15bc23685870b42246443c896315a22bf4aa98f17142d258e3688ebf08da28dc4f387170e1e15bc4b485870b42246443c8345002a008c4b180cf25ae57744ef4a378ca63afc4f3846d03561b4451b8a58943f2b6c00a80231e2e035450f80c5211529665688a9512de2cca51bc9e708da3afc0d585250b46246443c8a3714b23c5c2b7947d13bd28de54c8a371613161caee4a5993ce11b475f81ab0da23c4cbf78b0292df15acbf746539d7e3bdc78989e70e2611b40d586d114b2144c5848519004e00541be83830ca6049459b89691626133c1a1855312de29ea52ccef708da3ae42ed8a589e130d0c4b44ef793ce1c3c9cd4eb99d7254fa76dc9e70356175c2e886fa9d7f279c76d8a40943740a450d9032949b4a34ba249e7949a2ba4b248f2313ce59247848513149a2ba477b857d1dee15fc75f4a4dac923cdc7844a1b8786412a509ca13164a286c34b8ad48de72ba42bb86f293cf3c2452696490bae174437a89e700460054067816703ba0d5c3ff85d70b920054196824b0432084c3628f2d254e067a79cd62906e53cde2d58ef69e6b589c48c4b1b94de1e143c48b1a9e67001410a4ecf87020df41c180a309663b3a794c86b2aa53c2679489e79e12592247dc49d15d2161c2c289e711f53cbeb0a89189e53127424c8f28966f176c59b4f2b800a0c44182824b04293ca624e8ae90ba217241bf837d1e523cac33484149e5b0cbc1b94f2b89262a8a617c24b185d3ca624497e714813c9e18e94f69e4b15bc7864f0586563c12791c1ab15df2bbc24089ac945f176c5174e1d9c3a11d4c204f1f86fe0df478f951b07863c861e8901e9e3f0dfc1be921d0c7e48fa78ed1bf12313c5e19a97aa9db756f4a934b2d866a4b8a0d5d82903552bf62ed8b2c9483176c57e49f986b22e924efca412aa627e24b1d53f144506ae4d68963151616542e885c906fe009c00e801506fa008c9a095c9231203b4a4b93811b3a277c19697291db6124c0d5841b1545277e011801d01da172400a819d2f06174400e81bd13be453c389905692c716542e4801d002a2a2c1289341033a258c38a809306e23fc44ef4f138ada15ac56a4f0d8b3a3c2e96e953e9e1315f477b4f078afa1352782c2e506e53c0e00a838106fa008c0668eff8afa118a77dcefb15793bf60be825f09b5283616f8a0c9df711dc4d64ef9823a052a77bc7ff2e0d3bc619a86b910213bbe9cb95fe9ddb231cae94eeb86e23f8a774c6b92a053b8e4b287d29dbf0b7c8574ec986563b2276dc027003a0b2ca074ed78b025d7276ac333054d3b4e1be83830eea3b3e2bf84d49d9b4abc0aa4ec984ce0b7c1534ec7863a283a762c26705be0d1c1694ebf8bb62b542eb85c9002a0df401180d50d9a286c06295532122429443c843715893af6333872a9d77554c75cd2dd0b453ace54e80c514013ac632491cc9d5f6094ae84ead867e46b2755c71701ad37c623b85a09b73049c09f816301b203e26cad3330b35349643f82ee93e30c84bd846df8af61ff44f8449d893a1b7c24e857b22f130de2bd8c318b1a16c2565c24b25ad1276249849d15f91b7e3fe86de942730c4565869d142530c63498695140530be1a4937496130df458483c1079a48e2584c37f06fa48941ec924a89272c242494b21aeb20f3c1f283db24412c762c8856695870f041e6902293cf1d9c4f34a0d86565ca24f3c37d07063652249c37d06fe124a4dac3d9205d1b7e1c083830dbd25be1bf8383303519162bc95308bb712742ed820b8c8a0dfc1c08383041629342d385ab077e3ddc2b3420b841619141bf8f9107823dda105c37f07020df41c1820b0dbf16b42d485668c8b0dfc1be864508da082c1be85a70b563da4955463f87ba430a2edc49d077a007400a80990bb6127431f86de90830f4c1e0902a8dbf40f41bf86df077e40ca36fc37d205118fe2ed849d06fe0df442086df123218fc2d183d70796489231fc3db0c7d1b7e24e837d10f24a4c36f95bf2afa02cc34283a5011e276a420c49d011e279a36fc37d10d225bc91645db90822c744f385db002a009c011801d158612744da80cf017e02347dc45db9082279c236849d0afa1b7c43289b5011a176c05980fe8bb715f42eb85d10b920e042ed837d164211a43a0968d141a1aec0854b2187020df41c1857d09aa11a408a86850fbf1f7c41e4b1d893a2c261de8ae29257602caa9484188da0df4584892b0b46144c4204b09893a0ef424a4aeb92864db2571c01d002a0252562c9190b4521b60b7817110d92aa6126906694ff0cac7fa443f8aea10fcabe4a4d8b5e169c2d58f85255527c62c792aa927f0cac44bc26705be52aa420c37d07064bd43c7893e893b194c420849d15d121063298aa30a6e) (ReplayFast.packedGroup 6 0x11846138435086e10cc7d0820d2ab61b34365958b17d2601c2ff87111f36539c7878fab1f4e25d439795ad103622fc498810509ca1292230c9ad01363b2c21c8ee5000a3c647b485f5007e270c7d688030aca15643fe843108c243b4106958b25c23e6c499861120ea56b437e977d1f5510e67c28f690aca156405980f50872118c5d449ad9ed226b47cd83dd09ed26b67b4894f1f223d5c4d68ecb07ae27367c289c9a17e3d1a4d6c627129e3e442ac856300e250d49e384d4929f270c7d6855f06160c3c2b18513135a3da44e48f0f0a16138c4ad8f3105ba0acc6da83d907b63e6c4a78eca939326b44e18fad1392444c7cd49c9800a3c647b486110f960f649ac95b3126526b64e189c90c6a189c7cd89ad139a0f9476589d7808e4d7a4e6c9c3139218d431389d7135b3eb47cd87cb1e62144c2af830b061e158c787850b05ba138c1598ddd028226b43f349c98a26270c7d680051e32157c2b189c91f3617a44e6956712621be44ed8f0f0a164ef44ad8f3093b7270c4e489cd13af275c76580051e323eb47cd85e92ace24cc4428031031a09d40a2956f1e01275e03d9440939b270c7d689c91f361f2c30885131eae157c2b183e507be3b2c7c2807128de558415683b91f4e3e84779850b276e4b7c4988f310df2088c03081ae9393200c40085fb271a4c1a4e1c631138651dc76549c3a88a3c3c7ab97db02863e424d6c4cb1e01269640087ff2d51268600a8175100620041e683c11f363da431485fb0bbd00de0028f19078e0f341e08f851f363da488d95611dca00dc7d0493b8c5620043ff92c10f8613641d483cd05163e6a423cf57002a001478c8803100215642b18f4701363b2c0e481c31f363cc4a0a81750c521c6c77985df278a17ec42390bf0999211e7b48fa10aca15647c2846101e60f5c21b8ba88e27129c29584cc8bb70d34bb9410d8cde1894086866a83eb05f40fa449d893a176c84a8437211d176e21d843d244d1276928909d087248c2105c33f2ba5005600a8ae904162a8c00a8ae90a6e12722ebc5932a6d172624097f88b5715bc1c1d5d12686034200ac597002a059a1bfd2dd2ba106ae2c6882881a30c6cba0409786a620ba00ac9ad03560054013c5952681005600a871302ca2bbc5744015802a009c59997e7166d009e00a809701a20dfcade8afd004e092c49d437f8e26025c2ed95bd1649034600a871301a22c8c38985db2fce2c92068c01501a20dfc36c8a2b2fce009a1bfc71302ca06ac24c925c81a3025c125893b15ed009e0b28ae9090215bc59b8991145d00560b28ae90e26009c00a8aef14821ff40b28ae901a2025c58185250ade3c348ea952d1492289c43f8a6a85eb1b0cbbf40278356035a011c3470bad00560b28ae905ea00540d5877b2c4a0d2c3e2837f0706172400e85ab108e164c28387fd1d9d007616f931e802b009c00e8015004652122e4c16515d21724240982d122e25e42e88a2314ba224e2c394dc8ba3149475c45c982ca2ba43898b291612294217ac77b0f8a1c4c04b816515d206ac1a4824b089207744b78aef01b205945748097065a17442e4837f003a00541c188db02c2056c2eb8511033e224c10980b305e926562408991868a2a924c5d0c52fc647da4b7c349049619c249dc097065a5abc0d585d106920774b3247138e26290249ac5871be123ee6ca943a908f2bf42b78b370a4a54b42ed8a7a8e273c5c04bc16515d229042b78097123221e4a9f87131322262c1928155022a3b4a389c16515d215bc04b891910f2547c504409782ca2ba4520809708da06ac2d085a30b06144c9a088fa8baf0b7c87144939fda070c0e491ca86fb350c48c40d58cce1fba068c5871605025e781816515d224d44ca893506fe007400a837d0e260344920922b012e40e41e2893a81a324d406885d70b92563436680d509260cbc2e8866d0fca5bea06ac01500460354759909a81a324d42eb85c9004e007400a802312de1b24423824f29f2034404b9485231e3c7c4eb8eb3134925be389893506fe0df4920922b24ae0f0c49dca9d1402005401180d121322682389c93503561a144b787210e2624ea4b7c685035625bc39389350ba21724335496f926a17442e4866b126a17442e4866d2fce00542e4819d231e007449a8097139225ba49dca01153a1a5c55649358bae172449a86c913865c3c2eb85c90d92284c92d493586fe007400a837d126a024c20c49359386175c49a958d23cd24d64e180150b9206748c783bd03560dfc00e80230e4e093c99380ed126a104c921925d237a433c49d89c9849e4c9c81e81c32379270e0b28efb15d1211e0d587288de7211c40546df86223cca322c3c907c640722d5cb1b14de2ccc3ca8b0c870360448c741ab83562ba42d5857913ce123c32286bb06fa0e04bc184628ca70dc47f845ab8dbe270c36f86f303562ba424e89e70bae172400a80230b56169c06789c90d9a4aac32980c52aa9194e1be86531dc210dc76c49c984a22722379c6f3139a15d436f8ad4939b15cc379c6f31515272695583050622001410949c38bb62b524d2d07f038a425a4b7c9db13da1a744e646f392de1bcc36f8b368de706ac37946df83561b7c574496f83562ba44b785db0dbe270a4b7c99b0bb625ba4cdc33f28b525be0d58ae913ce02fc56a80bd2902280a329c49d0b5e)))) (q (q (ReplayFast.packedGroup 6 0x34250bd70b00224d7a509c0bd2e925492504c31d29a9280e2c6885c87d313a41f44a018d0a5dfa4f9c31b1d9a03424f6c87925264a724bfc11512fd279e268956f0999277e2c8882893b70cfc4e6c3170aea5e8a4e4c57b0b1616c49cd8767252a1c4ca5980512ad1270e43c9293107a4a9440449b38666204a4d6c58d0af620b421b882e841f1d2cc1742038406083c18949a58c4a19aa4d0c10b136525564098553105a4af4365494f8792120c9bd935691ab00cc1eb805b11a92536154895d2ccd2516497951e886f18ac9718677086d1e8e3d195d6927704744978150926f01dc98449278cee18b421a40f781ee0d9c0ab482baabe4e6c18082ff266e20ac37385be91cf4a6c76348d98b16520a44cc7bf01c21ee200ac0152f31223e00a88d8910f0054b634847802a592a41cc0152d55206e00a9630902b00548d747f3802a518a3f1c0152ed11e9e00a97d68f030054b10476b802a1daa3bfc0152cf11df600a96708ec30054b364751802a56da388c0152bed1bce00a961c8d970054a064655802a576a328c0152ad5190600a94e28bd30054af345e1802a1e9a2efc0152a7116fe00a952e8a430054aa84515802a1d82287c015298513de00a850e89cb00549c7446b802a4e12230c015269510e600a8814886f005499e4435802a177a014c015005110ce98385cd085d0ed61e4932d0ef90e8e038947a85931884034917d2bca16fa0d8c56d0b0e1bca0b5c16b0362320c3498c8a83631a7434a8d8082d7361464786971b4d0416023931a81cb001478d8f1103863ad2039ce751a5e1b64737403992aa345a01bc84700723e6c0828f771eae157c2b18c29006e1f6c3f280730a0e3e440d883cf07823b2c4eb8f68806f30a401c8f9b020a3ddc7ab855f0ffe158c01b816b01ca3e441e783c71d963e14a57958f0cde31a4290848f0a0e146c74740e580723e6c7ab81051eee30a40b585fb0abe1ffc2b194a71f5a0394787851109d231620b5cf69077e0f047c289c91f2100de61480391f3604147bb8f570abe158c01b8625134a05ac16583a30a1100de61480391f3604147bb8f570abe158c01b85070a220b24072d4671d960f2c4e640379eae04147bb80391f3630a40728fad006e06c47c8830b061e31543c28c1705ba18a41d1d559059106c67878fad06160c3c4d08f3105ba0acc60b403781ca30a401c8f9b020a3ddc7ab93f11e6231543c293f3112222140d88f91079e00dc76541b1985200e47cd81051eee06c4164d3b914e906c600281b11e31039601c8f9b09b205ac0728fac836313042618fab2b563c020b5c8010ffe042631287b881cb1e0c62540738fb61f947d684df1f2100e60828f77000a3c642f480e51f220f3401c8fad09be1f2c1da83a280733d5c0028f19007207140e48f3111be3b2a01cc1b11f4e04147bb80e51f220f347ab87ff00e61d44798953d0b8604243de82af059600e49674109820a3ddc0d88fa701ca3e441e680051e32184c2af856309b2142428a883902d600c47654073879a184c0028f190bd21f143eb86551f5624cc498888526c656ac00394391e023c3c7798109059601cc447813d1e62136446f956d1d9506c60828f7701ca3e441e686131eae001478c88010abe1ffc2b181b11e6218bc219894d0592237c3eb87c31d963eac26c81c92ada4f444904433802a200c0828f7701ca3e440d88f310c5e05d41e686390abe158c7d6850709be1f2c71994630fcd06c61e680051e3217a40e2806903623eb4ab393d127d906c603480051e3207141e686130bd218aca9e87c51d2606c449882af26c624ea072c4f71eae03943ee87511e620ed40828f770c26001478c85e900620f44a9e85c30c563e9cad48f8502d642c4ab6416b800a3c6440187fd11c2239c4428937122a16fc0f586fd0dfe1b1c7d040e5876a04147bb855f0ac63eb404d8ecb07a20394787851109d230aa072c1051eee026c76583d1000a3c640188fad076a184c2f4863906ee05ac3fe87ff08663cc407293a90b7e251421b86fd055e10d49f992cf1f42224444c87830efe22142e08e430d1e2452072c3d100ba039221bc1051eee0f440028f190062184c2f487ff086e11843c484392ada4d949b04461a59e1e0c6de443983d618e44a287c507a2001478c80310c2617a41bb816b0ffa1e243c0956d11c2239c4428927126e063434785bf04ea3e8437e92f6886f1ff43ff8e430f0a36ea21ac0051e32200c3fe977d03d6130482d8f688867001478c85e9020a3ddc7ab87ff058e0f443098c3518261e543c293d52ad90ed60028f19039213da082c8471eae253c7c88105076a3e6c3139558876b041421983b51f0a0f8ca528eca876b3d5c4a78f91020a001478c85e9076a3c0421a88851266221c4a089c31f5a17847d3843908ae10dc77244398c22001478c85e90c72200c3fe84c1128a19449db86fd27ba3e8221bc0051e3217a421884551f4207bc3204435800a3c6401d88010ffa0634ad582751f561f8c9cf4433929e3e4408289c31f5a001478c84c109863eac78095ad262656aa1dac105129e130c7c84105929e3e444e18fad1eae3da44d6809b1d9604144e48f9b08660ed47874433827e3c040028f190bea13147d5846b25a256b2082cf471f0a026c76589ad1ed2253c7c889c31f5a200c3f987fd0ffe10e47728c33186a) (q (ReplayFast.packedGroup 6 0x57544bf8779110d25fe0b4858b2baa25fc443c5d90ba6172c2ee85770e26221c6ca497f8b1657542ec85d30b96177414d8577094e365426788878922221a3e0c57506360d8c16c949c8e3b086c38e8212876b0cc4169416982d22be4594897f076a0cc46f38a44876b05a457c87c112fe379c1da835b06ca231c43c95bf04b6174c2e581750026006c0b986690126453caae43b58b2e174c00d85dd1d3a462497887bf130e035c37e80130036008459280cd01da480c84691d1218e1c5438b9213241203c41da4987965215d4009801b00420cc4510833d28b602cc4c68b25012603b4bc2497f82d22be43e08b290aea25fc50a83312f9a294a4bfc575128a26ea412d5ef12191f060b487c10b1a53bc00d8025139e04f4a4b47c182d20d642ee835b097e1ffc2e585d302f2211c06b858d29de2be42ba80130036009401080cd0f823674a4b96b112fe024c19d882513a202f44ea497f802615d400d8093251220960ba81732db6272a3e0c9b71326261c34a833b14110b663a088c712fe0aa2169c17902e60a943c782a282d305a425f85d302ea17740bc82d90ef61f0c1708adb05fe0b4c3e08b350aea12fc56d833115be28723e0c4bf15b60cc40b987b9161e162450c8173097e1ee419f8adb06620bfc0ba801302ee00843e080cd20fa574c0ad88c520b225e441286d10446092451647c1817a26fa3dcc33f063615d43dc42d982d212fc012801b05b204f40ba801302e61f041988a0b14ee2c3c59a89eb0f2a04bc88f91270386024c7ef4a0b897e260c5058b1693070cfc4c14a0b94fa27bc0978a0b285202244e24a0b82f205cc08a876f05551f060b484bf004a006c16c813d0f82004c00d80931416287c53b89eb2eee26fa50fc33f063615d41b088c512f251444fd92891325282e59a8a7d143a27144d7c33b1ddd260e18d817902e615d4878966913e51f060b484bf05b22c3c5368a0b0aea0cec94489ae8f7343c43e089f285b305d417082d882d30c6c0b48a730f720cfc50f898316562c2c2c489db01a2029487888c50bd625e441194e10ce61e443c5962285b328cc16c4a1f8f720cfc5258a1f161d292e3dc833f063605e40b985752bb243c44f987410e96045452582ab0662282c4a289ae8f7317742e987b9166a2c5c597857502ee05cc7598a1d1d7e21e494995bf2afa234405986851d26296a75fc31b02ea05e443888c706c20ce416e81270a3e05344e2808913dd3ace2ba8adf928a2712539c31b02f205cc5398b3514fa2cbc19d928121e2231c3a0874b10f2296c41e811505560cc450e95ff138929ce19f80d1118a25e453994bd15bd29ce585945114e53a862c695d49d3b1634a8b4e938662086a747c58f289938ce047901a9be30c74b0c88089bbb1494a964dbb8a3e1e243e74db5a08a450409f910c9b2b162c29585b09a8715b42cf4c13822a4a525f4c979172b161c4114b37817a0542599c48f0e552bce2928af296531ffc1ac92bc964b006c010918905965a0a591c319017a24ea58dc4fb0a7d25961b089650fa1121e1a5848696271234b1944879e8e05dc0bc8487065e0c4a586c405081e134a243c48714092bbe41187010b41121e2438aef211605cc0f7916295df004c01080cc93ab05d40b9907b1f5e070c8324487a57a121c4ea4a5f82e6458a52ac3d520e9275619589bf131a15d4bcd957c890f4af42ec85d30b96004c00d91f50d8e5b1452a871908aa1234983809502ea05cc8a7848713a929560098021019a29541b6908302ea05cc568838101ea3ff252ac0130036024a51cc34b065e4af2519c175003600940bc9751027928c6bc482f906bd12fe0b284bf147228cc5778a55063a15dc5868a31067627b48b94a39897e2bbc009802514720c5c586812513f215dcba1874114be2cd4bca8a7c94bf15dcba18741062e276c53b811d04be0a044588a3d918e034251cc4bf094e15dc5778a97064614cc0098025161a049452f84d1023a097c3a08ea1107912fe5778af9097e35a454349cf80360084ae480ec897f00940098125003600844c68a331496273c09e8a31025e28e452d949701ae12fc8964a398f2a315a4e7c57502ea05e41a8961114b60cfc62b877b05ba049c4e7808906ca5af4a2d88c9147a02cc4398a5d029a147451c4b0d82ea05e41a8813b0f520b72581c5770a7216c2577c539004a004c0928aee95fb122c2d84aef95fa15ec2e580130ece134457784d30ab60e7c24885b095fb15ec2c785b127361d9c22a84d295ef004c01080cd2b7a5e32577c5d90b96557c9cd83350d912ba67ab92bc95c70c84bd14adb82f205cc3b782a49447288c1b24ad581165f524fac11d13e92b4605e89ca957b1e7c3cc85bf27351a0e3528abd105e154c2ae92e306061a0a55ec2ff06124b8c2ab8682955b1bcc99449df8f62277a552c627289111ee5d5847d08f62f22551c48119a12a765ea8bd90f0a2e5254cce9d16b62d843498b64952b0bc479a4a8ba25e43f409f90108ca30914328823e950b257c4b74841964260644208a7b9586407253ac435124e188c20a4a6f848a5dd43bf4a6b802e00340674a67adfa20f252ec57707224ba429b8561099d296623e85a294a31a745044a498116053a520c5190b3d28de21b882c945f12bc099850a94571ec43d58434944f1464ae64a23a686167a50fd4bd251a) (ReplayFast.packedGroup 6 0x10e6003850e886b001c27b4177800e247a0bac00708c105ce0038438807b001c21a4029800e00a2012d1770bea2372010c06527e9006e029916680271a14b4e40078042001c243874713b9001e01091d1000e00840bb80131e8e506a009c0070026009400d82e10249006e00382e7053609d43e289dd004205d400d817322c646c44c196db051647e42f987e5286a0ffc8fd91eb077a00f48ee4099828205147e9400793ba00840ba8013003605cc87d916313064744b6d803b000e1f143f087db23f247ec13d85f30e5e1d544ac930f01320ef420593cf23ad001e4ee8175004205ccb6d91d1130646c48b185d30b96006c012866d280e0ef420983ff23ae47ac8ee917700d218844699363000e0ea49f6912d09b2507c8fd45d98b164bc2243c02102ee05cca198486897f14949aa4493a2b6124c8e381c3208d124e0e481c51fed0dbe3b3976a85b346e48b881c3203505e690991b9038a45c20b4c5711411015e2498fed22ba071c8cf402193520dbc16c817900ae008412686530026006c0b48093063a281457f8ae5119e15b45d68ab9268e144c2918af308da2a7c33395a286df015c010824f150d0b6602b95c9004300840bcc65315f1008616c898d00ae05e42cb836f049600821b7c48902f10b66c14817885a73674a4b41798ca6268416c805706de0b4c3dc817906aa05cc2ec85d30b9617743b08169097e1de45228a9715221d2c8d247b98ca60b643dc417993420b641b782d300ae26842e985cb02ea004c00d817902e6024c24986692dd212fa169c65302ea004c00d8a251e621ee40e182d28f7305a44e9436f8ca60b640b489ff151e265cafc8a9685b3015c32985d30b96004c00d837106de092c0498adb0cd20b644c289eb139657e44f4405795d209643dc805704a22a1a02bc65302d2015c3dc4adb95b612fa3dcc7b915d30dc457447b998222a1a169c0931d9500860098021019a00940b3837106d60dbc16992bd024a3b943dc8f00931b004c012899706e20dac1b782d3257a04944c6811d1e0130461ad825295d30dac1b78ae8974b120448540e18662038259ac4a70a56142a329c65313512cbe1aa89be9657129c29793cd307a1422594d5bb2a4a3322593c95f30012c962c0881696471ca433b872a962f192c04683ea9073064441c4b1384da5412587c1d505f92c2e03e946e95ef18244c04adf8b860e7a56bc21716712b462bf876727361ac435288130fce0c0432d939308692b360fe8dd8958f129caa44ac3849a4aea4b0c56d0e962584468445388a6112c2588566957b0044006813c81c7088c07193bf232529f6193961e94ef30446308c5905270a4ca9f4a738b0a3112415cabd0ece20aa538d0ff027e404a536cb292d85298e2be8b12840700141014a5f879e2b0a31fc3d50c7d296e2bb8d9494a7010c9c048d98a562362517c593145d292e19696a2803b0d1c00e47138aee1c4a51cc581304506a62fa81a890a709ec42946df860a1b7a51bc175300528ce357961a945b0fe4a384a25800a3c620f9c31f03e52886194929c857b0d3c15e4a1f8c66422250ec3072cb9286618397ec92730c5c49c4a15800a5a9a505c00521651c46170871093f7001485d4291800a0a424fac3352f7527be2c88a2b10592756197834d13a328dc9a049cf869a2e924e2c56d189926fe3fe97c8937702fc62849b7afca25a24c9c357062523562fa88d4930f15cca2d498382ea297c8d881c523e125fe12f97de90d7161c435474782ea006c0b994232db5194e3a38652910f0c84add46538ca6059a41dc57b0b611d3e34b93d28ca70594543874f15ee194ca40835b02ee221c568883b2119221e0ba8013003605cc44391b922e2070c049901a910f1d3c1ad817710771ff417782ed0666582a40dd2852d65194e3298335066628145918a448ca7194c1ad874f0ffa05dc0bc831306a20bb2329c35b0e9e15ec3fe817702f2206c59483130ca6474240dcaf70026009419a8333024a44043dc908c8faf24bcb5947b9817a27d23dac31b12751d3e43184be8e8f1ff451c465385fe0ce41aa835125c6095c361831b06c62314463897910f25acc5128ac7159a298cb678ad6876b0c6c2b9815485b305d40b9865285ab1d3c3a385c0852721e448c8a26834f06940d3883a82d305a4295816905262be41da87d702ea05e40b987b905a60b6417f82d50f6a3acc50e42d982e61ee416c89fb14fa24ac4128a631d4229c216cc31b0676283c16c90f08faf1f5c4438168876b1f5c0b485cb002600942ee881b15f20a4c1da48878b96004c01285dd10351f5e57c84bf05262b6c19882ff02d205cc5d287d70f7228723ebc169052612fc56d82ff066212fc2c58173174a1ee44bf95d5164e57e44e247a182761d4a149c16915f21e8419c82930b16129c285882d06760cfc09d8a7c8f430c6c1b090f1118e1d0443c8c1310790b163a08c12852705a416284bf05c21e843eb8af90b160a4caea888692ff2b5c4958a1c852715d40bb817305262c9c53e882506762874504945b06621a14b5d429393060a4c94a42c592fe2be40b485cb002600942ee82c510371de40929294858b0b144c38b28858b174c2ee87bb058a206c4c1898785260a5494a481b8ba6172c334801302ee006c0108b2f13de2c9c7598649143a3e6c198881a92ff05a42c585cb0bba))) (q (ReplayFast.packedGroup 6 0x1c04abe8ab092ab03544cc837b06f226e445e897d0b0e208c2b787f70aa22204a3e8919144e20a42d088bf12ea2554380957d131e5f9c588498f937215bc1bd83790aa22204a3e87f70b0e42a44cc852313fa1dbc5234955960e293c56484098ede5daa06ac99906f60de44dc88bd12fa161c41186d110421dec2b787f72152148c2a8888128fa20a41ad89190b4211b428988bf12ea1bf44aa8741124a102406a8667131e0b94394952504a227da4ccc37b06f226e445e897d0b0e20843bd856f0fee42a42918551110251f441488bf12ea24644c6899912aa1d04492898f2fce2ac24c7c82906f60de44dc88bd12fa161c410877b0ade1fdc854851301aa0b944c749999372161c1bd8379117a2464aef8aec92ab26e42b7837b06f21fdc2c390a90a461544440947d1052144c3f587e705ca199c51d48299372161c2b7837b06f222f448c85a10fee42a42a888811052289c292947d0a462a345498a3515021dbcbb58999150520a64dc837b06f222f451e46638cc61caa39fc57f02ea203a2e9c76f1d9115464dc856f06f60de43fb85870aa1154e97883bb00ee525a183c7fd2eba570419987690aaa154c35886a512aa174c183873f10521b9c27b4a9fa73614bc00386b10d4a2a6e3d2879b00792a462bf8813101e0c0435e86ab0bbe20549c986548d071b8c3414a89867a5af2543c5930a1e058a53ec31103c2077c9f14a758ece4e6c96a87e692ff4ab44bf4a698d2a29f2515caf50a32273c570499988ee266250fc6e713bd281e19d935493fb2aecbb58aa087cf0f9c0b349c9a31213ec28292489383120457648cf8afe233a4dec59511b910265408aab153660ac5584407880e0fbc1f983f1207d101e204902d080e40ba204c409081649124dcc3e715cd26c60d282b8919b092c4b143e787ce287a275c37506f22baa21dc42900790b169498879107a0b1449243e794ea2a841f38a751356149c04588cd07ce26ac045843b157629d41ba83770a562b842758b01231251fc9129033073a352247cc58b16690f9e1f3853915e90f9e1f3843b0b1e23e4aea8ace91f3163c21d95d511f22b044fc8ad91362267c56949b18aee129c43189a393921d9c4f348f98876163caea89a314ea2a6c045851d119b0dd41bb88f887cf26ac5768a75136223344dc833f154229a4045831b06c6232c43388eb01fa0f9c06c851d2e5a2b824dccaf516021e8c53448cd93720cec53a837b06ee2a8457a8b0113f20c6c8c48ae106ba1dec28e812f119926e653a89b108762a8457a8abb0af2022c94088c5118e232c4bc88792526219ca2880ff15c202f45108a072b7a2bea4d8c47f1541267e2ba8a8693130ecc98485c3001a0e7a4b3c39f0e25250e2b98ae291f3411491a94a5249110ee2bb843b0b1e26ac2d8846d128521d631882ac887f022c81a443b91f210ec53a8ab510ea271a21dc577087e16343ff843114ea0dd41bb80d713121b8c91285af0962490c2b3842f0152003c8498967087649324c4c857231110fe21f8a75155621d44dc48cd919a13c21f3c37506ee022c1f348f98a7214ac47c833f09d65af44d848f994ea2abc4de887588e6250a220c36510ea34ea21fca8914ea23e4220843f13822a242b9899f137a271c4c495d913e626c44f8c1151455267e4318989938e27c44c744419512110453a88f988e2267a220c359087e2a242b9837506f227043d38a91066a27f447c8441018a26224fec31b109e2204aa98a0f13f910fe1ba8379087d2a46544857315212a5e497955295230d4c3d383331521270654489c095235f344c7490786ae1e9a275c51f09d5233648388cc94eb26ac53a848b08da287c4a18aba951f04bc49c44eb867e13aa544c479128513ae1bd83770b121e0c27594bc8fa71a14390464f87221f4c3a0966b2dba1a143279352950f0cfc18e89f3058a43c253ac5371d1d29163a0880b0d0a59aa515c7752529287e0b28a8892870dd41bc96b30ae6250a502d8052a5127fe2bc8afc93df1a4cabe443f8d2610fa4f5c593296527a61959386874718c41d149dd84020a424eac64102c5274e0a48bd693a30774180826d042a2b0c02580289397272c91c83c52495272e1ee83d1244926b61338ed49353263496e8886926b15c449a49a1862e0474b68497186524bba3e9c57d2d22249408a897512e2527a36ac667091a107a012c03f0049017e3248089296e1c240a680fd03a2073c3e987d10ce61b5402f85f3308d265e35d8aca931b15ac49a48dd869a0cbc2c088dc930b15b45e8859e9307404c0e1916892b3013ca7e492783ba0922444c8cd11ee23144bc833f0b0e15b4577954a82d31a4c0b445bb8902548213dc6250b7607f42f8418d84f606323cbc72f0f921e5a0c6c8890319247e2ff86790079001e0038ad09057001c41548dd800e2742467c00713a9223e00389ee902b001c55647f3800e249a3f1c00714551ee60038a74886f001c21b47a7800e26b200ac00700291e06003888e8eff001ca72476b800e5fd23a8c00710291d1e00387f28e23001c3f146f3800e1e9a365c007143d195600387808ca7001c3b54641800e1dfa2f4c0070ea1178600387108bbf001c37945dd800e5afa2e9c0070d95172e00386548b7f001c3204521800e17a228ac0070bc1143e00385de89ef001c2df4487800e1482230c0070a29) (q (ReplayFast.packedGroup 6 0x8845fe8089203634a43709423285e5b2a110cdcd2e2e3112095c0b32f7d03f62ca885d0f3e035c9a68bc50bd21b8c1ba866101fa11b423b847d1c8a389424383930ed658ec1d240fd9a5e2f141a596112d72035c07e859510ba1dec6c48dcd14ca311207ec2e514c23c1438b80fd18e627845fe40fd9b9a535c62240139ce62f1407e801301aa1a3c0958b151a823a5474c8481305a09e448b8919123a25e443c92931136212c41e89252afa1b5c08a87410e921d0c3438ec90b822a041178852825728ac06a85870ada1a3c110832d04f2168448c891d1236219c44d884b10e6212409585252a5a12944c8805f17f9129644b8dda82573a444c88d3e804739c44688d88802739d42c3812b08da11dc23e86570026008c72a8de71af9008e2b684a510f224642cf85531309004e697832904a215b41a288ad1caa3864292952d23aa004c6e0877b0cba008cb42801c915b22b4289864f17a122b606a8345065207ac2c386fd0ada47542cf94c10362246436e86db252620242f5872f282e24f456e88348caf161c32b8cc31caa1a8629295228caf161c666968d2aee548c3a086850a2659ac5e8412b8b0e15b42d0891910f204ac252d53f1b1104ae2b685870b42246494988790256129469f883d124a1494a9681150e823b2468344a583d615b42c385a112324a4c43c891712f21bf43fa834512d2208436d936d2b7e20f4492957d016a045c2f5872f0d4224f445684a511d904ae2c39521199903f65e280fd0256195a3e9c48108ee394a32bc27905ab11b4240847708fa394c718853b0c9d09e62b681d71b363c2c17e41d78b0e168448c8879030626440eb4183aa7e365a095c279065a2f1407e82512d5e04ac2c3818308da11dc23e82d51a4e28d468c42d5868a0b54333872b0e521a14368896b2af90b565e296f11855075ea9f8cf8830715b42c385a1123221e49b6929310f245b4adf883d2a7e2494abe889d0166045432b8d7c825703542b687f5162a35046cd8c591bbe0ca4a9f811d01120d040d2825f10ee21f443d942909b622e445a889b116604ac094818303ae076415a81cf0502210c30882d484f32f142b682790d1e0886110848119b51a3e52785872bf23a5213ccbc501fa1f143fa8e750b0e29e4236847708fa0ca43e995ff2d1a55dc05e952310ee21f43a085eb0d0a1a3c28988a304f2349cb358d1884f303544bc834503aa22e4411882103e205c439986dd04f2588a3e9cc73068a1f4a53cc587178a15b42d0891910f257fca9f8c8681fb0d2c07e848114f229847374a7981fa120453c8e9519b6161c5274a7981fa11f423b846d05ca29e46a08c731a32161cb4686672a461d0428987f094f339d42c383450fa657fcb46952310ee1d04289897927de1faa3e9c587065215b46618cb50cce1f4c2a9859e8fa7245c48c89792526208c40586d10fa503f6172832b0ada0d2c07e8a6105fa245c48c891d12f221e494994ab113656fc41e957d04ce02cc08a86852d9605ec53c8a811a822ff468380891e121bfc0e84a81912631640e58dde94f334f46ed8c53039706940e542fd8ada16842c38e7481fb0b9419580fc8443337c639899119b503f6194856d0fea29e42c395210b4231cc5f68919123a23dc1a280892956219c4b480fd04ba088417e4a7999be31644f0d5ff017a2782532c25f2a7e5c748954a6184a23c12522ca451011295e26e9366949f2e94a90968d2aee24aca91846d08fa1d043428e530a2659ac7184a4789ba246251fc267295528f662a88d1181528ee907901b1da2482251ac6bb269d28ae2408e6e93fb199c70c49f7822a57f24e4c90d2536574a4e3c5bf13a1270619a87a6901b0b943b7948b06e51086210880c93730be4b4597889357231c76349998a725752087c10f131d004e2b681b1002653024c7c079027925561729436911315fc4fa45838c561ff49ff95890b6a570413382368aa7144c327455181661a1499144eb863a512c9468a0e87cf2224ba2437b9e3a577a1bcc2512d5d0dde1ca952886eb18c42a940d587ce03544dc855115f60dd428983770a32148c58c8ab5094e0de456c976b0f1e339a1bcc37701aa154457d84eb138d0dde1ba89b90a4a28aa1bac0d51602154457d89ab137215bc1bd83790fea42a44aa85850b060dd41bb8abb15c226644e085a31232247494988eb124a53fc3a0898e933315f43ff84a70ace10ac214834d06ea0ddca8b89c9111e058c1cd80ed00ee48924c7c9b90b0a27f45704955935613ae4dc856f08ee13aa2a8c9b90ade0dec1bc8955131e154446785832151263e06a8b0092ab03544dc97e7117e149459848bf8b2a233a21bc4370fe6141a45ec59105fe20bcaa1888e90531644253857f0ffa203c971877105fe223caa0882e8aa315fc1ba97551ece13047c740d59372161c2b7837b06f21fdc854852515ea26e42b7837b06f21fdc2c390a90a461544440947d117a2464513851301aa0d0c4aa89b90ade154444082f102ae02cc0aa81151052161c1bd8379117a24642d0846d0fee42a428988bf12ea5f9c77a898f0ba6295cb728a3e931f26e42b7855111020bc40ab83430b0e0dec1bc88bd123216843fb88bf12ea29e4b728a6492ab2a9c5638a6081ab26e42b7837b06f21fdc2c390a90a4620a445e89190b4222fc4ba897d104603544aa8aab2fce) (ReplayFast.packedGroup 6 0x4b6ca73420590f24a420e7c47d2a4103f60fd82050625038605f80bd198501962408e50804739cc01185cb178a583466640238026172c03280fd004615d4be68953006e21fc6c440238026019407e85cb00460ad407089850aea2b8c6c440e18b96004c03280fd00460ad45e280e10da24b24b668e6f039e0ad418e8363118e4a4c49287411196212c4a98539150225cc38440e18026019407e85cb0046038415ac33f0676377a070c01300ca03f42e581dd01c2073e18e8bc506c6231c949887906aa0d6c2ba95bf107a2494abe81cf016604543a086852cce254c1ce803701360bb4b4986412f09038618e80e106c507462f581a78eaa255c47840e1918e4a4c43c83550b1e56fc41e89252afa04543a080b30d0a599c29c839d266a12ac3208163131e092205dc8012649008e05d81a7067637340ee80e106ca231c94985750045069e05d81dd034e074418e8363118e0d6c26e83312fc1069e05d81dd034e07460708575039f0c741b188c72526008a0d3c57506b602ec176831d178a0d8c463887906ae16340d3823502c62af49c096c92f5d069e504868503ca0d5c74e87ff0af20774b12877b2c9a2b8c0d381cf06621d84b2996930f8218cc0c885dc839f0c742528d990c92254c4b285271ae1069e18e8363118e21e441e81152f5e02ccb12877b293a1d0450486852526231445a83570ffe28f460b96e92d261f04b338a1d00a6190205dc3570b1a1e8c8c395130f3219540fe86c101760cec2ba97cd1ab20e6cbff40bb86ae461c3cc858d2a26195436081fd0dda18ac1ba877b0f46258418e8363017647d40d388070ca647e20d3c31d178a0d8c46386c10f462584218916d032a064c6a496eb0aa6305a05dc21f178a08d4119809b02c6049c0d385750175069e1ad80891fda406c0c982e68177231c43c88c5116a30ac60b97af107a022c15c80b50176045c2de903281fb01942e58bc5002603f41268e9d0aea5f340d3833f0fae39620d3c31d2d7a0d8c6be9019118d03f603285cb01fa2f1452b833f2d7a391207ecbc503ba15d4be680fd06760d9446388792d6635f40708dc081fb15d4be687ff03ba07ac18e87f506c65af450480fd118a231c55f8e531afa1a1c45a887901c25ba43be97af107a370412e9625016a02ec08b88b90ef630e40d382b481fb15d418e83632d7a28244638d7d0d0a21e419881932d765eba032c5cb178a019407e960d18e503f65e285752516333206ac58d1331019606a85cb002603f40328d2e831f25044774065978a0cf42c7931d118e232c43c9293113615d457197af107a2494abe80b50176045c2f5899912a607ac56e8e711c4a11040458c450c9a07440e7818f00ca20cc44140fd81aa03f42e54a799c4a2b5473840fd9a5e03f403986f714f12a0623f8e2494f30d6c12c91f694e7177c8c440fd81ae4624ac486af0cfe15d41ad931d118e21e4bd780b301fa0cc412c821881ab29bc2e5405f81aa017a0d3c0d5034d1d1606a8744823f035408f400b81aa002a421c0d5108520ce06a883291df0354477490181aa24022e0c0d50b8123c606a88f0906b035441a483f81aa20fa41bc0d5106d29be72287d7178928ae0ef87108b9728ac70244218e561a142e58420946b094451a4a658c8e1f421bcc32d06f1295e74a8d091cb1293e12897289457059400949e186aa058a4c2c3550d760cc40ee824d2bd22aa4b2986df01961484b498a6e92c315e4245896092e718e43f349618a7a30c24a9c48b0a6e193a474c4150c6258fa44cc5af20891c562d792348dab0e4429d86d48d1f1a74060897312ea23d447b895308890b561a092968027004c0b340fd9a5e362419e8ae2802739b4739801301fa572444c8bc52b9216543ff856d0696584442e934d01ae1e7c3768655145607f416a832d03ba092c4b58313231a09ccbcb868f2dd629cc60b8d0912e21a142a9468f98a6365c04482fd823a3f1216ad5c90e2903f60098e73178a03f416a82fd049623a217ec68f0ada336c66f8cdd302a1204c168de72a5a2464643893f19310b5616a896104960cb426e891905f925ae125895492c31a3c66d8cdf090234242c382fd198625c448c868510f24a4ca9f95bf107a249464380b3022a1d04172894c81fb004c739824f178a03f4474494b99ba24ac72a48e98ada39d473888e90b0e14941968a5691d339d47388ccd11a3161c35040fd978a39d412788d108ee11f47228e250cce14ec07e48d18b0e29fc127856d0b42246443c95212a7e23a464340fd891a0e4439486e92c7d004e73980fd002522b61c2808b0c8e0faa252ce911bce365a07ec0fd094a22665e28e6f1ce21204c168d0912323914429c87925262106adf883d124a55f405981150e821a143a4d6672f7e1c5e1c8853f2ff91c5673795f91999129607e84a51ce2379c6c446578a4a2582252d1890b2a4d043738bc501fa0d2c1958221094a09445068d2f188a5bd46e644a5861a0cac8c483750b2a4d0437187ff015607a4a4b800f015e53ac50682df0e2a1c5cbb896450146132420d88411c490886b29889881fb2f1406b859510ba58449a687ff01fa39bc11095f90949154e61c8c0b04be136c3a3839b02f6182a252c34b2b1219fc666832d04f35a8416697c104e508862b680fd1cde035c3688bc509020ca44a586852bf20b94b0896b9199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c12589cf183e056c44485090f4a599496395af15360854008819e887f14bc21f44ad95fe125221fc43f2fce122221fc59909120cb4b7d843f0912166417284ad0d53129c333832d2d5e273c2c9834b003e2bb43548a56803f007c00897c1150d2bee253872915f618b416d4a578dbe1c8c37d8a570b8a2a6a256c48905ca10fc19685992d5e165c64386610cb61f6c1968593069612b46224c8785ca0cb44e78b230b9e170c2538c99092a321c57f4c998e52321e316859305b52c8e5e884950d761c8c37d85c503c2086410a80cb033d1d1eb4b82188d531aa43a34afb8e562c8c3a3c6f30e8e1f9a21fc489065a1664b7d8489065a1664b5789cf0b2e5b7c21f86f70932126c519976b18c228c43f08afa945f46c48f881c522c510fe24489cf0dee321c519843f0b32129c6738a2f14a62b92643caad0b32479a21fc489139e1bdc2cc809b087e28cc517ca310b262b945178aef02b6263c065905697db200455c86de887f12242cc8e1d0136273c5f6843e9307260c8da4c558f4a07f43354c53a426406c0e391b89863463c90381c523651666629859909120d2c12889cf065a1bdc618865f18aa3186bb58a330e8d31562cb8c5492b325640fd8aaa98b3165c24482510b32315624c8aad24111a8e80d86a3241d314e244809b0b320d2c2c98251065a129c618810d188b1d4c61cd1130a0d30c625395490b261fbc3f887a5159a1d1c3b7880303c22a6cbe082cc8fb31f6401c4c2b95722bf260fc24b2e5a11aa60bc6e104252a168c28a8498274394286443f9826148c21f4c13984e30d43198c328eb30c340ef875898234e0c10b4c0b82b61d4a4dbc345136d2f463948b230df519361968bd088d70d241968449185e193496492c726fe11aa326c34903ba54cc22480190c992ff68829035027e44e25f6c08920052f460ee824b1496084c59a8980975b5bdca114b358432180c109473d81762ae22b1c5630e7a0c4a256c4ad0e7a2cc6b50803c95372a6c6d096a0965f097cb434b1987ca0f6480f4b158e825f7a42fc4a70a5e217a588c5251c252c2623a8990960f1054023841c96031644a8b4aff8d7628cc391865b00792bf619892a895f70eac31b4af98aaa580257acae1131d2bce3128118943b1ddc50e4aef894e141c03d93cc95db0eac16d4aeb89023a023c7d76b0f1e5db2574c4a70a5e5522573c0cb131d2b962978753146314bc3d28a3095c30e7406583a495bb07745974adba3ce4314079900c95b3012c9ca498f931e03240144ad3979211d45dc49938ffe07744c94acf8f561ffc56782732d421f8a567c5c30b8e1714139935a94af2b3c52b93c295a3120423e8e28959f173c2ea93c29593022460f438987122aea563c3590d521ad44474ac38a4a2f2a560c30d2be52aee13382dc95731b04357803c931f263c0144ab58a5e27aa558d63723cd2abeb568508955b120423b8e4880731bdc01c925c95570014b8f4401881e100402a4aa789ca26fa550d51b0c7e3c8490e4a93a4920fe48224a8d88fa38ba332c65f0cca00f2541c4771c9d27561aa89d49503483c8998143203529e6256850a94df12047414a5784e65a8250dc4330acd272e4e58a1a947b550c5194a31894e1d1c54d8a1d8736316a4c7c4e5292925ce23e84771c2d222628888890a15259609f9106895f12bc2c98a2f0a22222629a8883a5fa461433845db83c2086a0ebc01f095e4f8a0c1d4c52a16176a032c02300ca3a6c2fa406592a62f142cb80232b7a01943fe888903ae087c441887f0305220e4a98889004656f42cb8bc51222220a0ebcbc51112008c4a9891103ad255e9ce92f8911322240114953804620cebf385f483af075c2408e951b2e2c24748418392a620cc48c891d123621e4433889b109621cc42489570ba2060c292805f1815255ea9f8d98910701944a98833122e220c4bc8e55287637020ebc56f03ae254e74c85d11b3525062d185251d31220e48b891912f221e444388831b35090616080bb0a42090249dc13f22011f4e0448bec80cb01943e98e8a8d4f148439345f58046059c49d894102ea15ec247858f0b621adc40796b506660c5470284c1074a02cc73a833f06ba231c43c8151023a36220bad6b50af61adc4078303275e1a9c3738174859300fc2fa82c8927739bc7028bc51282059c011895712ca254c66680bd063624ec4888d8892a70c6c95b86c30eea25cc19f83631b122324439831b023a24ec53c80b312a525ce95b87750d863a646cd8365119221cc18d811d12762b5405989531c6925965e2802302ce2504702857b0a721d9c9cd95bd063645e43428ccd08aa02f4269811502a221f443c88a3118e28c24abcbc50046059c4b28e051282005473e83332312035c31586d10af627d41b2895711961bb442592e70e7d25962368a810a6e30da4abc2571a61254e1c893ac928329bc7024935866a557a480c10f047d227e05e89a091073664a1d8d58907f14942d54833931a168c2928e5484ef228418b833d03aa09dcbe94807830a061c220474d81ae46243a687608f833a343ccc0d70ec246223bec33f0ade4a223b0c7990ca9194e35f86ad007919369648272831f17ac0c74633a6da4b7449a45dd8b8e524213dc7eb0fe209ec08645bd8d0a5ab22a9c0bf1ca9063e0c79416894b227c4804441907e240215ac56d0b42) (ReplayFast.packedGroup 6 0xb6462983090bfa1f64bb68b0989322b4c90447d98b2e11ec24d866b0c4e1f62567cacf2b7a2c22102d4b504092c265a58b3b168a2d442b58b0895ff5cb4a9a8afe966b0eac32f843e959f2d2c59d8b51138a4dcc4c849d196962cec4c88b5092e70d145b547a58b2e11ecbe3443f8f4a18da123cbdf08ea2f0a03ac489087e01d41238973131e261635d8f2b132e03241a4824b03ba0cb44c280eb06262744b994a5788921ba41a4824b03ba0cb4567972d0b7e0bac795962892e7122403a824714960d240ee843f065a164c52b815b150a1ad44b98acf0b7e14841d5896f2cae54da567c0bb2ca60baa52bc3490892295c6174247891210fc03a8247131e0cb41258a4b0d5e2b3c1608b3512dd0b060ee81b717da0b0259ac32d03ba1abc27d93510496258cade92c70ef25daa567c597091210fc03a8247131e1abc0ad859314960d2412581dd065a220c24d8ad12a6e3e149ce46af82b656f452583490496077419682eb19be285435786c104265674558d3e90c81263e5258349089230bc317932b2e7d10d621a896f1f7e5caa4acc1dd2dee07745d68c168e3b1b8c558426f8c560cb4b9989c703261eac371803c84130cb42c9834b2e5a058c00f97330272263c065962a80eb01d4244820928d2026c1a585930e390826104807509120cb41a58373003e09bc0bf8aaf04121224196834b00ea256400f826f02b605fc35d86df06e6164c61e84a70df64c5c21580ed00ee54dc57387270e56479c31596412ab22b3a573c57d0896113410b9167223a1352567d1b123ba47d48eb802f805e458a4acc489065a08241a5837300ea007c137817f12b22abebb5976d053604924acc59709362b448f3426f8b26058cb89813915cd0826104826f091201d42c9834b28d21c760b18a532ed9131e9a8818318a624b416c430998a6256416c420984de122412880752b7a10fc2c9834b003e0c2438e821906e2056c5678209216a5c34296850c8413314c16c84c7080610341048207155d2b3e62585252e3524ee21493168e4724ec899471d89021e3c74043098696164c0b183710272263c065978484df12241288ad10b2e126c10cc371241102c6734936d1d5101d618494690612122462c843f0162091c0ad897300ea258ca7d817f272a5bac296821880eb0cb41a583732e6609bc00f817f272a01d439194fd273101d635a94b9057e1c7418684e500ea0b72137c7290e4e5ce42fb865d057e09bc2df4309891231641a58593016253ec21f972d02c604e40dc8acf28461b8404d83090822103c51782198ade312c292821921412b3e2448c59087e165c56d8495065a0d2c1b9972d2e66164c0b1813903725c4c4ee96db1896149429691ea92e7165c62c8973092a479a43ac5230a4a347a37dc9eb10ea302a15fc7af0f6e0afa123cc590b2e126455691e6843302fc60a40b1887e122419680b102fe091c9ca8a8b0432188c32c979e8433122421f80b102fe091c54586f7065a056c9ca8593166a258c567870f04324e640f0819f0b861bea567c6f717a218ac5674b3589120cb421f80b1048e05fc9ca815b15161bdc2c997c1138e2b3c387821909ca01dca9b4acf8dee2cd45e84a8b8696164c1969351105a1eac3d88c312e6616fc371939903262ac2123c0b1091251a41a5859302fe5f04196859704a21bdc24c8aad048e4d4441686772d422b3c1b8815b272a2b045454b358c5a54da447c5ff055509be13782dc8e8f2cd410b8195193102c60588489065a33749fe8623111e258c9a886fb03c21d1a447ccdd0c464ff4058843f09120cb4618888f0df6078410a82192cfe0d2c66fc6df065a3ce2447c32d069a5ca4371888f2c860baa66ed72d016210fc2448c3119ba271c66f809b145a239467c870f081e085c82f850c99f30cb4b7d809b06d2164c0b19381008e14b420a4cdf887e02c42448c3119be1c3c56d4cdf89120d2c2c981630272007c21f859701620cb4b7d82eb19ba30c436f872b2c5212540f084e50df606443168217009a14b420d4cdd891210fc0588c31065a165c2c8834d2e5220b437386e3111e0bac3d585bf0e56593c24a4c31865a1bdc3ff834d06e6091c17581e122452ac61a6888e945b28b43168bd0938f4b0431593d68a0b46ac0e291e089f70d1c05d430995624312058c3090912094421f832d0b2e1bdc24c8aad0ffe16441a69351105a060c12386070b8a19f4a6882cd065a058c1898371027213ec28280b1040e5234618841d2ca24952058c0b11072086a184c48904a20c240f082478dee562412341b5836a271c1894a85849607741968a84938f09bc0db89c6966306d461742bf857e2cc258ec7ff163933368bd850c964f2c9c69a4cb5875618942864c99861a044c2724c87a85e1b841544c65a95631aa622c0ad233530f685a970d2a6d307e632936d18792c9e69c952d1a092bfeb9696e3150d2bb62538aff15da0252589ce6b110e36ba57fc0470086133a576c06d00e252ca56cc7af00792a6e0e08508826b04d4589443f89120cb44e7843f03ba25ac125834914965abc2c985630b321f744448449185e11ac52bc1630dd24caa444c15b1111166619681dd04965abc4b583490ac6164c0088a5702b616644448a350de62a165658ad90429295e2c98349185e2c9c0b1459982b62a142844011865a07744b583490ac6)) (q (ReplayFast.packedGroup 6 0x257e5e780110b0e2d7415a8bcc92272d5c4898b9a91f723ec4d48c8e91f721e49b648d58ad618cc64f952d19d9220e5b1892b17c1086610c801101a610d444185a30022246443c8779017e428210cc513002212242968218892b2474433891910f21de405f80fa8433168c0698597092a086448c88790ef202fc84248899aa6539c63e48838a4a0a3242ac5251d0d21162918e2e8fb3539c146950919091ee674285d11b211ebe75c8cfe8e471c8c80d46818d0210ba3d4c77702465dea21ac4892fce10d2237c37105b110d621a846f0a461494715446f886a1ea4237847717551ea621a85970022034c2d1891910f212543bc87a5817e426a3b9ca9b0a0d197632e87288b23554c5b0443589125f9c3b9859106ff11dc2b58011158610d41bf87788ee71224bf380110b22122406987730ad6161c2d0891910f200440698779017e547c66985250a5a42823bcd55316b91dce3578747a1161c761b8908c87032d9c1c08eba8d5f02fc0628b668d5321e4aa98c708d031a04189459189121644467469988fe2c5a346c1c311a906ee0dd96de8c173154337447b95a211ea2f8c321165d175e5568ad2853b0a7455545cb86622b022dcc8050b9516661a389e880cb0044032456387e65292288c24b286d142e19489ec8a0b179c52a44e58cee1ee2263c6df2c5112be1928a12895b0f642dc446b80222d6a220c68306660da4230855510221ac427b87e32ced10d65418bce885b0ca442a891886d30ccc23088128187382423a8df8817356fcabe80c301721a3434c8440861f0aac34295f485b70ad4a73869d0a964f6a163d6351c02385465682c18b0e3ca215fc56f0b46245c48c897910f232ac15f8e032a5a36c215fd553192650ec657428d99a624ac742421b851a086a138c3330ee62042120c5250b0e23ea0f3cbc916de1b645e740758db2382201cc42d03cd0046244803904960cb41a4837303ba01d4ade801126a25abc4b182c10176263c4b7815b0b26261496384a7057e0902008c0752b7a122401c8349049607741968011132e1aec06580c91e56337c10a85930a1e2a1c4ea827104960cb41a483730b321f74257401180ea122401c80110d5e263a120c7790a225dac4414075891200e4125832d06920dcc0ee8075058e0de405d8a5702762a1435a85bf04820afc0db830f05b90b1e01c80750912092c196834906e6077416382db2bd2594c21a8a570a42056c4b7895f0bad0b6e244803904960cb41a4837305d60b1e01c807509120cb41a481dd14fe158c16383490496164c44486f315090b1e01c848904960d240ee96392a6501d624480390b2e092c03a8b088023092c196834906e607744e782e50ac611ac1a4824b0b2600443ee8888836b07740da4271894e164c320831304e2211473b97b884df13745cd42098a5a4f3201cc48900720944104852d23d601d4244803904a20cb41a5837305b60b94561420989120d2c00f803904a20b6c4b18597065a0dcc17280750b2615bc5d9820904de00dc16386bb092a2e3c8f342c782fe0cb4128896302b60dcc17284a719be139403b9537138e1c9c24a8ae7262d09be104817f00ea122401c8251065a0d2c1b982db05ca2ecc4b18593094e4d044168ac70e3a2a2c3bd826f07361ddc2be821709aa182c05981150c7215bc0a9887b10921f445e5420980ea122401c8251065a0d2c1b982db05ca2ecc00f89630b2e0c242c9856f02c604e410482c708da2e3c35d8af484130944196834b06e60b942c99341158e1c741049643092a1caa163cbb30b46246c4398163024e0da416389b723522dd43c28b6a86d32edcb848b5085b7122401c8251065a0d2c1b98593094e007c16d852d06d204ecb96850b13d605fc3d787b7057e0eb40928aaf272a16fc3a3436989120b6c01c82510a5a1aa425642db80ea12242b780391d36165c16d8bb30a0a4d441b485870b3e24649498bcd098e2f2a282c597091200e416d8251095b0cb4b9942db84a20cb41a583730b26129c4e7852f05b62c8c28287db15dd0b6e29784a70b9e170c32d82db15f618b4256450596464c1c3ed8506840b4a4c10244c7aa122e0a1c7cb7516ee54245b443818a4a2f8a1b4cbe317ca379c5c642c7868625ca150c34b14c1060eb7f8c8680730a8485a807509120da40c19351007214b4163815b2e1a1d4a163c2a12e5a060a0ddd0b528be0b1c28640398b2e19bc04d8038830701d424490b50b2e5b7cb1e8183037614b4314803988f6126c01c9243207a0f4492c4369a16a14bcb6f94310f520b8c03c979c8613540457f42a18b2e01d4244832d0fb20c2415095bd09322b4c1b48acf12220e04b969732870351a40bf838f07010da61a684c685430c24244832d2df61f6403a830909120da426386f7159e1e94150946913162dba150c52d094e2cec673976b05360a849618056898f16449a88c31105d102e6ee8b7887ff14148c7430989120dc43ec8bd1061214b4337809b18a50c263ec848906d62f4403a83710612026ca348bad094e05e42f8840b07fe48245698ce718b6294c66643098912131c1844bd180ea2d1a5d6c6e1008a005c5434b3586e2483a3ecc7d90912273c37b80750f4a2cd46308b3b8b2e2c2624c8ad323cd1f6603a8489139e1bdc1b8836b0b2e14bc184809b166a3184584430980ea2b3c244832d0b2e) (q (ReplayFast.packedGroup 6 0x1d3c13786b10b0e14642b5859b123221e448b89792b7652fc4d482f1022a52f416d876913225f9c67e4769afce3692358c5870a3215ac2cd891712f251443588b930b0e14644668f2517051ac62c385190b36245c4bc9451123221e43588f25071e26445b482df085a0bc4a5e97e716e910b60aa81150eea26b21c7c7fd065a2dcc5c38b0523aa0b7cb058bdb0ef6521c3b481bf0fd201e4993426f8e9e0384137847508ee10b45ee426f81c2161c28c856b0b36245c4bc945112321d3c196838f0f5e092c137888912d623523d7c56b0d6218cc6f589911a1d1ac65cb899116d50e3e070874f071e1ac4466863313523642358c0e10e9e0e3c28c86b10b0e15ac2cd891910f252fc31989a9022a174c3d789951b4d1ac62c385190ad6166c48c8879122e25e42c395bb0c660bc4a5e88231d461b646a7438f8b0e14642b5859b12320cb41c7824b119a21aa1c7c5870a3215ac2cd891712f22464792838f05c61ac45ee899116ed1ac694989ef147e2e1a1c7d2930d62225c1c7474f9d361d3c07085190b0e15ac2cf891908ee21a45e6474f9d3603842c385190ad6166c48b897928a22464128832d06961d3c44188f504dd23ee0ee94bd103a0bc436881b1048a1a1454248f5922e25e4a2888f49107161c28c856b0b36245c4bc9451110623d64448a6111ab18cc4d48d5e9113245c4bc9451123221e4add863305e252f46f64883a8a214642c38b6b160a3c945cc8a6116f51d3e196874f03ba13ec44186b50b7e14840db896e91070774128832d1e562a1415e96fa90d73c943e9c4dd17151d3e07082510b0e14642b5859b1232245c4bc83790e9e21e4add863305e252f4742474fa5260cb41c782df040a1ac65bb8b0517c10e3e28c8587071e2c147928b8881c303045e2806501c22f144c6891d10ce246443c8bc508ee019407f95530fa51aa617087692d3e5e1c28a871121c51a963a08dba8d1f04bc3c489b08aff1e440d34007a736001c35886a50a29152e2b5854b144e246443c955314aa32ac49f8cec8a97252c74b442d885a289a235c51f0f06475221ac8c52ba503060608488858351f46b240c1886a273c00882c1018211ac5e18e65199612042b7951f017a21f4433952b188511ae21a82c10182152c2eb858708d60044a908cc088d711ac48597e71781152e16080c11c9110d616080c10ade26121c0cbbd2a3e331a1bfcbbd1cc21a84663437da5b60e1a1bdc11505b71dd476442c78ba235ea160c435049e004406980c117725e0466042bfa8fa2e0215ac37d0b450866a3e8d8282a715fcaa688288183030410c81530bad086606084352a320862146c2b511120a3215acb5d19aa34246684153960210d2060d829057e175c15a82bf0b2e0b040a981672fce0b1c060856b2a42554c2a5887d10f223d448c84450b461a5c54142c78b0e54820a9c2c1056a165c0b397e70022164c21a83550ad60b1c3578cef0ba260b46488919123a246c43c886710e6054c08a8db9094e15fc3ba84d11a7614b465f42c7931a247443380110ad602fc07d80d92e5a334c1208c9685830ad415f86a905822e9c561837a85835f9c008856b05820e0215ac2bf002215ac15a82c701820b6ca9095530a96161c43e874f1d4d0b1e00882bf056a21ac1bf82c70c6632ba1bfc0110ad61a3c4c6891910f223cc1bf863314ae02fca5f8443022a0e14297953a86ff004455542b595320dfc15a85870d5e0b6c5f242b5856a0dec5ee437f96ca0dfc5b3486b857e165c00880d310d6220c06097609107220c444c5251d7521ae00880d30b2e21ac3d2c4990f4921ae54c838116ca0dfe2c38970857f0afc1bf8a9f111211dc4b942bf90d62a7c435801111f615ac4cb82be90d7004447d856b11aa2a2c43591bf12322b3c2d0486b886a2354008886b14fe00442b585870b42246443c8ad115a74db452b4ad1a8fa2d5246ac01111aa2b3e2c3886a91ab15ac2d0891910f2554c46a98090701235656788d50a4a4db46764acf8ad62d5c12088829587161c70748fb91f6165c0b389978ffa164c2bf89972a061a940eb48fb8b2e059c21a801110d615ac2c385a1123221e4aa988fa95830b8cb5783012dcd23ee43c824f002215aca3e896311f62d52557c6790d9121ae5578cd6857f0afc2928b1110d632aa557c92b1d112ab62c3833f097d26de18c93a505f226da555ccd50d26334254dc34f270d1ba6a1794888cbb1ba432e41b5800a06d2545cca5153e24ac7064a838a4a3a9252bd47d2aa6323a52ad47d2aa63232529c879123260b2509d47d2aa632424f6d757005127a60e496f2938f56fcaa98cf0901b54fc41e8d87022a20324dbd553018a5d2211dc23b2a3d265e19787fd0b260d2c25389110afe4b8c40985670d4a10bc05680af2e5a45d24c7d47d1905261600885d717723304725837d305910d62448435177200440698cc1017a1d1a4b4d47d19e912567258ddd1b7d10d64b4849508ee10d44b9c92b179925a624a888988ee1aa60088b5c85b715ac16d468f939e00446758d0919e1125600884350ad6122424a8b6f0432273c3548d5311121a3c63e495f8a4a34d2354c495002215ac2c385a10d52246224ac495086a086424489cf12be004466b95071d1112562b5834512d210d410c8489139e257c4c680110696034c24a80bf01b2088cb9683092101) (ReplayFast.packedGroup 6 0x1cec778831303d258bc24c43ff865a293a151c7410be106fe198835105c2099ca6d9787054a5a84b4f829d0a2a06fa146c585148109be1ac8901292d05ae198960a804b60a401240b98dd64eccadc4025891200942ca80c1017209bc0b588cf0046161428c828d01a611dc2cb87a4851b15ac23b859d123221e40698359017e2b4c84d8eab1e0905ae24480250b2a233c01280b90b2a09bc1ff8359018205ac14695c926821b9c371918905460cac24ec221015702ac0f48499a9d6525a146c26f017211dc146416b8ad6009405c859504de0ffc28c84770b0a167448c87ff093212740b585990cfe128c11689628947562437a862f0039127628c859508ee1ffcae486e32312177c151832b141a0b7c2cc82672ea63aac0f49255015e028a151c56b0a3211dc2c2859d12324a4c43c82a282d74a4c43c856b02d5126606b802487ff0304467802284df122401288bf04dd0b56097878905a909be05c859704de1264032851908ee00942ca83ff10ba49543ee920888eb0cb40c882df29510ffe2ca835900ca16142b5851908ee167448c887926da3a147408445189909be19680b900ca14640128251149e4624708826e85d74624a4b8127059653ac55e814d019e5b4a137d1890ef609442b580650a3211dc2c2859d123a219c48c8879122e22d42ca8359017e56eca5f936d1b720bc417987b9056e28346ea40b9817215ac13785190b0a167c48c88790ef105ae52b947d02d655f2151c56b0fb2295a05cc2a305d62e8c012834d06621ffc2b580c10b2e2f142c285190b3e246494980b908ea0774125851112d65b04b748291098e594c10984990bae286432c865314d6127446d83fe88eb030401280b9069a11d40138583231111d60608025017215ac5e285190b0a167c48d884910e624649498917116a11d40979189093a1dec15c814d0892071c172828b242512765a789ef169511d65cd89ef172d02e62ca856b178a14642c2859f123621244398919252621e448b8905116a0d34198825114c25724b949341231218ac3bd93bb0f7e3bc43968b93025e0ae40a684ef09e605b402d84a30c42112405c8b4e889306940e391cd16e90bae06082eb0bea0a4c5be42eb818200941518bc5117e15ac28c85850b3e2464949887905d654fc5c589ef170d0bae196851904a25ca48c48e1105d50a8e01287ff089221fc151848887134a4c43c89e483231ffc198960b03be0d4c13396a1032606442ef87112c4a0e24a4b42a3804a112419882df149e09bc1a980c1054646242c180d68547009419882df149e15ac28c85850b3e246413383530ffe1654b08960b0eb2258c0ff81fb054a0a8c26284cb093a11b4a558bdd17c211145a7444981822f142b585850a32167c48c88792a7e2e0a222c91b109224744258649256a2c7c8e64025804a03041ad84450bea11dcbfb95c6888b03040128bc50ad6110e2c2851914450e3e1338351137e077c19896a10d510a9e1868303054d0b6e13288f084df03045e241bf945606fa058c2fb04f9009624480250161091e09795ea8163030412380b10d5e09bc16d8a27123221e4bf389c685b75f9c011426f8d5e11dc16d826f1222271a16dc4770ad6284c137c8791232289c4a040b1848e11dc2b580650b0a14642ce8919123a21e443380b1017e4db4a9597e718d502c62b5824700ca146423b85850b3a2474433891910f2245c45a80b104de31a4add82f105e6502c60e40b1816215ac12380650a3211dc2c2859d123221e406082db06f652fa16dc56b00ca146423b85850b3a2474433859714ee09be04480bf01fd02c62b5824700ca146423b85850b3a246443c8917116a0cb4058826f05b60b7c1338c65011228ea16dd5bb26da0bc4179940b1bdd09be9b68b12848f15ac0608bc5144e246443c92932aa62d9c1378bdf13de2f9412397e717c5091e0608bc5144e246c4248873122e22d428c8247173a04bc3c482b9029a47340e38b50848f03045e28a27123221e4a3e8b8d04de2f7c123891d109623344e88a01296d09be513891910f251f45c68917116a09441a58a6117c63a6c1968be509ba08145bc82df16a21a3c5ce40e18f2a537a012c26f004a038428c85870ad6167c48c887905b611dc3bc42db81c20094069838f05b5109619785870a32167c48d88490f065c8c3e7438f8a3215ac2c3859f122e25e405f9521123221e4add82f1297a426c8508ed11f720224bf38bf285b715ac2c385190b3e246443c85190b0e3c94aa9891116a909be01280e10a32161c2b5859f123209bc23b887910d2554c5b2426f81c215ac2c385190b3e245c4bc9451004a0304137856b0b0e14642cf891712f2514448c887915a656eca5f86332a420bc408a8c9f297a174c2a5426f8ad6167c48c887912263aec568893f16c9009607085190ad61d3c137802508ea11dc5138917123225e443c945128fa2e5c5c388cd071d0096070826f0e9e0d2c35882db03ba26fc2c385190ad6166c48e8867123223cc43c8917120a25e42cb80bf2b7652fc4d482f1022e046c41188210da2185c224849901b203a40758a8501f21a14044808b010204fc22284430a9a109401284ed231e0e9c41c88e1148620da16dc0e10e9e09bc35885870a3215ac2cd891712f2514448c887905b656ec17894bd0ed22644bf38d0c8ed35f9c6f442db81c2)))) (q (q (ReplayFast.packedGroup 6 0xa3448b89050b2a065442e877b09de1284279834d1e0a035c17287c5123621cc48c9293116a0cac13a957d124a52ac2f5875504ba254437c877b029a44cc14582b9056e01fc02e945318a618841a081ae832b009401385970182004c6df81950a3215bc146891b10e604bc0a6891925262494abe85eb10f220f408b95bf006a212448b88b50406091c05a8081183e30fc4ec88430d0e1e243a191cd0b82185415c4203977e2ef45a287891d6106562cb80c1002615bc1468919004a019c013818d1b7e04bc48d884910e6245c45a859506560d3428c95c926821b9c8c482210ef60c34a558371029a0ae4896815b05d611245a2418d804e00940608195031a17d20cac19500ce16541014195804a009c0608597002615bc146891910f20afc2b7828d123621cc28c82931aaa04bcaf58c06831b14642c282931aaa35942b7831b140d030e2f9818c804f019c01280c1032a08641608a271246213c1b2802704e237f4b088dff0b2a0d4c61080c3088909c634180d723121b9c3d685df09ee09c2160c5f5004f1ffc199960b004e0b7c8c4867f0f66177c23082710c0659ea10cc19500ce165401280c1040658442b78e450b0a1464146891910f20b0410c947d063612fc19e8cf52b920e0c6c04203919e019a0cac4890ade019c01280c100460a3448c81950656099c16f88792956152c195826706a611d4b50877714e5065603396110b2a15bc060802500460a3448c887906a60864a3e8d85032a36045c08481088a301a0cac879032a320caff8b80832b46242ca93410dc6177c1ff825122da0b2c0ca8b81180e525c49496ea80cf080c01280c11cb20b1c70180671cca14642e48bc2858f030401282031cb20b1c6e5812f0a32289c48d8873178657ac62142c7840600940608067058e0cbc3fe83471cb215bc513891910f251f41c08d86858f030401282031cb239ac2b6828d123221e49498925107a51f43a081151d92361a101c067058e080c01280c10bea1464070838f9b8a36c42e48b9081c314642c383430f2a03842a191ac870717245c04203871e0f9c16383830ffa019c1a884250666099cb0582e104051096012856f051a24644918879109e0b04bd28d7a87cf0b1c1c18025018224442b7828d084a4b74160438f804a030472242c787065f9c163856f004a12521bfc0bd03ed0b1e1f3838300ce5f9c2b7802506fe0d2c19787fd058e0e0616f82672c16080ebbf87750cf60a941019302858f0a3448c887904320afc24082c686ff15bc513891910f251f46c0837f071e0e021bfca27122e25e42c3837f1cc223345828d2a87cf030403380251ca60e0c1f397e71ca90f9e2b785870a4a57742cf8d7d122e25e44498d27119a2f14a918cc2870715bc060802500ce008c146891712f25144491884f1232146421a8443070636c41f38dc488870d947004383a52621e41c18893070e0f9c1608d131946099c43f8331000a0e221c1c3831bf910d6060802500ce008c146891712f2514448c929310f210d46e48dc52b7e2434abe8893016632543428acb1a0510d601280670182008c146891910f2245c4bc84351cc651f42a588931b0a233469644358696009414689192526245c4bc843511260e1c22184990a230cac2764499a526009421a838710f2263c196896904961372221c28d123224fc146891910f2245c4bc85190b0e08644c795dd19ea092c47d443590f20e04a3e832d112e3602070d451025e0382212c4250a320a3475689230f06213cbd28d82884b35f472a83171559019e2b780c1004a109403387fd063610d428c828d1232248c43c88a1109e4a0ca3e8a0f022a16ac6c38dcb06665dfcbf4877504ce582c3428ccb2e9a0aaa21ace59067e2b8c4888d7c80cf0c6c2218066837f1dbc0df4067957e396472b8587067e20fc4ed80671b823b1c6f89779014a23142f5867312f25fec3c68793034d019e41f8e5513b635f43b7833f037e330c21a89792ff61dec75785130a4627f403344258ade109428a8025051a246443c849912225f9c16044998a2a0a3448c929310f2245c4bc8425004a12642888e031c0251444928db10e8206fc2b542db8fee0d148ea88c10f161e4416d451186962984195828d123221e448b89790a9613b4adf858328a214422c1cb91017a32522a5ccc92a3e2f0224cc515051a246443c891712f2109401282c128fa361c6c294511aaa0de42a54425804a14542128911084a0a3448b891912f221e494984991c0637fc7008b052b7e55f468980b30d0a2aa42b5cca32bfe2e822a6c29d03c600a224cc28d123621244398919252621e448b88b512f2146424c8e691cd620f449281150e823b246e5812f0f12053415c87d1038e305224cd29310f2514424c94bd160a0bc40aa8157022a02cc2a68dc91a5a23345948bc08a9b06c449286850e823b246818aa9192a57fc5c844998656399c44b8dc6884b1534146891910f208641608425093115361468917123225e443c9293043251f46c38d85160a0ca46b2947d02ae361467a80b32afa1a14565854b931e57fc15f4515804a030472c8dfb018200942cb85151caa5f9c00945158b0e1494a9695dd0b3e37046be891904ce0b7c19594ab1222395a288c80d04a2332caff8bc289db0b8451f4499a8fa361a23bc11d2df907a606b86e32b9246241ac87ff0e6a) (q (ReplayFast.packedGroup 6 0xffc16f835904a20dd43bd802700ca004428c86bb0b2e0a0c8fa91dd23d614fc24683912566479c8eb89dd005d127624e80268bdf462406b86e30fc61acc315832b0b2a0d643ff86830cf60dca24ed1890b2a028c3ff80d7093a17bcac4867d262e08da24ed18901ae1654051832b06b21ffc371849d014f035c3ff859912c6029c75586be893b12743f186072df61a0e2be9317094e1ddc1cd966328321352331c48d0cc5181e19580a32312035c371849d0c5616541b886070cf73aac33d449d8c560d6424e467b8ffe4c5c3d587e3085610ec3bb9763019917be251867f0b31174ea918aa28147009c06b859510ba174c15095890cfa17141ac87ff1e0a181cae094ef2d720b944e780a2830751a4b2240a38b2e004c28c85850ede5efc0c180b3128e0aa408a80a30992260cb9b89c508da60e22e9c0270b2a217406b83591e0a181c12a82d386b23c1406b859510ba1e7c9a682e506563aac134843b300a12d4169451786b2035c8c495890c56078411045118a2e1a22081c3450ade46b4a60878b0f221b6c08144998b261ac4401893a884f15f453183912566158424c84d484774a4c43c83292b7e20f440580b3022a1a144a642058a32165cadf80b32566063e29f91ea80e701cc03341038b0e15bc2cf891910f2548c9b6818e80e760a403986ab040a10c42cb81030a3201940098427047612be5e685230f1e2eaa11dc1d5064a0d142c387f70dfa15bca9280bd047621dc43e84af02e225e44518821172a07c430b87330db617bc41a893d0d3e5a343e485d2884f335429186d882070d142c387f70dfa15bca6091d50b3e1b6c36e891910f24a4c08180650a22269c5e68b5d065206c4adf883d10121a6c05b81170e5e23c447788bb084e42a2288c5870ade167c48c929310f2548c33d832910121cbc0c741038ade0d14a6086dd0db6475437e87830f161e542888bcd0206063a288c5870ade167c48c86fd2a4614440c78e0d05423a120c7c5870ade167c48c929329821fdc19481b1101221b40c7451190f219ec3418ca50a22325a102cbcf1c1e60ac74487310a320812398d82b1d122f3c2cb80650026335ca9282db90f224642f9878f1c5d08161958585144e548c48c891b19ae21cc128820505be375c1238c4e80e7244416d83450b2e01cc39885190a4a148c009856f0e8a26545d5840917951d16740878f1c511cc62c3856f2982548c0f3407385b6165c03985190a4601940098cd50db31e3c6594073868a161c2b794c10b3e1b6448b8e091d0233444bc832b00220194582807285b72f3c741848105b63a242c082f519ae0754a9284af10f21a1448c957b0e5b21542d142db979e120419495f919ae01942c28519144e4bbcc188919123a1a143a0887911d656fc41e80b3022a599c1c28391189e1a647174103868a1fdc0ea83250ade5734a6091d50362245c48c89230db61e5434d88b910f221b416d810302a91bae0128d848da7148c2cf46bf8b92462235ecd4d28a2342a183d3e90242044499a41e9860e07a235bc1df29291ac62c9876f0a5e2b942538409146230e43f340738ade01cc73f828d01c224642768dd08d5f120469946ab8d6e5dfa354c30d066252ac600468f8b0e2f3a344c78323591a0eaff8cd28cf7549466a467581c237b2330ccf12a4a2f9232cc79d29d118be3b797648be7148c52c45d38e6205c42c388230dba069a2e4c7b30f5a121c21d45aba2c64bb447191a30b3b47c46a2900c8b374ffc2e192cc8b07071c856457188525df221dc3a526460e6c21d45158a9614522b5c301296108ce1198e06866f0cdc189454b8a962c641f3454b87a60f7c1f090228a8f484480b81c7236d146e81b9191079a40aa28ad817206913de028839e870315c45344099a1ee026486d81431f8909c6006812484c30e041b241e984e20ccc06b82610dce07a227ac83512a21d5a141d1b12a1647ea0cac11d032a052a08fc11f050511069b48756803b0b7c13396ef0cd25594312801c8503129c58e4195835e065443741ed86760c641ae81ed118d09f613e8a910d561af43af86551029039e3c085df01cd07b608e825f03d909fe28d8a6484fb0794548873f0ee21bbc40a4277874a119c1ce842b005107ce43c981302a2151c13b41ed916221e40aa815104fa0a042a381ef03da07ca073c0e70ca9098650f8440823f047c2e0874504c209fa25fc31b2d9e4a344b644a1867e35fa0a9c4a702a5108e19a88290d5a1d420ecc4230da61a240ec867482df05bc0b888b889330454a2e4495905e20b48c0862b2b121efc27a954288ef0ccc3d344618aee1342224c6610d6a1caa222c3291385110e0ee834904a20cb435c8ef119be5e4215fc571057d10d613382aa884b0cd435f85f9102d0f9e914924f07b640da1c7c2ef15360bb21c1d793164229ea1c0c6491dc50bae20f8627082d0b1e95783b485833044186888e857f0cf452842198e965cf2101d547136107a68c481e90f7d06be23b947c832b150c4284027831a24440128e4d004a019c01385970182004c28c8195035e15b4146891b10e6248c4278ec71742091c61041af8a3216146e48db11a860c74491884f12da340cae4838e832b165c06080130a32009c012856f051a246c4398dbf032a2f041238c40832b165c0608013004a019c013818d1b7e04bc2c285190ade) (ReplayFast.packedGroup 6 0x354c07081bf1a1d04ae2cb812b0a32148c00984091a2d04ae2b7812b0b46167c24085871a9904ae48c88792a4a31c2053c027037601cc01785970146273c2ca88dd002614642c2885d0f3e1dec9a094ef014e2dcc5b58b77144e04bc48b8919120a4a4c2be84ef070e127c5a98a3d0de9029e2cb80a3139e165446e80130a3221743cf834b05ca0cac1b9934129de5ae49a687ff0156246443c80a7157216d437a830d08522bf40c197bf0166081cadf82d91801029e2cb80a3139e165446e80130a3202ac48c887910ba1e7c9a08d370b361bd4adf84290255028e051806701460cac05382050372019412a856f144e09e448c826705be52ac17a8b7684ab0194102832b0156246412a8d5101c2343413382df29560bd46a7425592362124439891d1096226c433891712f22464032832b05ea095413382df2956354c6a58c010902017a12ac6bd090207a4070805f17f107a66888247180506e60dc81e8840b149428c8d3e83d3029c1958b53178a15bc513832504f2246413382df10f252ac0aa837b16ed06e6053832b0156245c48c897910f206e42b7952518fa0ab4639826705be52f4a5582f1085a31ea0dcd52518f102ae2d18481144e34f2053c9110155028e01385950b2e23740558013014e06e428c85850b2a23743ff832b0696165c6a78a27122e246c48288731092028c687826708ea5a843bb84a31029028e2be84272cfa36ec24f81150e82028c2b340a78b2e004c0538b7316ea2ddc5a9856f06fa607a053c5970026029c0dcc56d051a214c48c40ab8022257c5b780a70d5e168c48c891d10f24a4c47595252b7e20f4abe892518f231dc05981150d0a1d043c79667115a31ba053cd4b1a9e06e463d4073840a00bc0dd8cf70b2e009c12a832b03d216549a086e723120d6415080130442146405386bb07fe0b7c9dd87bf0e7201cc6008b771a1e091c9988a2680e7009c2cb856d051a01cc48c40a78b2a4d0437180a701550a8600885ee84ab17a415086b305a5081601781bb19ee019c2cb982b04aa0db40098585040a2ddc6a98d4f0a32038468782df0ade289ca9185111232246c63d82f110f221cc35d825102ae055436f80b3022a166495986a90a7e026c53895ea840b15b42cb982b06da004c12a828d123221e420586bb04a20812205c56d051a246494988790a32161441e8925022a1d0476482792a460ab21b6d82b04aa164c008836d16ee354c6a788d118f50db62b680110f1e21d401b93172cc6166459342ad98fa31e46ee8c6c84f32dd42058b6a84ab165cc15849900260a8469b856d05ca0a3448c9293124a1d0411d41bb805e60a468a4025804a36020c6c593262d05fe2928c8c80df1e0c3ca8d5c805f00bc5c1817f005e01bc0c681bb04aa019401395bd144e246494988791b22009c008859710810956196859529de4d3442e859506b21ffcb1681e104f106ee017806f02fe0194013818d144e1464008825123121dec0dd8d8f004e1aec28c8597123621243e886390e56123429f851923d506ee128832d149e28d43ee809b306e5bac0458c0482ff00bc5c1806f004e1654017848902fe237464295251b2221e448c85f30f1e35ba0c6c02f3052359a0bfc597031a2374009858502071464a918c8480df00bcc14806f02fe01940818b8d0ade11ac5c4410380ca040c6c98345037606f62b78994837706ec6d2410380ca364c1a281bd068a1bf40338519305606ec0818daa837b35ac0ddc56f0a2106e62408a532a4905fe037802f1706364c2c3817e8333548c647417f990a1a846c7406f805e01bc0bf81992b7a019a0ccc0651b2215b4146891712f206640cd8d93132236320cdc4811b1905fec14802f1ace5f9c0bf4199971a224c5c3417f805e01bc03398291ace05fc1718255181206642d591f1038a27a20ccc5970fc21f948f585230a3235bcbb5801282ff01bc12a91d080df60a40178d6700de09440338a35013630246b7808f201901bec14802f1ace01bcc15806682f32e0c23e8d6e80df60a40178d670b2e066c009806f001a05fc0bc82e306e206e455e898b27b2531c89691dd09d247ea0bcc00d1812145c42c9327037a41ccb5287ef098214ec04d89cb1add01be2cb819b002600bc28c98291ace01bc1718371033230248f591630fca28bc8f881a313d101be0178199181206ec04d80930cce01bc0bc41bb805e30242cb819b00261464907853b1c6635ba0cdd829005e359c1a580c1003e135428981bb001e05fc303972d06da0dc457f8c0913165f3c139819b2db6026c333848d145a2c1a0cdc00522de066a0ddc4d50a2600bc24e815b0b7a06ec49481991812015c33387db0cb60ab4286449d8b2660a40178d670696058c24e837127022bfc0cc96db18111356c14802f1ace135430383710a5e47aa303c17f305200bc6b3834b15fe302428bc51711c6026c33381788a2f0b649768c5289ab60a40178d670a2e056c2de82e306e2540449484d48b7b164c01789290332302459582d88a2f164cc14802f1ace0d2c0b1972d093a0dc49c0830909ab0664604915f0fca015a24ed829005e359c1a5859302c604e4b96802f0612066404982d91811028e2b080a2884f04bc3c484ee850756fcabe80b30b79028e2be871709a901ce43c857d06521114213853e805f01cc8c48489093a0044051832b0a2e))) (q (ReplayFast.packedGroup 6 0x2714053839b159a07f42d089cb0a76246411d8c32805709d4009801d0b2e0b94091814b0ede05841958269027a2444055826b00b200ac2e2839b037259bc83786652a3900ae186864106aa00acbdf86c7259a173412487c30fd21fac29d871a80b30164011402b861a19041aa855d0852275401e810f0056092445587e8815759d405581b92cdd05862cb8167003a09d44aa801280b302cc2c2851900b1052e3b783550b2614bc2048307006e1904147931682471dbc1ce890f02465d8c29d849b1be904f6195835504ce391c76482a52f0e153209cc3332abd04de3b6865501ad04c61e592448257410c7ec84e9205904862aa94d281575bbcb3a40a7a6e63122015c65f285618a4124401d84ea004c00e802b0b2e093c0b3402b804e00ac13a8013003a57242cb816712c613643de82750026165c28c9661031e0156246865d090e198c353401d804e165c00e816700aa00ac28c8b34803b165c0b3827500260d5402a801d04560cacb29824b0a26244411a80d7046200ac0ad837127d23b1432087a9014e16140cb9208814f13643de85970a7e11b420683f5015618dc34280a6803b007401340eb98a6418c16c401d80aa00ac26c827500260d542cb801d01ae462411686ef04420cac0b3401d80aa00ac13a801306aa165c00e81630aba157c075816704ce0cac1148ec481d7161413a80130b2e059c12589110a3203ac0598059832e168c02c891881d7165cbdf8685015611b49a9847a815714642d18919252655f428c85a3123a212c48c8879122e25e433094510cea306ca5b8dea803b02ac09b826700aa00ac13a801306aa165c0b3832b04960dc400e85190dd203ac8bf9405053a166415284c51f2103ae1aa826726fe04c409b857d1222081438881230f5241e4363800504ee08a42368c53024102ae01580550b2e059c1b88519241e00ac26c859702ce0cac02a82750026092c1b88269027a01e4ba78abd29d60334a32891106aa144c29f825508da10342d18c53122e24644e280ab12f221e418681390492547c368812a80ab122401584d904ea004c1aa832b00aa05840759341231208e4377822081d70cac13a801306aa01540ad837301d607742638a15042609d4009802701962ac2075c911065609d4009835500aa056c075837312c64fa4320802b0b0a14640a581978376174c0708b928297009c015851902464fa426c87bd04ea004c2cb85a304de24640a580b300b30a8402c414b8a7e0e742be81230296100423182770ae237d20a5c12306aa0a6414281970e924dfc3634055865609d4009835506e6258c01584d900aa1ffc2ca93412312525c0f486ef0ef659340938abd2dd24eec0ce82ab022a14640a5858510de21cc482891b09de150c2cf4055804e09d4009835506560dcc02a81dd098e1b04b29865080ab2444195827500260d541b98963005601540b1855d0b0a14640f1846d08f606ec2e993532d020384059868518a22e6a0f1c51904ea004c2cb85a3123621cc0f1807f01365d6c0a793532f7e045413c8b0c83c714642d1891925260904c02953303c60334091888a80b321e42b780588543246443c891712f215bca8f95bf193e514467842418b2e5c4cbdf856f0d0a55f412040558b0a136413a8013024e5194a758abd00aa0334b8984bd0ade167c48c891b10e6052c08a82a117c22e6c6ee8be485430e244ae82a084832f845cd824117c90a862be929310f20a0cb39838884df49c48869255228213a424d813f152507a6186826704dd04e659f945116a104ae5f9881d17ed048656280aba9562d3c43c82a080ab0c34480402b891200ac095848904ea004c015824f06560d542c980c10afa368c4b180ab01d203ac0ad812127d2026c320812303d20e7497287770ec60a2414c852126fe015401e81390e522234a5395368273093c1aa844d08b212cc99d83112e0102ae2be859306aa5cfc0558139013654cc18881e3262e2a1c091839d25ca1ddc3b182990a420154121844d27e21ca2150d52529562fd202cd5bf30262d92015c02b01820162015c02b00b32444011402b84ea004c150802b01d203ac090847b013609d4009903d02b64fa489d864102462592015c2a10b2610c4244832b04ea004c1aa85972e7e02ac01b809b0cde11ec98b903d24b2433c2158059150e00ac0f4839d163613e44e5922d24be490c2f3838b0c3a4f9a150c2750026165c15080e901d6126c090c52d2eda07a409042a189120cac13a80130b2e126c055c4a706aa5cfc09981390b2614b4055976b03d228749bf8763007a1b2c15d428f88562a1a090c121005109e62f6977c84ab0e441029353074a10a42ee977d0d8e37d42e185f7024604843b587112e15081e9e081b2840b078ca4a41e9894e5cba0ddce8309022f3a0dcc5c70b861f0a0c1d12d06e244ca095c073004502aebb6828f2ed5029e873803c81474bac3b94073b056009a017c39125665c0c6fa4013805e33dc0dd8073005e029c03380a31dae0cac2cb80ab16f22dcc5bb856d02562d4c0088013051a038448c84ed16d504ae76b8b770ada0e1c1938975250e23dc0aa828d022a18bc5e240ab81463b5c195812b0022019428c80ab122e246448e891b12f221e494988eb10e6060c276883d2b7e55f449286bd022a02cc342874103d257f4b3380e11a020e1434c8bf88307) (q (ReplayFast.packedGroup 6 0x15bca9f887901b7246406d41bb8b0e004c0dd8519004606f4291953f10f2231cbd28e2d00ab38341278054837b15bca9f887912322bac2d041bb8a261464291953f00462ed443d84a72ed622cc3a085f12a922e6a0dbc0c10146004401381bb0a32008c3c78844827b531c20a4123818204f405140c189125f9c24480a3036e01cc2b780c10b0e14640328027047254fc292887b10f222cc48c85a102462ecc5cc82a32ed506de244807309120cbc3fe80a30a2606dc2c3829300ca009c2c08239147206f211ccbc5047616ecc0a41bd894e04ec2c98567279a10a43db8ad8836f028c060c01110a9028e05181b7002212241ad856f037606f414980230182129c3c7852f0afa111448c85a3151a09ba116c01300ca092c1968a472b9906f60088293004603043c78eb91bce2f8c23e8e408377004474440bb9e5602ea0dbc1b70147161c05141b78022122475c8073037506d6008806700ca1a9495b41358ffa1b0c05dc34f03ba0cb45658313019603241368641166200a2051c56f1e16167a03ac1350c81007e0ee834f0176148412681dd069e02ec11681b7036a16fc10a40138022004c00f806700ea028c149953f004621e469b89190be608f2051c56f0146161c009953f10f224642cf8523052601d40088067003e2ddc5e2878f16d9028e008801f16f101d603a97e70482161c00f80132bba34d203ac013048209fc68a801f802609d400882410b0e0d14033827900ea0d2c0de80730146144c28c852300ca008c00f813d0afa129c13b897d10421dec3a989e70e8208e4716968d196508e66738d5b0da904f628c80230a461494008823900cd028e03a81bd00e60d2c12082790022019c00982690526008c2c984a70a5e3e44aa49317014610a48e28ae51462056c09e90d5044649b2134c58705265774a91806519a506f603a824104f2161c0098f0b2b96144c29281bd2fce09a42b680db81b616820dec1bd1cfd01d612082790022019c2c3801300ea3c2c2f995cb0a321494147827faf4a09dc4634075848201d400942798482004c13c827f00e6004403385870ade3c2c146859f095e2f12147ce051c1637cc54f878f1c1909fe12080130ade0d145718ba284f309041a280130022079c5ca827712f901d61a2856f2a7e2b8c43b807517d109a60de8e808483004c008806704d22014120829300460b6ca9f426f8ada0044033868f052654fc2dc88790f1e24643698bb684d30044033848904d260ac744426984821224008801304de3a9c24085d104d109be120848900260044bf3826f1e161cb213bc8792a7d09be0088a6e84d3004413497e71d1109a60088e86848300445e7423d8f1e345a11dc8330e1908ce5cd8f271721065e5c596b31b0904f698b852f0852509431693c281b7065c23d40ab8d0a583a008c489046608ec00880db015625ac13740db8f8209ba055c0db015608ec119813d0b2a07741258011065a0d343ff80230b0a090442e80d7149615bc16687db047a25642d0859d123213746074241846602ac11d80110046161406d813d065a092c2b782690b42246448e891b10ce23ac4398849004e146426e832d1326369c6d582772d32357cb3e8dbb048204543a08d7707223c1a13bc1dd04965b041a68277181e02cca95426f865a264c0ee824b2d821ffc8c48957149509a600880230b0a15bc2d087d3123108ee11d801d0156036c13c826904de57e46424279803a02ac5c1426f803a3632134c01d1b2102ae2ca80ab11ba009a055c26901560a4c03240ab804e02ac06d8293004609e413740ab8b2a233c06d82691796379c0558bdc84ef0774196873d159508ce119823b937a009a119c02701b6004c11d82770466019401189cf04f354fc6f38879110224644bb85f304f224343c78cba84f31e3c71d42778476004c06d82330046273c137d53f10f224647408481305a3a1211dc01304d209bc06d80130526019411d953f1bce22045b18977070d09be00980db17ba02ac5f08269939e0a4c01140ab8156174212ac5251b4909060458d3b0c8e0fa413f423b9bce2f6a06dc07301b657244e7802304670a4c00940db80e6572400980d70da246243bd83210526008c0329351018254fc43c92871232036c6e9825f046617cc11cce2b0f1e3a12119cb7517c22d8c1a087f5161d036e00986571baa2f3466a80db1a6d08967f384e31f9e44640e3911080ab01543ad976a83e30754b93410790f621ccba340dda19a432c26f90c881b70d0412f83212a4a02f40ea887710fa50b445388a30a9e1fe43fd93a7044a07c406c80db01ba05b40d69497100e049c083422d849a19c2114c3752311087622485e8826f20ac09b4205867a08920f4c5130a9503f600280fc83c7004c67d41b981921ada061c43725c500ee01d80c2833711b42d0891910f24a4c1418444832f11b432785d6831f35d45d28d76816302c40f8416192fe283a0a5cb7f2a4a320209ec19b170504de06b962d0cee4e6a091c4811cfd043e3ae813681d70a7c10e40ab89022f32053c3570caa08b4b29402b8b4a1bc200ec27500260074015896b091100ae0158275002600742cb8a7f02cd0166bc983831642297c4da402b804e165c0b38161122200743b782750026165c19582e504d2048c320814b00461614015859510ba4d34a4b82332c8a035c1ba80eb0caa) (ReplayFast.packedGroup 6 0x35c31581bb06b216343ff8127025e058c6e283070872398c6f38d8d04ce16d2183cbc906b6331c06996b12f010c0e16288c685e30d6423b42db892a177c8c342d7867e54420d7c4a70ece20ecaf08712832b06542a081ae834f185c0d342a98ffe06448e7816a853b15ec4d942998ede4a52149d0bd292e01eea22807b28de589213cd1f51bca47c2122c54527ca280a0f1c53d091620ea0e7c1cf1356073c0cd92931e4e21e41ad85f5063a078c8c4877b107a249409797cb022a1d0414581a30a72134c3f8943f17d6257451741e392c232cc0e7835b0bea0cec18e8361119221cc097851d2dae2d720dec1bd039f073c4318cd4839f004c14941bd86b606f42fa8c570f2a325a0dec19b067e29341ad85f52dda1624a7088230ef61b4463882e106a2099c16b835b04b65d1446384ed0606056c122419b99b606f40e7827903c632a40cd87a319d6218c674827514221f14126c31d067e162405297792e7a0c4462b419b84f2078c6548d8d0f4633ac19f858f13b633a45b0883b17e2047413c982115c623242b98873198e5d1c245819a83c7059413c41cf84f2073c0b28ca8839f073c43c88c7250232720e7cc9d04f2336c0e78ce910c636340f18a8e839f20f40e7811d1b19073e41e8115193a336c0e78cc70ede57f465c8b61025e1474b6b88730497232494041e38ef61e548c48cea839f4db42c841bd8a7209e20cdc51d1971041e08e81071079043e29587a0814f09dc0be8298803b078c127802503c6093400e829d04960a4c1b882f12e49007600e830703360dc4178832b055209340de824f05b6043c0e7864901ae4624053917b0bfe4842183c2f106e20aa41959079049a093c16d876f1032073c186864924362bcc909401d822a06f4488801c837b092c149824f05b61a141938695037a0cbc99f42f186e2093c012824b04de4faca78824f05e20a4c16d83270d2a06f41978b2485e309bc1258a2884df004c0f441e3869a0bc418381e304dd0d36128834c83c7004c0f1831f02fa02f408e8151016321f443d88a3116602c21b3c0ff06ce05421a7c47918190d360128306868b3f54898814521b900ae980802a864f2a64a8682ad05261a5c16d401d8fbe0072188c6730e5e17ac2bf40118022253a186c01115390c1e0088b7085e3004463a42df8022121216dc01117a50b4e0088e9e8577004472f42b580223972156c01117750a960088528854700446e142a18022336214fc01119110a760088b84853300446cf429380222d7a147c01119c90a360088cce84ff004466242798022338213bc01119c509be0088bfe84db00445f742698022317a12ac011187509360088b4884830044616423d8022317211dc011090508e60088dce845b004462341e980222f1a0e7c01117a906f60088bd68377004472d41b78022362a0dac0111cf106c60088e36833700445ec4199802238e20c7c0111c4d05fe0088e1a82f300445d74161802235ca0a5c0111a3505260088cb6826b0c9459b4123917a19e4536410b8a6e134a081d63f075a1052070c06b2cb1036e0748710803f1ad400f40c18f624cba051c801100600f203ac28b231101ce05e80bf17d5019e033806f86ae461a033c7612a29019617f8ee680bf004473d40558a2a07a402a83e707ae48ba02ac3e32fd5009e18b8160804b0044085401d8022274a009c14900230074051801300220094244824f00be161c02a80db00ce009ca9195212aee14943428d8f269e05e2013c05509120d6c03785b900be161c008806701b60ca42b780270146004c2be878f1902148c2f9847d03622464c18868510f2142c3a081552b7e323408a80b31bba599c0328c7e80df017c2c380db004e028c0814065873a01d4b96405580be161c013848906b600940518013002201940338073033214642918525004635dc02a8daa80cb122401280a300e62e2a02fc0a30022364a013c48900be009c0518489004a004c22180650dd6038435d80bb1abd009e24480250026110c051801100be36ba012c0a3004e2014037858701b6030409180251916548c0e7818f0a26066a091c0c100de009c06d86330b0e15b405184812bf216844b88c83123224743428879252623ac41e95bf124a045405987412cce0e141c8814b0a461a645f340c1804e017c244406f8912009c0518011171a36a4afc8c9100bf019428c822c804f028c6c880c10b0e122405197e701b6009c02f817f0b76095202fc0c109125f9c06d80270b0e15bc0518013043e548c2cf8c8b191a247448d848110ce226c42588731092017c5f3402789120cbcbf380c10b0e15bc051801300ca092c01381350d86146403792bb0b3e46b40598a9481b7028c5c140c1891215bc051801300222e346d48daf01821204bf380670b460ad46d6891b1922212409a81b51ac103060088daf00ce148c28c85251af2366c1b78dac81470304051801302461f140db8587004e15bc0dd81bd0a32019401180db0afa1e3c28589190b4211f4659877d051e093c5608db31dfa30a206dc0c10146048c0db802703761464011856f0b0e144c2be850b01b5066e2be856f0722066c32741bd8146030409181b7004e06ec2b785870a26004c28c8023037a148ca9f811d13b621e44409691123225dc3a085a12afa11b4342878f173e15f4253824f13ce1c9c3728ae4837b))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c1b188c710f223144bc95bd02590bde18d833f06c623144bc88c71c5a00dc1ad857505ee0d9c2fa94512dda36cc68b887f2f9a35ba1b3c2c5031d0d861708baa825b0c6c01b833f031e0d6c5d58cb32a3e02f42a08151104204543bd83610bea1e0c0968e2a86c3163c98b84a70a5623e421592f5066f0e7428742f7867e38b44e48cb285c3066c1b2429198663c9c61341d1867e0c744e680a52e7a13ac16b81d12ef10996148927704ca49fa148c2910f8e1f349384291a4f21f2493142658f9649ba0e5ce31058a38f20c4c17f12f20d6c2a085751c42072c711818929c2387c3bd87830f0a17d40878db2839715d47108569122235b44fa83111341066e463887903335acc70b418986b604b64318d6f299e15ec431939b0ece14e409681891942557c18a858f173e20ec05e846d15920d9a0c4c53900ce0c3400594cf000e0cfc0c4819b113e2f220c4c53900ce0c34005955f062a27cc2a082d70ef60cfc1b088cb109629d42368436825b045408e84d109a632046b1833708aa2a5c6b6400b801604b4721819910c635e4190811d2fce533c9cd8df7197e1a145db80bd02a226e44d0412d833204b40b28df6825b002c5db85751ad235e40e58449251232fc096818883972edc6b48d790aea0b8461a809b011225147fe812d197d06265db833106ca231c46584ed22da137444d8db302f6348c0e58c34825b581c2ba97cd1af20cc40cc858f176e0d6c1948879252613b4b5995bf107a249440584491c4602cc08a87410d0a15dc29c95cf13320c3c090825903f60d54148827a801739040968df70312002c61a4189825a37dc0c4831b04ca0ed40a88e232b7a2edc05e8cbe84cb24446bc8189033215ec18d887d10f621e445188b3118e2edc1b082f905ee5f7c3a0880f10261a1419a837f197d062608e89111af104b60b2819880170fa41ad800b0f7a10d45db809b05da0622005c3e91c8615d401b8de71af2002c19e8d2310fe2edc4a28cbe80170fa47218e351bce147c2ba831d29da0d84b9e945b118a231c464874310f221cc41e81170236002caf58bb6801735e41578ab3006e04b45db9289016a32fc005816b04ca22ba1f4c35b068357642fa43378aaa570a124cff909c63f42003c8050dfa001c1b981650492201437e800706e6218c17342498492201437e800706e61d9c29c939b0e321fc2124c8050dfa001c1b9857b22f2201437e80070a720dca003c007066d036e06d8248866f5f9c0b3431187d232c20b9c58d026e05ca0e7d5bb176a05a45e44173892e2c0a09bcea10af2163403387a31b66087c4fc80d7231258b401194270ef619dc33f867d2a8604dc0b98a8f1add05ce10f962d0cfe19dc1ac835b15fa35243b78259098e0c4209bc57906b6035c368821f0f465ae41ac89f91d420c6c6d983410ffe095c09b81cf06ba231445393a701b2525ca758abd02225c2c0668469097205cc14890f282e726948a78c33135e2d0a09bd699066d019e033821f026d019e0b98df3186e218c2bd87a3088e27d46798b6d00ce31ba223ce9d0e9a125a003c539000d019e08e8317017a05444d0887d05f24a6422488a303ee019c3428765088d113686c839e88930cec19f8dbc85a300940bc407980f25d7c168961729e510de2c78b02886b10d4a498e34886b1e0c3c48dbc882b024c04d8071082910b63028177096e10a41cf442783d210046f383730dfa00920e6c17b039902c60be80b0865f0cbcb8841d18e5e19cc3c981d0881701dca634401802606da1b9c37302cd02be057831287ff02fc156827e86e7017c488837286fb4b4c2f84373863e3a6c11c828d036e0c9418f982b055a5c521b7c317017a07ca18fc025179104c61b7837302620df48164159a3da1c048f740b1863e02c40ac42ad817a031415643e983d602f4ab843e792ce0e26389805125290d0e0cc8149068622e419682512d290b0605f825484270cc410b82c104250c3e198949d14121d041874387a25e40440a1920486f71b041bd438387063f0486081c3216d0e0e1c18fbd038a3eea1c1c1c90b050df61b983c9207d0dee1c993ac86eb463c8dd8ca71fe50dce1b7813107be0f1c817413187c60f84098436f8a3646441f283cf247d0db61e582de85b3462416c87db00ad0d36198843486570aac13382ec864f0bfcb5b4307860e2a8431f864486231fac08687f0860f2a8418383d7077e40ba183d02307964882153c3350d5a176a0ddc1951bfa05940dd4195837606541538e63060e3984186c8630a6615ec25389a2860f0a9c73181bb032a0c1c732833f01a223144bc830d29c2150457189f313e23632186c1bb0ef61e1447c813b1b890c1e1538e63032a06ec091c57b0a56129c414815302462c72153c19503760b1446380d11d8e39949a88dc4832b0a9c732833f060e398c4ed8d8d17920cfc2ba9289198e0cc40ca8e611ca60c6c1b18c57118e1e542768dc4860f06547308bc90376218c6c68935113e331a153c1951cc2394c0dd87a306b2035c8c48dc50c561dec09782a712723632153c31b1792065473081bb0f463714729812f06761ffc09c8e63135e331c2da825d056e551450741959ca6576473283590a3e1f145e4835b01ae4624315877b060e06546c689111cc615d453394f5128a04543a08cc705520cc411082ed054d0c1eaec8e652312) (ReplayFast.packedGroup 6 0x232c42580971c56231c949890d124a21e4adf80b3107a0454abe8685031e02ac3a08035118a1fd40b786fd016e1a1c34285eb0e821d0c3ff86fd2cce4cd41ce812108da1b5c8c480d72c5a1704368867f046e08bc95a870926c21f348cc920f23d642e49ce40b786b215e42c687ff2cce0e6c229846708520b6a055c0c1067a002c050806706360d8c463929310f21bf40e7835b17520a4412c96f0812f063c060800b0dfa14e40b94067831e15ec4fa818f0016028403386fd06b6095c29c8e2b01820cf418d8363119221242d785132312035c3bd862b0fa218e49ff827880cf030419e800b01421bf41ad831b06c602dc03382572b7a066a033c06706b6063c050800b01820cf418d83631196212c04b8c3708da4744055857b101e4b8c14a82e8812f30dc236857b0b1a1bf49a895d7012e10e43d985f50da2095c38391eb0d0a203c8e892fb225a1384a4791dc816f002c0338e2b0142063c61b846d01820cf418d83631196212c36b88c711622314453858d0dfa0d6c4ce80c71b660d4c04b843908ee1b4412b8b5916fe1c2438391eb03aa4e9c0f980b703de18f434587cd040a018408f40c7831e031c1788b7e818f019c71580c1067a0c6c1b188c5116a063c1ad812305aa17d2033c067031d03060508b6d00161bf41ad82592de22fea005c00b018e063c06a80c101ee039c71e40f781ee030426c80d5031e03f40e5931c81fb030400580c701ce063a07bc0c10016031c050818f1a3a039e2958ea08183035405080e71a42031c0c7800b0142347475085130aea0304715848f16da0c6c1ad83592312035c3bd862b041e33cc4a28c6f0d762b841988d49044203f406c8bfb011203dc80d80b30b920bb207ed49715b607046db81fb00ae2fea073cbab018e063c005835b0bea38a47508513091e0cf406a831b0ffe0304715918901ae1b444b688c5118e22d443c80e703a60bec0ea813701fa502c6d985c902d602cc4d08d7681fb002c0c780c7091e0cf406080fd1c5504de65e80fdab7e502c05985c91b65039e19e80d50016231446488a710e6089c06c94971c5a049cadf80ef0299035606395bd01fa0cf406a8bb11972039c77640fd8016031c050818f02ea3472073c0c72b7a32e41b789111b1903560c7800b02ea031a005c0c7014204b40c78d231c7e2edc19e800b290232fc35580bd134235e2005c12d0142348c005818f1c860c0c98e40c785c2031c5da80a116da2ea40608e2b057e2d6419e821916fe15cc0968bb706b6261c98e8a09293a02cc463843d0e8221e441e8115061e0aa498882ed2401031e05082e116da0cf40c78bc9175252049d28b588183063c06087a31b66031c18d80a125320d6c4fc91890bea1dec097835d118e21e40cc8b6d04062d0a063c18f018202840638d1d0a7204da063c0d5031d03060968e2e8143030409680c71c860284b068bb6818f028409680c1176e02f43fe818f025a002c2c58a970f6a388c6bc87752efe1c4c2279316818303040c78e9d0142031c5e4960d1c79031e06080a1018e57e471640c7904a2ed2060c18f01420d5c2c68477105e20b431586ed06ca231c43c88a12aa603045d48b7f03da09f46d940c1863202f439f868503ee0be44d08d6e8143087c096818f06aa03045ac8bb70ffe3a745e489c106362ed43fa80e716fe21fcb748db304ba0cec76388c5118e22e443c92932b7e20f4793957d006a028434381db018d039e0968bb705ea063a060c355031e163c10f8cb3006e062474e89c1032a030443f82f71aee34241b28d6d118e21e494995bf107a55f449280b3022a1a143a0966703ca0e6c07340c1831206546d980fd1c560cecb5e9281118e231445a818f06aa270401b858f06b6068c2fa80c104d65a4c11a8641150e06e411f423584d600dc11a823e84d7063c1628d76846b077411a423f831e0b147104235add209ac61541a3806e35bcb74825d281503f66d9819506b6546406b85f5046a525c55e8d49292e049c0c783550b1e20b43bd833b006e077418d8363118a22d4be582b70346097411f96e901fa0b6460242359b66056c11a89e285eb27346f3833b1c561e8c6d94195831e0d544e097cd0aea38b20c4c12d0312390c56e825d032a35e4be6811d0ae60d9471188c7256e22c458a4195825a0624721803710fe112417a96bd1c450626096800b006e0c6c0c785752f9a35e443f8db30606283a096cbab025a32cc0c4833f1ddd06260ca8e2c825b065471680d1118e063c1ad812d1b6623144bc9451068104b619f818f06b604b4715836101a104b618b812d063a0624188833f031e5af41b18d6d06ce163c4cc8e2a86ff1aec5994367867e063c1ad8361918a231c4bc94bd06830b142fa412d868238ac18e8195025a063c1b2928f0397072c4634341831204b46c6831786620c7419f84ed22e506264ed833f304223140ca812d1c7a063c2c7831706b62b8c4d089430ad215040c480b305ae123c35d89990ef651b45708e2b251e17d428788f8862306545da89db062206545da899f031d0c465bf8195176a0c741ad85f50b124a3c7158331032a2ed44ce81d11b6613b4b0342f79972363443f8d1c832b0cfc17b8195062203444cd88c5130e06220cac18f025a0cfca408bb12d7a065217bc18f06b60bdc003848f1c56296c1a042f79c5204b619f836105ee)) (q (ReplayFast.packedGroup 6 0xdcc0f4801f01d101161698667000e1234248801d03d20b6c1bc832d2df6048405982c101120114803813103ba193407e853b013104c60f4840106960b0404481311fde42d4ac1945f20023f4c184900b09d2008a098c0890dfa0dcc2ba81c5017e04c426d82b1054501161698491091a007416d812101660d2c19696fb06f2199c1378405081e0fe4bcb89592c7a51a41688045042e1c3c16a85932fb210fc2df42d59ab65c2cb908162808b0274022819f0fce4e042e385c32e7e1f0a090c2d30922123400e826f03d2100416a88e500ce048417e42d584de07a416a822c85b709bc0f480d307fe08b40f4840105ab02247d797971ab6047482e40e781ce0dca169c49102cd08e611c81b50e960df2168d645292e01040229465158e085a164c5f5057f08dc82242b59f6607bc7da42a1a0520814819427fa09609ac8144277a08a412c113903284db40cc82984df208909568189043040a409a128c0712845093e023839f0b8651da0f8c0210566135a0bed37b056904ae31d87870fa1047e11b812a818f105402a401d803a00be0b281e8803b0594001c22d0006100413a827f04aa60ac128824f02fa047c0449603024e00740d1942f0afa0dc475b836b005e0a84253973f0b26031c076402f846e147c36a8276803b1004044827f2c06049c00e83710e450076200827f04a23784440897704aa60ac98283232eb600bc04d400384fe10041918275003a0954128824f057e4b2c8c781f105925e5c04d8d5b2eda51a400141f181ea022413681f12bfd0b267758fe4857f100413a825504a2123404d808b06e206047f2427f84a20954c15828f04d2007405e82c884ab094412a80d3017e1c7212ac27f02ca095213fc251057e059413f83ff05930c944528400857f059400e42bd8a7a27fa15dd4bb08c218ac0bb42b786360d3a031c57700c5066e2c5819b296502461de8090856b0ef416f42a5877a516214fc3bd07150a761de82a4852f0ef41d44295877a0e9a149c3bd0b65002e1f5800a810b0214005429187b6002a13ec64b001509c61ee800a84d70f64005408d811a002a043c0870015097e239800a84bb149c005424188fe002a11fc3d7001508f61ea800a8107020c005423b87c2002a11bc51d001508d61e8800a845f0f3c0054227879a002a110c3cb0015087e1e4800a84330f1c0054215878a002a107c3c3001508161e0800a84070efc00541f787ca002a0f9c3e3001507be1ef800a83db191c0054001879200020d7c52b035d06e61e481b883cb03cc1b641db87ee0a4a096c12d06d1075614e826e83a711dc137402f891a00ba0e7c5750889072e0068376838311bcb6d41b9838a0b220dbc0a3108d06c62fd84f683470064138419b8aee162c47c84a7252a18c42679307001a10b20ccc3d3001506569e684a71871063e2fa95030045062601281e882ff1e6c53c417b83ba0cb41a4831282f31a042b341738996106a045c08b001505663928bc923c605cc0ac417589fe140c22d4173a3c61c0c38291f2829718d403e85d8824b4c248cb8019001a04940a5416f852e462a0b0c561282213fc16e41578a3e05320a5c34514e205040a18fc682932ff40a48141028a3f5a0a4d10521be050c7e4405580aa107c005413788e2002a096c57b04dd0046002931108964c5a000c23b002223f400095a68247292400540e981a60ffc3a3405f803e0de40da982b0802379c02f401f865a100408e812d303a21ec43981490d0a1ae409b801f09f616fc0918ad50016052cba380e88297144c28f80230756306209bc1490d721a14200811d025a607443d887306f2049c09d8023026e0ad44dd82d2826f147c77c401f82921ae43428401003e022409180e984aa03a44548268803f077c0a486b908020474096981d10f621cc00f8379029e06d4289851f026e008a0a4c401023a04b4c0e887b10e6007c128832d068e04840918131024e02ec0ef814f0a26147c09b8e9b004504de2c9972d01da01dca59412d8ad215d42b9812c8263100408e9603028e21c443c981d110e15a4096cee90575048e1bc81b48243022411640e98e963a6c13440bb8dbe5ed410a401f84a20cb41a38401023a004c0ee844309f602ec00f8f2b042a0484189817b0112097426d857504d1007e0ee86b5003e03a4328412183ba0cb45658f2b042a2a1447297ad00960af40928fc681771aec05d40b18016047409a887b10e62b540da800700be08b42ba80b0823f09b414f8107051d03f61aa815b2ecd03debab89d4819b53ac55e80cc81cf06d46f381b6814f029c11e408f811e002a06ac41d0262002a063c567015a058a060c419060e002a02cc059001502e64738f26816f13cc2a484f0815705f413440a18afa15d41948879252611140ab957d0ac2154204bc13b0df65cb2005c00b1be6059413782d102c20c8408e80970fea37846f387df10ee21f443d8e2b0d0a228c45980a1015636cc05b801d02f2216c12040b785c64742055c2d102c2025c3fa8de110ee379c715811d0fbe1a1443d88b3014215d477e824081430c840a4825106f20cb46d9825f2f4e05ec1a182150172074ca16814a812f058408e81b1305605e40bf8241013602fc0448fb91f9a019ebd697b2806b129ca23400b825a38bc0338e2d01820cf418d8363118e063c162800b0142030419e831b06c6) (q (ReplayFast.packedGroup 6 0x218406f4271856209c411782e284e340041139006842f039c0d041d383a6085c931827124690f0689a820322750efe17782de855b2b7c15643bd8d921b140ff89be856347a4802823523b105260ad814880c7262401b84a706220a342b382b1073e13dc0068062851f0c441468aec8333066414743b984be08b217ec1b508c61574116418185fa060417e83b92042080c81643b985fa088411f921e8753471c86b822324e50dbe337860b06de304a0d9c837112206ca1c5c3110aae08b21c4d101028244ca0ccc19903de0e220ccc38b04320664910438b871648a21d3c26b24950816107820524c50e8e11392388717081491f4389851e089c135921c8073550c01c4063851a018c0078a1a86ff392c7428d091cfd0df60da92b886f737e45d184791c1100d6188803486f3129c1b5432b93d60e8c1954377867e05a45e64035851a00d2168c26905a10dce18884b686df17e40fe87ea86db10f40dd428f851e489c90f821f245d0a3e147923d041e493a147c203047a4912001c28f0005043e0878002855b0ab400141ab8356000a02fc05f00050c1e183800286130c2400142bb8576000a15ec2bd0005018e031800282430484001436ba976000a1b4c8990005052e0a580028337066c00142998532000a1b3c46100050d864ff800286bb0dfc00143578712000a1a9c44d00050d3e1f3800286932c0c001430d861a000a0f1c1e300050d1e1bd8002835f06bc0014245848a000a1a2c83b0005042e085800280df01bc00143439382000a1a0c96100050cb64838002858b0b14001432b91f2000a194ca5d00050c9646c800286471c4c0014321986e000a18fd29500050c769f08002863357540014317a75a000a189d2e900050c462c58002861f14ac00143038a72000a17cc53700050a7e2998002852714c4001428d8aee000a134c58d0005097e2c7800282cb05940014243891e000a11cc48b000508b62d8800283eb16b400141e98b52000a0efc57b000506d62bc8002834309a400141898b4e000a0c3d44910b2090a0c2ca5b0005059e30c817c826f000c2bc862327fa169437a402b800615e4311802a824736d407e936b1fc103f60a2814321c1039e2d780028177097c09b8bb880b3106c02c40b180060354236812080ef0c3c001c00303d1007e02a895d229d00768f3900d03e608848f8982723b9004e828925b04424932001c01f051a100405d80770aea51f443e88a3003a109c05e818902ce100408e801f0026000c37e80b1036a422c9a78667086206844a4845f0d0a458c87a90f903ea06140c3829f25a20a4a05dc077003a15d411c840080ef062437e801d06e5007e00e80e703121bf41b98167065a000c1ad8401045a15d46f0834b10f621cc00f82f90176022c0a781df03ba580c2dc81270b26058c07680771569007e0c486fd06e6059c2008de110f621cc116835b0d76007c2dc80fd029d007e0b3840103121bf41b985751bc222044bb86852fa21d0435d887b10e608b42c981230de6007c0ca87e685f3011475e40e78026062437e80e685c707dc8ed42d3a89e2132150c08b048203fa0a7c08b046e053a091c5130a6a048a0bec17d0529054618a8150851f0cd446192e30ca61cd453c4137826e0be213fc1f703de400a137d00723c208ec8f4426983a6085c38a827124c5085e0fb82912471074e13f9044830308ec10c8199203905ee169817a81d32f2c3c18bce818b0d640e940ab817e02f466040a7818a2ce204acbc1018a2d9202fc06d01290096900820f240500760f4802502ce07a402f826f0156059c00e821703d203a4c1580a681d3059c07481e88157059c0f4818101d1029e8b180a70802379c055828e842f059cbf382a105c609bc10b826903d208b40448302842f085c0b342a182ce0a841bc81888607378c7fe42a182ce0a3418182a1063d0c0eafc81e8854307a4aff8401110225dc0f480bd003a0ca42ba82e3036a02c43338045084105e6150923506064112057c0af02f102562bb8095157a14ac57641ab8c4619bc335942b03fa06aa12fc24104be06ea0bdc17b24590c1e1508306861f16bc90742a1854208bc1489224861316bc183c8990e2a0c0e10a924883e3187c0f842fd85fa489c80f822f24390bf617e8291042a48f217ed02b040a40d217dd41128fd06ae0d5806f284d0be60dd825f17910876097821c85ef08fc82842f589ee1324158c5c30562005c98342f1821a0652170c32b05dd0b7616e901b241208840f992032812484a16fc2e105be08fc11e901485c347f48088271240d0b7e80781f323fd0b7680d9201047e482216dd47f291e465c95f42d5a2323f6c0e1912485a70b4c101822120510b4e819823f24490b46a47947f10610b06160923103ee48da160c27105224982057c0af0acd0ac62e2839b085d0ab61f784c3089a0ee2151d26303e64952116c11d0801087611b814d8116053210bc01d031106d600e82ad01a6422a090c277024208bc11a926282f740f410a92428263112c2644121a066490c92585af03ee4922083c3fd07f63fc207ec167003f007c2ba801d008a03f43338121045a07a41bc872b0d0a1ca42008de1020e22042898977043a5f443a087e70de65b3439d93d9100205ea090c01d05b50116248848d05a6007402280fd85b603f421381b481fb017c0f4401f8dfa) (ReplayFast.packedGroup 6 0xa3e187828e80c7015403180d48567039c0d0827bb04e05e20c4c66f031106ae181809b05820acc0d5827b02f250fc1b8930d25fa42f40ee960485830c0c0d083030fc20dbc15ad11302f10ace181809b03a50ab60ef970f084a096a14ec29d12120a92155c28926fd0a7e1818045050f0a341dc41cf851a073a13cc46d024108161029249074e4892102c205050d085611d821503de138c7ed420386ea09e41c1410984060422143c3a3246909e607880f30569083e2ba85731c9900be0178ba2821f043c23680bb041e077c13c80db1cdd09e6087846d0176083c13c8e8304be0594133837b2bb239fa11ec1df01b5043e0878479041e11b40b2837b050e08f412f826717960a7c5c195d90ae62f144f98775022a0c7a14fc33f12850a1e236820f04f202ea087c20f017611b40878e4f04f30be4190410f841e05941bd846d04be099c72580bb067e57642fa82930636129c0878dbf050e150457189f31af604543ba8366821f077c12f87fd094e159c18d833f2e5a043cbe1877b0cf20b5cbbf854115c635ea133c303068908f65e784791c9d083e1078bc902ca0dec3eb8206841f05941bd820708f22f344349606840f081c0b2837a840f11b412f834903762ee405d8e4d06fe0be42ba8bb906b61fd455b8365118a231c4648879252621cc424828d058a56fcabe8925039e17d407a80b50e0a1a443438743093e147c09581570fa2129427388ec840712a439a836683fb039c92c41fb84be058a0d9d13b047a45120d4c62327f106461e0913683130c3c02a8239061e074a0bdc429085600f41d8802882db0c3c18882f082034e8496c81a881b70c44149822c813f2ae418e408584b6249c12c402180420214101823d24950086916802124b100760b2809f061e0be4c1382f901ce007404d817a813f039c00e82f901360b7c17c80e70606026c00e83bf01820bb41a8809e810f0b2c3de4073811e2d1a00ec16501ce0be404d8303003a0bbc16e401d85f2026c181801d05da0b7200ec073073a021c18785f50986130417c809b0606099c06d82ab12ba064408080a712b605b4a7c801c82db05b42ce827918ce318caec8c2482db257400295f082032574002810106b9036e17c809b05fe027c053c0a705c605b4110904a814f496492182352079027e18782f912b6215c8cb8aba80e7021c18784c309820be404d83032622027c17782ed12220d3406980db014e3ee40c48072814f036c069809b1772029c0c4c057209640f44ad816d843e0b8a053c0a71f71036e047808b169e2ee44958b5c810f130c26082f901360c0c33785fb0cda56c42e686230c52021c98882dd05de0bb4170891122ae473c1a6856b0d9a1c9cbee8252810f0c0c17c85fb0cda188cad88629098613041ce8087006e027c17782ed02020b848ab91cf069a15ac06d8252820325740fd816a813f0be4181809b05b9021e18182f901360b7417c83030bf619b4311866f12f6257439384c1098612c417083050312116a042d22d244a087c91c4021841e490a009c0210026020e073802120a249341179268807704c40d840218042414404182910075020e17b925a8077039c9344021840e00ec042808325fa48ec0fe91c702da016c01080870926151c8f6801b15ee16dc18f910f21460ecc8cb8937291e51fc306914321ae0ea493e82b30202027c0d9402180424d148a184c3027e443a010d2fd238e06d4930823b24ae112c10c927d0042465c0c784e32285008630f83110ace13fc8a182b300422254481813f0f2e443c265927483fb48ec103803b010a609c0c681f9889606120bfc29f062205fc21481f903fa00f2103c03b010a48ec0a0c98906220bd41a9800f001a4c1c21985c3096e0d3a042cf931ebe17ec3bf40838076409482385fb0c4e020cad2839e810706d4761982706220c3c0c6844b045900ee04190251d86021482081ef207200ec82784cb1f960ab40da844b043249f410383110ace13fc0a08fdc855b18141cf800f001a262421983728077021482081ef20723b0c01d927d04ab140410c863128fe0bd4983800d06a508660da844b05f500ee042904103de40e476186390e5e00ec0da844b25fa3fdc10384d9062200442b3849309fe037c7ee4207831e465c2718fdc8077021482087cd1d8618e49888fe925fa124c01d8fcb13120c4417a4085861e021206fc7c7040d02164ad8ff70606130482789371f864d1442b948f1fba49f482682b30f8e088c6e982db1a69020e04181f301ce496a041c21903ee022c041808503e6494406f83111f124bf48e0825505ea0d4c884800f001a04fc21981f5262a44f212ac31109b207dc0f992511f12023c04581b50896090c2b39411179213fc93e81ed227a07c409f872f2212132c93340df92b6470430a9197131224dca47913d08ae4344932909d0446027c06f421983e618e416080e7245501c60388047055908560f7823b2091038e071823704ba026c10a822f0432095481d911b064a254c7db85531789085681881450522440c0d8922281c7038c04d904281c7491c0478215044248cc9069253223606c4aab909f221649ac09f913f27e2056c8e180e321a50b8e92581f320650ac61589255208a088492442b1856208ec1179242856340cc10c903c840f1cbc0f84129851a217a06fc0df0252081a06fc16d106e)))) (q (q (ReplayFast.packedGroup 6 0x21cc0b685f5046e582408f403d811a00740b2801b05920014014801b002204341924011803a00a40b2801b000a035402c845508ae112c01e8053011a0afc2fa8311031a004418295ec80a700a400e8bc904fa059401b80050036035402c844b011e40fc0c68041846e17d201ec25b04e100a600e801b000a007c00382b0803f007402240198472006200dc01d008a026a00cc1b501b5002611c809a800b006400283ef0089001600c80090036007c00283130aba159401483610c6a0c0c1fe8107007a0bb417792a1229d00a600c8009062e006c00f8005157200a402083fd020e00f40294041862615741b04029847206d406d8858803f189c1f88313062e10a433286428037002400c823900360fc41fd82fc803700641c880190012001418b973500ae0c4c2ae83fd06c100261288019008200a400d80090472007c129801d00aa0e4c22f85210e41007e00e80410036002400c823900aa0e4c22f87250a4242d400f404180320014004801b0052010412d8065052621648a74065803208e400d8005001200a4020805508a20e4c30d825b038606d4029814b10b218d485a8a37265603da029c25b229d010611c83f307fa0104063402984a2006400d800500520a4c42c8ff1007b0dc48a74029800a00641b0814b0381006e0048019047206d41db83f107f6036c5024009803208e4004801b0c4e0fec04f401b84a2002400c8239003a0152004c563000a00641f881b50472032c06483ef07261144004885900ad00261889087075a028c4f64005803206d4002803d072a257403284510192002418883ad13d9002601e895d00ca08042db845100320564042801b113a0a1457b839507260fbc2b18009000a00a402994490132040c14f83412dd21bda04cc35d1d920b9461782450ded00a606481b5075e00a40728098820705ac1764065807a00640ac83ef0ac6002411c80652b2a1672072c1110097097c2b3403d80320564042803d0b860ebc025959113020ca2025c98104720c5cb9b8af90096076c215819f033a0c0c014828513ba044c161834b05d900f600c823902b20214072803d0c060c5c081829325e2601411c8603062e040c181819302ca0bba081c10303b503960da80e482b308e40da862707e217f401e80e588521694ac88efe810b006404283fd0526216462940858fda08e402a800907260e548d3894729f20196a6c836080a700f4519819c803301948a8801900a600740e9406580324bf404d80568033014c97e9827076e189c18880650bfa0064003866f2db6001c0d540658cda062c335401980a622340068019304e0194ac5973702f617e41914065876e4bf4b6d405380a6609c188821680a7158c02980650c5a090c04280e50c12251c21d408588ca112c0c6948e80cb014c2b192fd036a019422a808501ce3f9c0ac947f232e063c0cd81f7049207141128fea82b34bf42b18ff108ae11542258007036a0c44a1f832706e257b418083050ace05847f882e706620594af6408580ca112c0298005031a059449b800725fa09641aa808480cb014c0da806502b218244a3801d29b208b20acc56301cb4bf402b4065803a158c97e959506ea4fec7f381ef04763b040328185126e51fc1018215178901960ba919680a7158c0298455003a06c2029c56325fa03940328159011a400c8a792fd0ac6469c0da805322ce2bdc00e831f040e51fc8cb8215031d0196126856325fa469c8a9826f00a606748b38af7003a01941b3831f0ab624dc8cb816284df158c97e914e849b4bf42b18609229d03961cd946f001a0064a47831125fa158c072817b262d090e30087f2842f50240c59194836306c41374207836247a20edd42300a9070e8b18d471ff9053612e814c83170c0c18c4181882e0602082c1050dfa5bac0c591f10c92392a0c5d69b040e479a082c0890dfa0dc4176825904b60bbc0c5809b020a5a6c20982ef05da21fc2ac855f0459062e765887e820b0bbc13a86fd04b607ac12c82ed013621fc7cd8a25038a040479881051ed1024630a805b2df2062c04841b184fe40140f991de83373f9c16a84e3209247240e1919c832b11e405f93cb297d046600e825f000e0426146822c81d3022c03940e39c160cfc4e68af12e8a093446382c51ce1011612f83608027125c003c0450486076c03f808f01162ee410b87190e3e004c071800704f22d3c988911b0d3a2b5a071c1b10486011410b955701ae059407381db011600dc0718119063d038e2fa9827021203a4071411984be06540cd8625023106c61218045042e076c045808f036209e4160825d16990b060228243042e06c413c81db00fe0acc18483230c4e17e433642798486011410b955701ae05940fa81db0116023c03f8007169e2d045a889db167a217c159421781ce01140ed807f0342011412181db006e039c03f846d028204820edc0450136039c02281db0e3e090c01b82c103a5025604a80bd0595076e10b8369008a076c10b80e704f2059402282370bea085c0ed80e7060e090c02294ad0bf60c941ab86250faa19b208cc13b02310b2e04a80bf1991085e022809a83b701140ed828f2931076e022824303b63ad40a041db83ea039c12f8243008a085c0ed930b222642f4c138627002e058cb96830b032a504421785d50f761f6c7fe4217808a085a160c14104ed) (q (ReplayFast.packedGroup 6 0xb614682f92b9d00ae08c8e0880470e24907400981360074004800d856200cc006802324b208ec825402383ee07bc81e400d856200cc1519044801300240e980370002048c2658051001a08dc0a1801104ee0c4412a93cc801b074c0038037208a49bc9318235011e022c9248bc92ad2020c37f926d1616125ca4791c50432136406f92708013001c00483a102f2048c54084cb13d6004411b804724e21f6c3374009800200ac0118009001a4c2a004c00900574924c1384d9000e19bc3e2904500022a0404787db0fc249c4937872f25fa07c48e24009800e0024337827b06222a043ed93cc801300040048023828640ca004d4ad089600dc0c6982680033c3c000913b000e008c11c802b228a002489b86270cde609c188817f262d0026000913b004608e40048fe1045e0212004c00122760024011402b800244ec04280012276008c11c826b044e07dc89a91370ac63f82011c001227600ac8a28045007645040168fe1080a0fe489a91370bce184c0189121007e008c8a587cd095a0a740e284df226644a446f914c8047000489d8045005a3f8420291350062448401f802b228a0fe489b86130bce00ec8a0802321c20e3497091331266010c9ac829d038a136426f912927464532021c02d1fc200ac8a2803b2282000489d8045080a44d4899838d11a64d8c1fc91370c26147c3e58297229a01a446f9128804700c48908045000244ec0168fe107f244dc20291350076450401591450086024c98d9129038a013c28f89eb0045013e01f86130bce016c9ac4031805a3f84018914b013a44ca018c02d1fc20114000913b080a1d04085803b000244ec0168fe1008a10143a0828d099a05bc899402d807601fc091802b228a000489d807f005a44dc01d80592282001c265914b009e448401881c9124224cc442891503d644b40c1825a809f00ec0159145000244ec03f802d00b22bdc8994045800244ec042802b228a09ac11381f7226a44dc1278fe08057000489d80070056104424b403b8002039c89d402b800244ec0038f0f092e0fdc206912d1502060c12d8259005607743ed82ef06620e3a015d137229a143402385f4800311b400082f9050d00060158001226a00ec8a281f3043e07bc7f0913700e2450201dc02b000244d478794af02823f8411091368057000489a801f005600ec89b8221103e3f8201dc02b003e11b4019c185304d00ae00f8001226a45140f9821f1fc2529489b4001805600041c2846d047e06441db8fe0805700cc7f0800100760fec89b8303008a452402e8049086200041c2846d023200ac09b806f009e44849d088d311ae4d8c47f829503ca18848559129046244b2027c0452292209c4968000808b01740248431000218640b3958701ea2384896906125c20b3c9d09120807700cc7f08049003210c4000838508da0d840c0831d05d6072c134814b154a06a489490ab2292088c0798b6f0d1a061ca7c912080670124000841300890006024846d036645141c28033000241841d28eff01ea03c42ae842b1fc244b4855836104220ff403580ed224244dc11881b92251000623681b3003245141c280010e0a1c0c8a3912d22920834236980505f204f2019c03b0066000201dc46d03660e1477f855d05f20d82019d145225a1c0c8a48705228e11b40d9820d01a610c400c98052aea531c25a9129226e42ac310806102f9000600081191791000623681b3228a0e140248431003200047f080c1006603cc855840b2292183c28288590075000623681b3009201140248431228a11b40d983fd000244da024c119021d00ee0e39128805b3f8404683f51fc245040a290e11fc2039c8a081f7009e453431883ed226a08e40249061005a3c3c54081e903ea00ec02b805522521854256914b0e6a014c25d856680a7014c48f80ad228e42ac21e80ef17710156027914d00fa500a024c04900ce44a402a83f525f901560248067225221647f0914103ee08e41f6804f229a13f403281f50999012604c863900aa3f8489d81f30092015c04f9129072245047f081f32792132c54090ab229603cc3e685e5012200c457b9120813f052c08440999fc244ec17c81f280cf3f84033808d83ee0216073914080cf3f840e3861504720fd41f69141226a00cc256914b00cb2a0414d8066809f0fdc8a283ed226a179c1fc8fe100660fd48a086110f96048c02790610092015cb7c805b92664b8415240578392071c8909133225244b403e89fa809f0fd41fc83ed07ee45148a087cb02463f8402b805b0392071c8909133225244b402789fa80b70fd41fb914503d20fe41f691350ef6016c89493cd10b1016e7f080330bce18448a087cb2df224c437c84ad2296048c02d9457055e2a040c1829b05cd015e8a291350bce00cc070807d215644a407781c7012100ee01d83f7228a0fb489a83f91fc200cc11c914101fa3c3c007800d0092013c83091210392014c02b8567229a184425684bb2295015ea0892f280a7001c99c919b2292451c37f836c8077450401d8563226a09ac1db914480773c3c8a08fe1052207dc89a91450076048a023c4e909be450201ec60104be159c22d8aae8053011c6a440218042039c1024023804624440d1401b89560daa008c5f5065e008a002c01d008a00a40b2801d00360014008810d007a023c5d183651192) (ReplayFast.packedGroup 6 0x23200dc1651746009400d8039007e2ee42b9947d10f2231c026955f062a4e6c3428935141e26dc5b3961116ad013608c825f003600e401f830d178a557c18a826708da2f2419f858930420b5c465877b1096032201fc039003604e45c1401b80362f2a01dc335065900e608c8bc9004a2ee401c801b17c200ec5cd961117ca0cfc0128bb912862a5c5c581bf16c900ee00d8be1004a2ee4157833b063615cc4c38943250202545c588c5118e1dbc4bc887902aa04540488bc5169e51440978be523120d64000828b00f2519401f95fb05b2282c2ce4039abde3c9a00dc119004a2f243e2801b05f207b43378119017607f200dc7c506b600e45e2851f009a483caec803b02322f240128bb906ca231c9498f2706b62f9403980710e82046400d802517922ee41b288c710f24a4c79382330ae60ed4a3e811505522e2a038c119004a2f245dc836504c2231c9498f27169d013601c8bc50a3e47aa01dc91105dd00e612f804d094e009401d85070f6e00e201dc1190756189c147803a809b00e412f8119004a013401a84a7051a4d4404b80710ace01ec7d04071823200943e2835b17722f242b280710146079c6928b5d06ee0e045f2407b823200945dc807b1791028e08c802517922ee403d927a80e304640384097823200945dc8bc9242a01ee3498bcc80e319f4378404d851a00e409d825f004a2ee40018a9716b900e65c9801b804a1f141ad8bb9055e0cec04b85f5003600e40268071014601ec3dd865324fa5dfc3c28943171901ee12f87c5055e0d6c04b85f5007201340388025061e129c03d80a3015a077c53e87fd0ace0cd42e683ab2f86141c12f87fd02ba244416640ad84be129c18782092e621422051c04d00720cd42e785d50ea101ee08c87c5179207b412e80de80e3097c19a84a7061e077c21180a30b9e030c4ef404d96ba009454b8bb8807304640128bc9177202e45e6401b823200945dc8bc90d261a1400d977f1799006e08c802517722f24349833b009a0464012803917722f2434b8b5d0d0a0cd440882af0f8a0d6c17480970bea01c43af830f15ba09cc64d95b5003602b4391407180e204645e484bf16d101c619d802512862ee201cc119004a2ee45e4869716ba1a1401c807d023200945dc8bc90d260cec026c943171500e608c802517722f2434b8b5d0d0a01f408c807b004a2ee45e4869716ba1a4c342835b012e17d45f28039022a0b1c940403984be1eac3d887ff094e0a34198831f00e21ddc0bb81e106b200e40db804d043501ee08c802517722f24349868506b6025c2fa833b2efe2f94b309281130e231c46580b310f2226c1da8115063e1ddc03d86552c2d01ee08c802517722f2434b8b5d0d2601ea04bc0b102320cec5e480db01c21e24012812f1272147c5dc940b05720bcc0b88263035a25b446288c903b221246dd80970fa1038608c8025179205a45dc40db82320094097878906762f245dc893902d2046409787890a3e0cec5e480db06be231446488b5120a2124a0582b9016e36eca6687d104c6464c31e844081b70cec179940b016322dc12540978c7a13d203dc11916ee00945e48069169e084c32481a5039901ae08c828f031100be03d8054804b00bc8c48024805f046400f8025012e01ac3379611005d025e00f947f0776036a035c01f003a011602280b080cb170c2fc963e8067097c1ac8239068223a411496d9030201ac0479423068d00960128bce805f001c01b801d0065009608c802f06b6007c01b8025067e2f244d38bcd13922d744ed8b83007a2e4c43f809b00d203a40f386f7201100f61ad928103a2231c2c482c50be9002e1c2800a804b046412f8bc9005e56f45ae820b1196212c00e803d02724e6c18681e304ce001c032868508aa11b4012870a807b04645e4802f2b7a1ff400e835b036a2f2caec85f5094e00641478189007a038404b80edaefe0ba202ac25f00a90396093800881c304640f6825d0cde482a06fc66f24c5031e17c80c680bf00dc019c25f036a08b4004805f0d4604c401940db80320022065c25f13c101ae035806d03f5013612f804d08ba033a064c30314e9018e11c8062818f08e432740c1851a279a008c4a7002102b6187832a806b0c3c01a4097861e025a051c30f02a500fe181803e80830594020409f851a0a0204ec1190c8502661498cb481270be46734091851a5d0a047c1190cd1023608c8cd0811704646e84089823234ca042c1191d01020e08c8e7e80fb077c59640738232096a038c30f06f101be08c866e80d3046412c40678bfe0ef2032d4990249018e17c8a4480c30a34510405d823202ea02dc31f06460c3c1cc83ed0d9e27aa02bc089032901561b0800880a70464741405185360752027c2d3028d011e19f96bd1b7d010e0ef81d5099a042c2558d5a807f001c3f8401184be0df419b400786060044003803f01aa010c0cc404193f2010201fc3030022001c01f8045840a010e4eb8008807f11b4003801106060482003c007232e0022003c28f00220c0c003803b062206d411680370012068427f91648077125c03140118fc21f6c181809b007600fc0b68011304e022c136403f8136001a01dc7e10076004404d8237060601cc82240078606001c006403b8606026c006800702d900ce0d082b5001100c6187808b04ba07b4147866f207d))) (q (ReplayFast.packedGroup 6 0x45c08d8115001e0be4008800906ca231c43c80c31192212494988c50aea56fcb6a82c501461d042fa810b0a3e04ac00b807f00e601c409f807900361f44931877b2812100c0a480dc8037000448287c7016e0a544708ab7106d005e000800900220d94463800f0aea4a4cb6a874102160b142fa851f0636202c00a88c9109221cc0ab8127002e1c14b4480bc802f00043e884e9080d0056000801106ca2324439801501ca04da00ac01f00220d94463887901864a4c72685752daa1d04000800710f220f408a828d05f20b1408583b9080610141328123010e1a8a008c0111c19004e17c84a7006a027c3ff835906620a3405780d7231202a405885cb0575004600480bb1bf2031c007c00100120974007800700dd002e004800b002202d465240119c1a002e0048365118e21e400581071196219c04b810d05f2007c069801108da02440a290a0802300241b288cb10ce002c04b810d05f203842b483b88017584c66a800100120d9446388790172232c47592930aea02d441e95bf2afa5b54660811501661a143a080632cce040c0f6825d01d2002a004c02b0022002401f4011803e000401580e90022017401f8573012a030c4cd887d10f6219c4398089026e0364093949700a50046000800700560c6c00985f5251e0054073805306b208a403780110052029a00ac00100560c6c00985f5251e005c00d82b30029006e003949900de008200bc00100560c6c00985f5251e0e7400b8d4900a5005e00080e904ba0da400ac00700a608a403780d4802700dc0c681f9000e01aa008c00700de0b44010400f8002040c0f681fd24c50036003809d027a023a003c7c5000100163af877103be1ff4253804b0cf231148cd807b01ea5cb40078017015a1cdc0ae8aa6800305940008e0b000205940068005005637e400980bb02423832002c165001a001c181805f0cb20014611400d82ca003407f80c71c1900360b2802b1bf202ec70681391ace047400d8c22801324bc0614001803a0c0c0b2831b002a000400495bd001a008c01280851baa12842fa8409053204a41478037000e040c0988011070d009606888c710f20c0c41e80c7022a026c00386a28047005401189db148600f46ab4023ab7a06d418d83031baa3644250811d0bea009c253874101ee0304572400d82ca0054ade800106365d0446381bf001a276c32c80051899003694988790606364441e80c70142073c08a800705061a8c033802280130074000833f02ca00540f58009055e003401f80f112860094026400d82ca00740008009067e005418d80df2e822adc4628979126a2ba41078e4d0bea2b8cae280a50b1243bc3c585eb0d0e069c4114009867e0c6c06f80472e82128446385f510f24a4c030830d1c99000600080532c2200e4045803f0676037a000c165002a24d401780011d1202ec72780091bae19640028c4e80133b1c46388c910e6031c162810f0be900060b289f92c2217d401c80490012525c00080d9025e047c6df4009860627e4b0880390012003403f970b263204d4088802d1af50036b0889f929d62af4067815b0606002403a822902ca03cc02c83970f3201a2004c0130012285c0064039ac2227e4181834100aa03a401d402f823a5f341b28575041e2324744834110e6040c074804e802b00bc02080390272020c3da8d93152e00546bd40838f6a3212020c303012e02ac66b834113f2584407480090077285c020904480730c0c01d808d19ae335405d89f92c2200e4660403b807602d42ba805301b6584419d808a80770c0c7448a9713f25844726803982120154066800701d2285c7d8402f867e00bc01c803b012e036cae98575041e231c46580851b2221e4433876f020e27dc086403b867e00e466a8c852e8a03ec16288c6807326844e6809719a900be19f802f023a2684c1080ab119203fc43980fd022617d2017c139067e013464280df012e082c6bd88cb01fe219c086401d81060c6c01d801d0072334c04b87b51b1e03147439741118e232c3ba887910ce041c08681150722042a00ec03b003a3a1495b875f000a312a00ec01d1d0e0594071401d863604641b188c700760d641a1802f1d0a0074050411986720cfc19e833b1d0e34d46e987ff068621fc7428d691b1d00ee725812501be03c454b833f1a6a334c01d8e86805f039c11c806f005d019e20289d680af0464033401b80ae006a027c04f0035011e023801a8283046478a403180360464018413d82320ab209bc14d00350416082801a826b0adc00d413184be04c201ac1190069049608c837f0035048612f82668007097c001411f9036006a089c14f0035043e10e801a815702ac00d410d8542006a084c25f0579041e09a801a815f097c05741038482006a07fc25f03c503f612f81ae81f704640de40f9848e006a07bc25f147903d612f81d681e75c4c00d40f19512006a077c1192d6103864a2801a81bf5af400d40dba512006a064c1190bc5030eb59801a817f5e1400d40bd909a006a05dcd09003502e6add801a816b57e400d40b184be550a051c0b50035025e05e801a812b02fc00d409181fe006a044c0f90035020607d801a80f70464364407981de006a039c081003501c607a801a809b04646c640458232095a01fc119037500e600d8e852bf2334a017c02f00890096044808b0bc2) (q (ReplayFast.packedGroup 4 0x1da002c00f0016077c17c83b88007000400380090062001c001800502760bb2002c293000a048c001800b000e01441774005852627ac1fc81848007474400580130006026400640038006004c149800b047a0fe44f540038526002c3fe81df0006129c1c5804a8007002c00181d500b5000e00a80110526004c0058123000e057c06c829300921ff40ef811502e60eac0018045015603bc115808101ae03ac432800510f20544bd4401580260a4c00581df019607ec02282ff00065c441d581730245004e005823d0026005400b8045000e0044055800b00320324846815d02760ba4199812d0556075200cc01902b602fa00cc007001604ec0764017801601f400a82930022002c3fe81df0d5a07fc07a800b066a5c440ae813b137e1cdcada82890d45005600380130526004400587fd00da1014370815d028204ec0998043211a025404b8cc1054e01f402b92010e6e45c413a81008027004400580d3041a01f2008c0190002001c01880088017003c00f801106ca231c43c800b107a030c726400b801e0be400a800b022a004c11c83912eda024c0858af90952019427280332c49004e0008007023a04540078015002200241b288c710f2030c46488730016005c0cb8331002617d428f8c4104c2041407c874129b6372200bc001000e) (ReplayFast.packedGroup 0 0x1650002001c00280030bea147c005891105de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38407 : (runProg 6 (evenMask 217) (s38407,get4 s38407 0) p38407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3150 93) 109),(R Z6820 u24 24),(R u1 Z3 1)⟩,⟨Z1127,Z4332,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1127⟩,⟨Z1855,(R Z5338 u84 84),Z1855,Z1855⟩,⟨(R u113 Z2554 113),Z5723,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3458,(R (R Z6970 u64 64) u128 128),(R u12 Z146 12)⟩,⟨(R Z1330 u28 28),Z4515,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2050,Z5433,Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R (R Z5833 u39 39) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3697,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R (R Z4647 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z5522,Z2232,Z2232⟩,⟨Z2843,(R (R Z6232 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z896,Z3958,(R (R Z7530 u64 64) u128 128),Z896⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4829 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2363 109),Z5621,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3003,Z6620,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3234 u64 64),Z6841,(R u65 Z29 65)⟩,⟨Z1164,Z4370,Z7735,Z1164⟩,⟨Z1871,(R Z5364 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z5759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3528,(R (R Z7021 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1353,(R (R Z4559 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2095 45),Z5454,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2757,Z5868,Z2757,Z2757⟩⟩,⟨⟨(R u106 Z495 106),Z3763,(R (R Z7319 u64 64) u128 128),(R u106 Z495 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4709,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2259,Z5549,Z2259,Z2259⟩,⟨(R Z2887 u128 128),Z6416,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z934,(R Z4012 u72 72),Z7558,Z934⟩,⟨Z1765,(R Z4850 u72 72),Z1765,Z1765⟩,⟨(R (R Z2459 u16 16) u64 64),Z5645,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3031,(R (R Z6688 u64 64) u128 128),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,Z6864,(R u65 Z62 65)⟩,⟨Z1196,Z4436,Z7771,Z1196⟩,⟨Z1946,(R Z5388 u84 84),Z1946,Z1946⟩,⟨Z2642,Z5787,Z2642,Z2642⟩⟩,⟨⟨Z263,Z3596,Z7101,Z263⟩,⟨Z1391,Z4599,Z1391,Z1391⟩,⟨(R u106 Z2176 106),(R (R Z5473 u39 39) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2779,Z6008,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z569 12),Z3813,(R (R Z7382 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u29 Z1564 29),(R (R Z4788 u72 72) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2297 45),Z5576,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,(R Z6480 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z988,(R Z4043 u72 72),Z7613,Z988⟩,⟨Z1820,(R Z4874 u72 72),Z1820,Z1820⟩,⟨(R u49 Z2505 49),Z5674,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3050,Z6742,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R Z6931 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u29 Z1261 29),Z4475,Z7818,(R u29 Z1261 29)⟩,⟨Z1971,(R Z5411 u84 84),Z1971,Z1971⟩,⟨Z2665,Z5811,Z2665,Z2665⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3644,(R (R Z7187 u64 64) u128 128),(R (R Z322 u15 15) u39 39)⟩,⟨Z1443,(R (R Z4627 u39 39) u103 103),Z1443,Z1443⟩,⟨Z2198,Z5499,Z2198,Z2198⟩,⟨(R Z2810 u39 39),Z6084,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3860,(R Z7506 u24 24),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4809 u72 72),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2322 109),Z5597,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2979,Z6556,Z2979,Z2979⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4293 u84 84),(R Z7661 u24 24),(R u93 Z1077 93)⟩,⟨Z1836,(R Z4901 u72 72),Z1836,Z1836⟩,⟨Z2522,Z5698,Z2522,Z2522⟩,⟨Z3093,(R (R Z6778 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3181 u64 64),(R Z6825 u24 24),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z4340 u39 39) u103 103),(R (R (R Z7711 u28 28) u64 64) u128 128),Z1134⟩,⟨Z1859,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3493,(R Z6980 u24 24),(R u12 Z158 12)⟩,⟨Z1337,(R (R Z4523 u39 39) u103 103),Z1337,Z1337⟩,⟨(R Z2055 u39 39),Z5438,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2737,(R (R Z5837 u39 39) u103 103),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z434 65),Z3726,Z7273,(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z4680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z5527,Z2237,Z2237⟩,⟨(R (R Z2865 u24 24) u64 64),Z6276,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z904,(R Z3991 u72 72),Z7536,Z904⟩,⟨(R Z1734 u42 42),(R Z4835 u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2394 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3009,Z6636,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3258 u128 128),(R (R Z6847 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1175,Z4404,Z7742,Z1175⟩,⟨(R u109 Z1905 109),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3538,Z7054,(R u65 Z227 65)⟩,⟨Z1357,Z4573,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5460,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2764,Z5872,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z515 12),Z3769,(R (R Z7331 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4720,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2263 u42 42),Z5554,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2891 u128 128),Z6432,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z945,(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7568 u24 24),Z945⟩,⟨Z1789,(R Z4859 u72 72),Z1789,Z1789⟩,⟨(R u80 Z2470 80),Z5649,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3035,Z6704,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z6872,(R u65 Z66 65)⟩,⟨Z1200,(R (R Z4440 u39 39) u103 103),(R (R Z7781 u64 64) u128 128),Z1200⟩,⟨Z1950,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1950,Z1950⟩,⟨Z2646,(R (R Z5792 u39 39) u103 103),Z2646,Z2646⟩⟩,⟨⟨Z283,Z3616,Z7137,Z283⟩,⟨Z1395,Z4607,Z1395,Z1395⟩,⟨(R u106 Z2180 106),Z5479,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2783,Z6024,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3823,(R (R Z7394 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z4794 u72 72) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),Z5580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2957,(R Z6496 u28 28),Z2957,Z2957⟩⟩,⟨⟨Z1005,(R Z4048 u72 72),Z7621,Z1005⟩,⟨Z1824,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2509 113),Z5678,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3055,Z6756,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,Z6949,(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R (R Z4483 u39 39) u103 103),(R (R Z7826 u64 64) u128 128),(R u93 Z1286 93)⟩,⟨Z1975,(R Z5416 u84 84),Z1975,Z1975⟩,⟨(R Z2676 u84 84),Z5815,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3651,Z7209,(R u79 Z340 79)⟩,⟨(R Z1462 u76 76),(R (R Z4632 u39 39) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2209,Z5504,Z2209,Z2209⟩,⟨Z2820,Z6120,Z2820,Z2820⟩⟩,⟨⟨Z830,Z3868,(R Z7515 u28 28),Z830⟩,⟨(R u80 Z1638 80),(R Z4813 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2329,Z5603,Z2329,Z2329⟩,⟨Z2985,(R (R Z6568 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z1091,(R Z4298 u84 84),(R Z7667 u24 24),Z1091⟩,⟨Z1843,(R Z5317 u84 84),Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z5702,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3100 u128 128),Z6801,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3206 u128 128),(R Z6831 u28 28),(R u65 Z21 65)⟩,⟨Z1140,Z4353,(R Z7718 u28 28),Z1140⟩,⟨Z1863,(R Z5351 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z5745,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z164,Z3500,(R (R Z7000 u64 64) u128 128),Z164⟩,⟨Z1344,Z4542,Z1344,Z1344⟩,⟨Z2073,Z5442,Z2073,Z2073⟩,⟨Z2745,Z5857,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z447 65),Z3739,Z7307,(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),Z4687,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨Z2870,(R Z6356 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z926,(R Z4000 u72 72),Z7546,Z926⟩,⟨(R u106 Z1749 106),(R Z4840 u72 72),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2420 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3016,(R (R Z6652 u64 64) u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3263,Z6854,(R u1 Z38 1)⟩,⟨Z1180,Z4422,Z7749,Z1180⟩,⟨Z1924,(R Z5379 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z5775,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3564,Z7085,(R Z244 u77 77)⟩,⟨Z1374,Z4583,Z1374,Z1374⟩,⟨(R u106 Z2164 106),Z5464,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2771,Z5968,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z550 79),Z3793,(R Z7346 u28 28),(R u79 Z550 79)⟩,⟨(R u93 Z1531 93),Z4727,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,(R (R Z5561 u39 39) u103 103),Z2273,Z2273⟩,⟨(R u49 Z2902 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z960,(R Z4027 u72 72),(R (R (R Z7577 u24 24) u64 64) u128 128),Z960⟩,⟨Z1811,(R Z4864 u72 72),Z1811,Z1811⟩,⟨(R Z2482 u128 128),Z5654,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3042,(R Z6720 u28 28),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R (R Z6877 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1242,Z4456,Z7798,Z1242⟩,⟨Z1957,(R Z5403 u84 84),Z1957,Z1957⟩,⟨Z2650,Z5802,Z2650,Z2650⟩⟩,⟨⟨(R Z296 u72 72),Z3620,Z7153,(R Z296 u72 72)⟩,⟨Z1406,Z4612,Z1406,Z1406⟩,⟨(R u106 Z2185 106),(R (R Z5484 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2787,Z6048,Z2787,Z2787⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3842,(R Z7490 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4798 u72 72) u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5585,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2967 u42 42),(R Z6516 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4266 u84 84),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1828,(R Z4891 u72 72),Z1828,Z1828⟩,⟨(R u113 Z2513 113),(R (R Z5683 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6766,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z6954,(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z4498,(R (R Z7832 u64 64) u128 128),(R u93 Z1299 93)⟩,⟨Z2042,(R (R Z5423 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2680 u84 84),(R (R Z5825 u39 39) u103 103),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z357,Z3668,(R Z7216 u28 28),Z357⟩,⟨(R u29 Z1468 29),(R (R Z4637 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2213,Z5508,Z2213,Z2213⟩,⟨(R Z2834 u103 103),Z6160,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3876,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1649 80),(R Z4821 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2337 45),Z5611,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u106 Z2989 106),Z6584,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4311 u84 84),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z1116 u24 24)⟩,⟨Z1847,(R Z5323 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z5708,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3104 u128 128),(R Z6807 u28 28),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R Z6837 u28 28),(R u65 Z25 65)⟩,⟨Z1145,Z4362,(R (R (R Z7731 u28 28) u64 64) u128 128),Z1145⟩,⟨Z1867,(R Z5358 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z5755,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3506,Z7011,(R (R Z191 u76 76) u84 84)⟩,⟨Z1348,Z4552,Z1348,Z1348⟩,⟨(R (R Z2080 u72 72) u103 103),Z5448,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2751,Z5861,Z2751,Z2751⟩⟩,⟨⟨(R u14 Z465 14),Z3759,Z7314,(R u14 Z465 14)⟩,⟨(R u29 Z1502 29),Z4691,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2249 12),Z5545,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2878,(R (R Z6400 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z930 u84 84),(R Z4007 u72 72),(R (R Z7551 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u106 Z1753 106),(R Z4846 u72 72),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2446,Z5640,Z2446,Z2446⟩,⟨Z3026,Z6668,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,Z6858,(R u1 Z42 1)⟩,⟨Z1190,Z4430,(R (R Z7758 u64 64) u128 128),Z1190⟩,⟨Z1937,(R Z5384 u84 84),Z1937,Z1937⟩,⟨Z2628,Z5782,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z256 14),Z3589,Z7091,(R u14 Z256 14)⟩,⟨(R Z1384 u28 28),(R (R Z4590 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2171 106),Z5469,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2775,Z5992,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z556 79),Z3800,Z7370,(R u79 Z556 79)⟩,⟨Z1553,(R (R Z4784 u72 72) u84 84),Z1553,Z1553⟩,⟨(R u106 Z2280 106),(R (R Z5565 u39 39) u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u113 Z2933 113),(R Z6464 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4035 u72 72),(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z983 u84 84)⟩,⟨Z1815,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2496 49),Z5668,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3046,(R (R Z6730 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R Z6890 u28 28),(R u1 Z89 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4464,(R (R Z7807 u64 64) u128 128),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1966,(R Z5407 u84 84),Z1966,Z1966⟩,⟨Z2654,Z5806,Z2654,Z2654⟩⟩,⟨⟨Z300,Z3637,Z7174,Z300⟩,⟨Z1410,Z4619,Z1410,Z1410⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨Z2796,Z6064,Z2796,Z2796⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3848,Z7495,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4803 u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2316 109),Z5592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2972 u42 42),Z6536,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4277 u84 84),(R Z7653 u24 24),(R u29 Z1057 29)⟩,⟨Z1832,(R Z4897 u72 72),Z1832,Z1832⟩,⟨(R u113 Z2517 113),Z5693,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3086,Z6772,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R (R Z6958 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1316,Z4507,(R (R Z7842 u64 64) u128 128),Z1316⟩,⟨Z2046,Z5428,Z2046,Z2046⟩,⟨(R u113 Z2713 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3679,(R Z7232 u24 24),(R Z375 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4642 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,Z5515,Z2224,Z2224⟩,⟨(R Z2838 u103 103),(R Z6188 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3880,Z7526,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z5616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2994,Z6604,Z2994,Z2994⟩⟩,⟨⟨(R Z1121 u24 24),Z4320,(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z1121 u24 24)⟩,⟨Z1851,(R Z5328 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6816,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3151 93) 109),(R Z6821 u24 24),(R u1 Z4 1)⟩,⟨Z1128,Z4336,(R (R (R Z7704 u28 28) u64 64) u128 128),Z1128⟩,⟨Z1856,(R Z5339 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z5724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3488,(R (R Z6971 u24 24) u28 28),(R u12 Z150 12)⟩,⟨(R Z1333 u28 28),Z4519,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2051 u39 39),Z5434,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2731,(R (R Z5834 u39 39) u103 103),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3703,Z7263,(R u1 Z414 1)⟩,⟨(R u93 Z1486 93),(R (R Z4648 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,Z5523,Z2233,Z2233⟩,⟨Z2846,(R Z6248 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z897,Z3963,Z7532,Z897⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z5622,Z2382,Z2382⟩,⟨Z3005,Z6624,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3235 u64 64),Z6842,(R u65 Z30 65)⟩,⟨Z1167,Z4372,Z7739,Z1167⟩,⟨(R u45 Z1879 45),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2602 113),Z5760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3531,Z7022,(R u1 Z207 1)⟩,⟨Z1354,(R (R Z4560 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u45 Z2096 45),Z5455,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2759,Z5869,Z2759,Z2759⟩⟩,⟨⟨(R u106 Z505 106),Z3764,(R Z7320 u24 24),(R u106 Z505 106)⟩,⟨(R u29 Z1507 29),Z4712,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2260 12),Z5550,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2888 u128 128),Z6420,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z936,(R Z4015 u72 72),(R (R Z7560 u64 64) u128 128),Z936⟩,⟨(R Z1786 u39 39),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5646,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3032,Z6692,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,Z6867,(R u65 Z63 65)⟩,⟨Z1197,(R (R Z4437 u39 39) u103 103),(R (R Z7775 u64 64) u128 128),Z1197⟩,⟨Z1947,(R Z5389 u84 84),Z1947,Z1947⟩,⟨Z2643,Z5788,Z2643,Z2643⟩⟩,⟨⟨(R u14 Z265 14),Z3613,(R Z7110 u24 24),(R u14 Z265 14)⟩,⟨Z1392,Z4602,Z1392,Z1392⟩,⟨(R u106 Z2177 106),Z5475,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2780,Z6012,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),Z3814,Z7383,(R u12 Z574 12)⟩,⟨(R u29 Z1566 29),(R (R Z4789 u72 72) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2298 45),Z5577,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2947,(R Z6484 u24 24),Z2947,Z2947⟩⟩,⟨⟨Z992,(R Z4044 u72 72),Z7616,Z992⟩,⟨Z1821,(R Z4875 u72 72),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z5675,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3051,Z6743,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z6946,(R u1 Z101 1)⟩,⟨(R u29 Z1267 29),Z4478,(R (R Z7822 u64 64) u128 128),(R u29 Z1267 29)⟩,⟨Z1972,(R Z5412 u84 84),Z1972,Z1972⟩,⟨Z2666,Z5812,Z2666,Z2666⟩⟩,⟨⟨(R Z323 u39 39),Z3645,(R Z7204 u28 28),(R Z323 u39 39)⟩,⟨Z1446,(R (R Z4628 u39 39) u103 103),Z1446,Z1446⟩,⟨Z2199,Z5500,Z2199,Z2199⟩,⟨Z2815,Z6092,Z2815,Z2815⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3861,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4810 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z5598,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2982 106),Z6560,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4294 u84 84),(R Z7662 u24 24),(R u93 Z1082 93)⟩,⟨Z1837,(R Z4902 u72 72),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z5699,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3094,(R Z6794 u24 24),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3182 u64 64),(R Z6827 u24 24),(R u1 Z18 1)⟩,⟨Z1135,Z4346,(R Z7712 u28 28),Z1135⟩,⟨Z1860,(R Z5346 u84 84),Z1860,Z1860⟩,⟨Z2574,(R (R Z5729 u39 39) u103 103),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z159 12),Z3495,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1341,(R (R Z4524 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2067,Z5439,Z2067,Z2067⟩,⟨Z2738,Z5853,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z440 65),Z3729,Z7276,(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z4682,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2238,Z5528,Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),Z6280,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z906,(R Z3992 u72 72),Z7537,Z906⟩,⟨Z1735,(R Z4836 u72 72),Z1735,Z1735⟩,⟨(R u109 Z2409 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3011,Z6640,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z35,(R Z3259 u128 128),Z6848,Z35⟩,⟨Z1177,Z4412,Z7743,Z1177⟩,⟨(R u109 Z1906 109),(R Z5376 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R (R Z7067 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1358,Z4575,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5461,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2768,Z5956,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z520 12),Z3771,(R Z7336 u24 24),(R u12 Z520 12)⟩,⟨(R u93 Z1527 93),Z4722,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2269 106),Z5555,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2892 u128 128),Z6436,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z953,(R (R (R Z4019 u39 39) u72 72) u103 103),(R Z7570 u24 24),Z953⟩,⟨Z1799,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1799,Z1799⟩,⟨(R u80 Z2474 80),Z5650,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3037,(R (R Z6708 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R (R Z6873 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1229,Z4446,(R (R Z7786 u64 64) u128 128),Z1229⟩,⟨Z1951,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1951,Z1951⟩,⟨Z2647,(R (R Z5793 u39 39) u103 103),Z2647,Z2647⟩⟩,⟨⟨Z292,Z3617,Z7145,Z292⟩,⟨Z1396,Z4608,Z1396,Z1396⟩,⟨(R u106 Z2182 106),Z5480,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2784,(R (R Z6028 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3827,(R (R Z7396 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4795 u72 72) u84 84),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2303 45),Z5582,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2959,(R Z6500 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4254 u84 84),(R (R Z7622 u64 64) u128 128),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1825,(R (R (R Z4880 u39 39) u72 72) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z5679,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3060,Z6759,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,Z6950,(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R Z4484 u39 39) u103 103),Z7828,(R u93 Z1287 93)⟩,⟨Z1976,(R Z5417 u84 84),Z1976,Z1976⟩,⟨(R Z2677 u84 84),Z5816,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3656,Z7210,(R u79 Z343 79)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4633 u39 39) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2210,Z5505,Z2210,Z2210⟩,⟨Z2822,(R Z6124 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3873,(R Z7516 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),(R Z4814 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2331 45),Z5605,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 Z2986 106),Z6572,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z1095,(R Z4306 u84 84),(R (R (R Z7672 u24 24) u64 64) u128 128),Z1095⟩,⟨Z1844,(R Z5318 u84 84),Z1844,Z1844⟩,⟨(R u49 Z2527 49),Z5703,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3101 u128 128),Z6804,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3207 u128 128),(R Z6832 u28 28),(R u65 Z22 65)⟩,⟨Z1142,Z4356,(R (R (R Z7722 u28 28) u64 64) u128 128),Z1142⟩,⟨Z1864,(R Z5353 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z5751,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3501,(R (R Z7008 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1345,Z4543,Z1345,Z1345⟩,⟨(R Z2077 u103 103),Z5443,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2748,Z5858,Z2748,Z2748⟩⟩,⟨⟨(R Z455 u77 77),Z3741,(R Z7309 u28 28),(R Z455 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4688,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2242,Z5533,Z2242,Z2242⟩,⟨Z2872,Z6364,Z2872,Z2872⟩⟩,⟨⟨Z927,(R Z4002 u72 72),Z7547,Z927⟩,⟨Z1750,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1750,Z1750⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5631 u39 39) u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3017,Z6656,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R (R Z6855 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1181,Z4426,Z7752,Z1181⟩,⟨Z1925,(R Z5380 u84 84),Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z5776,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3566,Z7086,Z247⟩,⟨Z1380,Z4585,Z1380,Z1380⟩,⟨(R u106 Z2165 106),(R (R Z5465 u39 39) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2772,Z5980,Z2772,Z2772⟩⟩,⟨⟨(R u79 Z551 79),Z3794,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1533 93),Z4728,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2274,(R (R Z5562 u39 39) u103 103),Z2274,Z2274⟩,⟨(R u49 Z2908 49),(R (R Z6452 u24 24) u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z962,(R Z4030 u72 72),(R Z7580 u28 28),Z962⟩,⟨(R Z1812 u103 103),(R Z4865 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3043,Z6724,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R (R Z6883 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4458,Z7801,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1961,(R Z5404 u84 84),Z1961,Z1961⟩,⟨Z2651,Z5803,Z2651,Z2651⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3632,Z7156,(R (R Z297 u72 72) u78 78)⟩,⟨Z1407,Z4615,Z1407,Z1407⟩,⟨(R u106 Z2186 106),(R (R Z5485 u39 39) u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2791,Z6052,Z2791,Z2791⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3843,Z7491,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),(R Z4799 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2313 109),Z5586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2969 u42 42),(R Z6520 u28 28),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z1042,(R Z4270 u84 84),(R Z7643 u24 24),Z1042⟩,⟨Z1829,(R Z4894 u72 72),Z1829,Z1829⟩,⟨(R u113 Z2514 113),(R (R Z5684 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6767 u24 24),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z6955,(R u65 Z125 65)⟩,⟨Z1304,Z4502,Z7833,Z1304⟩,⟨Z2043,Z5425,Z2043,Z2043⟩,⟨(R u49 Z2682 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z3672,(R (R Z7227 u24 24) u28 28),Z360⟩,⟨(R u29 Z1469 29),(R (R Z4638 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2214,Z5511,Z2214,Z2214⟩,⟨Z2835,(R (R Z6168 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3877,Z7522,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u128 128),(R Z4822 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5612,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4312 u84 84),(R Z7678 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R Z5324 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2531 49),(R (R Z5709 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3105,Z6810,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3228,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1146,Z4364,(R (R (R Z7732 u28 28) u64 64) u128 128),Z1146⟩,⟨Z1868,(R Z5361 u84 84),Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z5756,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3512,(R (R Z7015 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1349,Z4555,Z1349,Z1349⟩,⟨(R (R Z2081 u72 72) u103 103),Z5449,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2752,Z5863,Z2752,Z2752⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3760,Z7315,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4692,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2250,Z5546,Z2250,Z2250⟩,⟨Z2879,(R Z6404 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R Z931 u84 84),(R Z4008 u72 72),Z7552,(R Z931 u84 84)⟩,⟨(R u106 Z1755 106),(R Z4847 u72 72),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2456 u64 64),Z5642,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3028,(R (R Z6672 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,Z6861,(R u1 Z43 1)⟩,⟨Z1192,Z4431,(R (R Z7762 u64 64) u128 128),Z1192⟩,⟨Z1940,(R Z5385 u84 84),Z1940,Z1940⟩,⟨Z2633,Z5783,Z2633,Z2633⟩⟩,⟨⟨(R u14 Z258 14),Z3591,Z7092,(R u14 Z258 14)⟩,⟨(R Z1385 u28 28),(R (R Z4591 u39 39) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2172 106),Z5470,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2776,Z5996,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z557 79),Z3801,(R (R Z7376 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1554 29),(R (R Z4785 u72 72) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u106 Z2282 106),Z5572,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u113 Z2934 113),(R Z6468 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4038 u72 72),Z7606,(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),(R Z4871 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2499 49),Z5670,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3047,Z6734,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,Z6903,(R u1 Z91 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4466,(R (R Z7811 u64 64) u128 128),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1967,(R Z5408 u84 84),Z1967,Z1967⟩,⟨Z2659,Z5807,Z2659,Z2659⟩⟩,⟨⟨Z303,Z3639,(R Z7176 u24 24),Z303⟩,⟨Z1411,Z4620,Z1411,Z1411⟩,⟨Z2193,Z5495,Z2193,Z2193⟩,⟨Z2802,Z6068,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3854,Z7496,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1606,(R Z4804 u72 72),Z1606,Z1606⟩,⟨(R u109 Z2318 109),Z5593,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2975 106),Z6544,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z1065,(R Z4280 u84 84),(R Z7654 u24 24),Z1065⟩,⟨Z1833,(R Z4898 u72 72),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z5694,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3087,Z6773,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R Z6959 u24 24),(R u65 Z129 65)⟩,⟨Z1327,Z4508,(R (R Z7845 u64 64) u128 128),Z1327⟩,⟨Z2047,Z5429,Z2047,Z2047⟩,⟨(R u113 Z2714 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3689,(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R (R Z4643 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2225,Z5516,Z2225,Z2225⟩,⟨(R Z2839 u103 103),(R Z6192 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z883,Z3881,Z7527,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4826 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2999,Z6608,Z2999,Z2999⟩⟩,⟨⟨Z1122,Z4322,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1122⟩,⟨Z1852,(R Z5330 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z5719,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3158,(R Z6822 u24 24),(R u1 Z6 1)⟩,⟨Z1132,(R (R Z4338 u39 39) u103 103),(R Z7705 u28 28),Z1132⟩,⟨Z1857,(R Z5342 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3489,(R Z6974 u24 24),(R u12 Z156 12)⟩,⟨Z1335,Z4520,Z1335,Z1335⟩,⟨(R Z2052 u39 39),(R (R Z5435 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2734,(R (R Z5835 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z421 1),Z3716,Z7265,(R u1 Z421 1)⟩,⟨(R u93 Z1488 93),Z4676,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,(R (R Z5524 u39 39) u103 103),Z2235,Z2235⟩,⟨Z2852,Z6256,Z2852,Z2852⟩⟩,⟨⟨Z900,(R (R Z3986 u72 72) u84 84),Z7533,Z900⟩,⟨Z1712,(R Z4833 u72 72),Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z5623,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,(R (R Z6628 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3237,Z6843,(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),Z4386,(R (R Z7740 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5369 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2603 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R (R Z7030 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1355,Z4565,Z1355,Z1355⟩,⟨(R Z2107 u42 42),(R (R Z5456 u39 39) u103 103),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2762,Z5870,Z2762,Z2762⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3765,Z7326,(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4716,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u12 Z2261 12),(R (R Z5551 u39 39) u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2889,Z6424,Z2889,Z2889⟩⟩,⟨⟨Z941,(R Z4016 u72 72),(R (R Z7565 u64 64) u128 128),Z941⟩,⟨(R Z1787 u39 39),(R Z4853 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5647,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3033,Z6696,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,(R (R Z6868 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1198,(R (R Z4438 u39 39) u103 103),Z7776,Z1198⟩,⟨Z1948,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1948,Z1948⟩,⟨Z2644,(R (R Z5790 u39 39) u103 103),Z2644,Z2644⟩⟩,⟨⟨(R u14 Z267 14),Z3614,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1393,Z4604,Z1393,Z1393⟩,⟨(R u106 Z2178 106),Z5476,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2781,Z6016,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z580 12),Z3818,(R (R Z7387 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2299 45),Z5578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2950,(R Z6488 u24 24),Z2950,Z2950⟩⟩,⟨⟨Z993,(R Z4046 u72 72),(R (R Z7617 u64 64) u128 128),Z993⟩,⟨Z1822,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z5676,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3052,(R Z6752 u24 24),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,(R Z6947 u24 24),(R u1 Z102 1)⟩,⟨Z1278,Z4479,Z7823,Z1278⟩,⟨Z1973,(R Z5413 u84 84),Z1973,Z1973⟩,⟨Z2668,Z5813,Z2668,Z2668⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3647,Z7205,(R (R Z324 u15 15) u39 39)⟩,⟨Z1452,(R (R Z4630 u39 39) u103 103),Z1452,Z1452⟩,⟨Z2205,Z5501,Z2205,Z2205⟩,⟨Z2817,(R (R Z6100 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3864,(R Z7512 u28 28),(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z4811 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z5599,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2983,Z6564,Z2983,Z2983⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4295 u84 84),(R Z7663 u24 24),(R u93 Z1083 93)⟩,⟨Z1838,(R Z4903 u72 72),Z1838,Z1838⟩,⟨(R u49 Z2524 49),Z5700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3098,(R Z6795 u28 28),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,(R (R (R Z6828 u24 24) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1137,Z4350,(R Z7716 u28 28),Z1137⟩,⟨Z1861,(R Z5347 u84 84),Z1861,Z1861⟩,⟨Z2575,(R (R Z5730 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z160,Z3496,(R (R (R Z6991 u28 28) u64 64) u128 128),Z160⟩,⟨Z1342,Z4531,Z1342,Z1342⟩,⟨Z2068,Z5440,Z2068,Z2068⟩,⟨Z2742,Z5854,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z3733,(R (R Z7277 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z4684,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,Z5529,Z2239,Z2239⟩,⟨Z2867,Z6284,Z2867,Z2867⟩⟩,⟨⟨Z907,(R Z3998 u72 72),(R (R Z7538 u64 64) u128 128),Z907⟩,⟨(R Z1736 u42 42),(R Z4837 u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2411 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3012,Z6644,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3260 u128 128),Z6849,(R u1 Z36 1)⟩,⟨Z1178,Z4414,(R (R Z7747 u64 64) u128 128),Z1178⟩,⟨(R u109 Z1917 109),(R Z5377 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3559,Z7082,(R u65 Z233 65)⟩,⟨Z1359,Z4576,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,Z5960,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z521 12),Z3773,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u12 Z521 12)⟩,⟨(R u93 Z1528 93),Z4724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u106 Z2270 106),Z5557,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2893,Z6440,Z2893,Z2893⟩⟩,⟨⟨Z954,(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z7571 u24 24),Z954⟩,⟨Z1800,(R Z4862 u72 72),Z1800,Z1800⟩,⟨(R u80 Z2476 80),Z5651,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3038,(R (R Z6712 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z6874,(R u65 Z68 65)⟩,⟨Z1231,Z4452,(R (R Z7790 u64 64) u128 128),Z1231⟩,⟨Z1954,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1954,Z1954⟩,⟨Z2648,(R (R Z5794 u39 39) u103 103),Z2648,Z2648⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3618,Z7150,(R (R Z294 u72 72) u78 78)⟩,⟨Z1402,Z4610,Z1402,Z1402⟩,⟨(R u106 Z2183 106),(R (R Z5482 u39 39) u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2785,Z6032,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3829,(R (R Z7397 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R (R Z4796 u72 72) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2306 45),Z5583,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2961,(R Z6504 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z4256 u84 84),(R (R Z7636 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1826,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2511 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3066,(R (R Z6763 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3401,Z6952,(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z4490,(R (R Z7829 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z2030,Z5419,Z2030,Z2030⟩,⟨(R Z2678 u84 84),(R (R Z5823 u39 39) u103 103),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3661,(R (R Z7214 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4635 u39 39) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2211,Z5506,Z2211,Z2211⟩,⟨Z2828,Z6132,Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3874,(R Z7517 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),(R Z4816 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2332 45),Z5608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2987,Z6576,Z2987,Z2987⟩⟩,⟨⟨Z1101,(R Z4308 u84 84),(R Z7673 u24 24),Z1101⟩,⟨Z1845,(R Z5321 u84 84),Z1845,Z1845⟩,⟨(R u49 Z2528 49),Z5705,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3102,(R (R Z6805 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3208 u128 128),(R Z6833 u28 28),(R u65 Z23 65)⟩,⟨Z1143,Z4358,(R (R (R Z7726 u28 28) u64 64) u128 128),Z1143⟩,⟨Z1865,(R Z5354 u84 84),Z1865,Z1865⟩,⟨(R u49 Z2579 49),Z5752,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3503,Z7009,(R (R Z189 u72 72) u76 76)⟩,⟨Z1346,Z4544,Z1346,Z1346⟩,⟨(R (R Z2078 u72 72) u103 103),Z5445,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2749,Z5859,Z2749,Z2749⟩⟩,⟨⟨Z459,Z3756,Z7310,Z459⟩,⟨Z1500,Z4689,Z1500,Z1500⟩,⟨Z2247,(R (R Z5534 u39 39) u103 103),Z2247,Z2247⟩,⟨Z2873,Z6368,Z2873,Z2873⟩⟩,⟨⟨Z928,(R Z4004 u72 72),Z7548,Z928⟩,⟨Z1751,(R Z4844 u72 72),Z1751,Z1751⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5638,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,Z6856,(R u1 Z40 1)⟩,⟨Z1184,Z4427,(R (R Z7753 u64 64) u128 128),Z1184⟩,⟨Z1935,(R Z5381 u84 84),Z1935,Z1935⟩,⟨(R u113 Z2617 113),Z5778,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3572,Z7088,(R u14 Z249 14)⟩,⟨(R Z1382 u28 28),Z4587,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2166 106),Z5467,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2773,(R Z5984 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z554,Z3795,(R (R Z7361 u64 64) u128 128),Z554⟩,⟨(R u93 Z1535 93),Z4730,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2276,(R (R Z5563 u39 39) u103 103),Z2276,Z2276⟩,⟨(R u113 Z2921 113),(R Z6456 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z979,(R Z4032 u72 72),(R Z7581 u28 28),Z979⟩,⟨(R Z1813 u103 103),(R Z4866 u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2491 49),Z5666,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3044,Z6725,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z87,Z3352,Z6887,Z87⟩,⟨(R (R Z1250 u72 72) u84 84),Z4462,(R (R Z7802 u64 64) u128 128),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1962,(R Z5405 u84 84),Z1962,Z1962⟩,⟨Z2652,Z5804,Z2652,Z2652⟩⟩,⟨⟨(R Z298 u78 78),Z3633,(R (R Z7157 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1408,Z4616,Z1408,Z1408⟩,⟨(R u106 Z2187 106),(R (R Z5486 u39 39) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2792,(R Z6056 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3845,Z7492,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4800 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2314 109),Z5589,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2970 u42 42),(R Z6524 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4274 u84 84),(R Z7646 u24 24),(R u29 Z1044 29)⟩,⟨Z1830,(R Z4895 u72 72),Z1830,Z1830⟩,⟨(R u113 Z2515 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3080,(R Z6768 u28 28),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6956,(R u65 Z126 65)⟩,⟨Z1307,Z4504,Z7834,Z1307⟩,⟨Z2044,Z5426,Z2044,Z2044⟩,⟨Z2705,(R (R Z5827 u39 39) u103 103),Z2705,Z2705⟩⟩,⟨⟨Z366,Z3675,(R Z7228 u24 24),Z366⟩,⟨(R u29 Z1470 29),(R (R Z4639 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2218,Z5512,Z2218,Z2218⟩,⟨(R Z2836 u103 103),Z6180,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3878,Z7524,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5613,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u106 Z2991 106),Z6596,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z1118 u24 24),Z4318,(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1849,(R Z5325 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z5713,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6811,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),Z6839,(R u65 Z27 65)⟩,⟨Z1147,Z4366,Z7733,Z1147⟩,⟨Z1869,(R Z5362 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2589 49),Z5757,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3521,Z7017,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1350,Z4556,Z1350,Z1350⟩,⟨(R Z2082 u72 72),Z5450,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2754,Z5864,Z2754,Z2754⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3761,Z7316,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1504 29),Z4700,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2251 12),Z5547,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2882,(R Z6408 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R Z932 u84 84),(R Z4009 u72 72),Z7555,(R Z932 u84 84)⟩,⟨(R u106 Z1756 106),(R Z4848 u72 72),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2457 u16 16),Z5643,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3029,Z6676,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R (R Z6862 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1193,Z4434,Z7769,Z1193⟩,⟨Z1943,(R Z5386 u84 84),Z1943,Z1943⟩,⟨Z2639,Z5784,Z2639,Z2639⟩⟩,⟨⟨(R u14 Z261 14),Z3594,Z7093,(R u14 Z261 14)⟩,⟨Z1388,(R (R Z4592 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u106 Z2174 106),Z5471,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2777,Z6000,Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),Z3810,Z7378,(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4786 u72 72) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2285,Z5573,Z2285,Z2285⟩,⟨(R u113 Z2939 113),(R Z6472 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4039 u72 72),(R (R Z7611 u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1818,(R Z4872 u72 72),Z1818,Z1818⟩,⟨(R u49 Z2500 49),Z5671,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3048,Z6735,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R Z6905 u24 24),(R u1 Z92 1)⟩,⟨Z1254,Z4468,(R (R Z7814 u64 64) u128 128),Z1254⟩,⟨Z1968,(R Z5409 u84 84),Z1968,Z1968⟩,⟨Z2660,Z5808,Z2660,Z2660⟩⟩,⟨⟨Z306,Z3641,(R Z7177 u28 28),Z306⟩,⟨Z1412,(R (R Z4625 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2196,Z5496,Z2196,Z2196⟩,⟨Z2805,Z6072,Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3855,(R (R Z7500 u64 64) u128 128),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z4805 u39 39) u72 72) u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2319 109),Z5595,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2976,Z6548,Z2976,Z2976⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1834,(R Z4899 u72 72),Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z5695,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3088,Z6774,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R Z6960 u28 28),(R u65 Z130 65)⟩,⟨(R Z1328 u28 28),Z4510,(R (R Z7848 u64 64) u128 128),(R Z1328 u28 28)⟩,⟨Z2048,Z5430,Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3690,(R Z7240 u28 28),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4644 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2229,Z5518,Z2229,Z2229⟩,⟨Z2840,Z6200,Z2840,Z2840⟩⟩,⟨⟨Z894,Z3882,Z7528,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4827 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5619,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3000,Z6612,Z3000,Z3000⟩⟩,⟨⟨Z1124,Z4323,(R Z7689 u28 28),Z1124⟩,⟨Z1853,(R Z5334 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z5721,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6818 u24 24) u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3175,(R Z6823 u24 24),(R u1 Z8 1)⟩,⟨Z1133,(R (R Z4339 u39 39) u103 103),(R Z7706 u28 28),Z1133⟩,⟨Z1858,(R Z5343 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z157,Z3491,(R Z6976 u24 24),Z157⟩,⟨Z1336,(R (R Z4522 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2053 u39 39),Z5437,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2736,(R (R Z5836 u39 39) u103 103),Z2736,Z2736⟩⟩,⟨⟨(R Z429 u13 13),Z3722,(R (R Z7271 u64 64) u128 128),(R Z429 u13 13)⟩,⟨(R u93 Z1489 93),Z4679,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z5526,Z2236,Z2236⟩,⟨(R (R Z2864 u24 24) u64 64),Z6268,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z901,(R Z3990 u72 72),Z7534,Z901⟩,⟨(R Z1733 u42 42),(R Z4834 u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u45 Z2385 45),Z5624,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3007,Z6632,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3255,Z6846,(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),(R (R Z4392 u39 39) u103 103),Z7741,(R Z1172 u24 24)⟩,⟨(R Z1894 u39 39),(R Z5373 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,Z7039,(R u65 Z226 65)⟩,⟨Z1356,Z4567,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5459,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2763,Z5871,Z2763,Z2763⟩⟩,⟨⟨Z512,Z3767,Z7330,Z512⟩,⟨(R u29 Z1509 29),Z4718,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2262 12),Z5553,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2890 u128 128),Z6428,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z944,(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z7567 u24 24) u28 28),Z944⟩,⟨(R Z1788 u39 39),(R Z4855 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u80 Z2468 80),Z5648,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3034,(R (R Z6700 u64 64) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3331,Z6869,(R u65 Z65 65)⟩,⟨Z1199,(R (R Z4439 u39 39) u103 103),Z7780,Z1199⟩,⟨Z1949,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1949,Z1949⟩,⟨Z2645,(R (R Z5791 u39 39) u103 103),Z2645,Z2645⟩⟩,⟨⟨Z270,Z3615,(R (R (R Z7127 u28 28) u64 64) u128 128),Z270⟩,⟨Z1394,Z4606,Z1394,Z1394⟩,⟨(R u106 Z2179 106),Z5477,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2782,Z6020,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3821,(R (R Z7391 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2300 45),Z5579,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2953,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z999,(R Z4047 u72 72),Z7618,Z999⟩,⟨Z1823,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z5677,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3054,(R Z6753 u28 28),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R Z6948 u28 28),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z4480,Z7824,(R u93 Z1281 93)⟩,⟨Z1974,(R Z5414 u84 84),Z1974,Z1974⟩,⟨Z2671,Z5814,Z2671,Z2671⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3649,Z7206,(R (R Z325 u15 15) u39 39)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4631 u39 39) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2208,Z5502,Z2208,Z2208⟩,⟨Z2818,Z6116,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3866,(R Z7513 u28 28),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z4812 u72 72),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5600 u39 39) u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u106 Z2984 106),(R (R Z6567 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4296 u84 84),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1840,(R Z5314 u84 84),Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z5701,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3099 u128 128),Z6799,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3205 u128 128),(R Z6829 u28 28),(R u65 Z20 65)⟩,⟨Z1139,Z4352,(R (R (R Z7717 u28 28) u64 64) u128 128),Z1139⟩,⟨Z1862,(R Z5350 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3498,Z6994,(R u12 Z161 12)⟩,⟨Z1343,Z4538,Z1343,Z1343⟩,⟨Z2070,Z5441,Z2070,Z2070⟩,⟨Z2743,Z5856,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3735,Z7278,(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z4686,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,Z5530,Z2240,Z2240⟩,⟨Z2869,(R (R Z6292 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z908,(R Z3999 u72 72),(R (R Z7545 u64 64) u128 128),Z908⟩,⟨(R Z1737 u42 42),(R Z4839 u72 72),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z5629 u39 39) u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3015,(R (R Z6651 u64 64) u128 128),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3261 u128 128),Z6850,(R u1 Z37 1)⟩,⟨Z1179,Z4416,Z7748,Z1179⟩,⟨(R Z1920 u103 103),(R Z5378 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3563,(R Z7084 u28 28),(R u65 Z239 65)⟩,⟨Z1360,Z4579,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,Z5964,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z522 12),Z3774,(R Z7345 u28 28),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),Z4726,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u106 Z2271 106),(R (R Z5560 u39 39) u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z959,(R Z4026 u72 72),(R Z7572 u24 24),Z959⟩,⟨Z1801,(R Z4863 u72 72),Z1801,Z1801⟩,⟨(R u80 Z2479 80),Z5652,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3041,(R Z6719 u24 24),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,Z6875,(R u65 Z69 65)⟩,⟨Z1236,Z4455,Z7797,Z1236⟩,⟨Z1956,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1956,Z1956⟩,⟨Z2649,(R (R Z5795 u39 39) u103 103),Z2649,Z2649⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3619,(R (R Z7151 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1405,Z4611,Z1405,Z1405⟩,⟨(R u106 Z2184 106),(R (R Z5483 u39 39) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2786,Z6036,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3830,(R Z7489 u24 24),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2307 45),Z5584,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2964,(R Z6508 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4262 u84 84),(R (R Z7637 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1827,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2512 113),(R (R Z5682 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6765,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z6953,(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z4492,(R (R Z7831 u64 64) u128 128),(R u93 Z1293 93)⟩,⟨Z2041,Z5421,Z2041,Z2041⟩,⟨(R Z2679 u84 84),(R (R Z5824 u39 39) u103 103),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z354,Z3665,(R Z7215 u24 24),Z354⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4636 u39 39) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2212,Z5507,Z2212,Z2212⟩,⟨Z2831,Z6152,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3875,(R Z7520 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1646 80),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5609 u39 39) u103 103),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u106 Z2988 106),Z6580,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z1114,(R Z4310 u84 84),(R Z7674 u24 24),Z1114⟩,⟨Z1846,(R Z5322 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2529 49),Z5707,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3103 u128 128),(R Z6806 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,(R Z6834 u28 28),(R u65 Z24 65)⟩,⟨Z1144,Z4360,(R (R (R Z7729 u28 28) u64 64) u128 128),Z1144⟩,⟨Z1866,(R Z5357 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2586 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3505,Z7010,(R (R Z190 u72 72) u84 84)⟩,⟨Z1347,Z4546,Z1347,Z1347⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5446 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2750,Z5860,Z2750,Z2750⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3758,Z7311,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1501 29),Z4690,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2248,(R (R Z5543 u39 39) u103 103),Z2248,Z2248⟩,⟨Z2876,Z6380,Z2876,Z2876⟩⟩,⟨⟨Z929,(R Z4006 u72 72),Z7550,Z929⟩,⟨(R u106 Z1752 106),(R Z4845 u72 72),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2435,Z5639,Z2435,Z2435⟩,⟨Z3023,Z6664,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,Z6857,(R u1 Z41 1)⟩,⟨Z1187,Z4428,Z7754,Z1187⟩,⟨Z1936,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1936,Z1936⟩,⟨Z2626,Z5781,Z2626,Z2626⟩⟩,⟨⟨(R u14 Z255 14),Z3575,Z7089,(R u14 Z255 14)⟩,⟨(R Z1383 u28 28),(R (R Z4589 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2170 106),Z5468,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2774,(R Z5988 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z555 79),Z3799,(R (R Z7369 u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R Z1552 u78 78),Z4732,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u106 Z2279 106),(R (R Z5564 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u113 Z2928 113),(R Z6460 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z980,(R Z4034 u72 72),(R Z7583 u28 28),Z980⟩,⟨(R Z1814 u103 103),(R Z4867 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2492 49),Z5667,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3045,Z6729,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R Z6889 u24 24),Z88⟩,⟨(R Z1251 u72 72),Z4463,Z7803,(R Z1251 u72 72)⟩,⟨Z1963,(R Z5406 u84 84),Z1963,Z1963⟩,⟨Z2653,Z5805,Z2653,Z2653⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3635,Z7158,(R (R Z299 u72 72) u78 78)⟩,⟨Z1409,Z4618,Z1409,Z1409⟩,⟨(R u106 Z2188 106),(R (R Z5487 u39 39) u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2794,(R Z6060 u28 28),Z2794,Z2794⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3847,Z7494,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),(R Z4801 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2315 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2971 u42 42),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4276 u84 84),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u29 Z1056 29)⟩,⟨Z1831,(R Z4896 u72 72),Z1831,Z1831⟩,⟨(R u113 Z2516 113),(R (R Z5686 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3082,Z6771,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z6957,(R u65 Z127 65)⟩,⟨Z1315,Z4506,(R (R Z7841 u64 64) u128 128),Z1315⟩,⟨Z2045,Z5427,Z2045,Z2045⟩,⟨(R u113 Z2708 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3677,(R Z7231 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R (R Z4640 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,(R (R Z5513 u39 39) u103 103),Z2223,Z2223⟩,⟨(R Z2837 u103 103),Z6184,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3879,Z7525,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5615,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u106 Z2992 106),(R (R Z6600 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z1119 u24 24),Z4319,(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z1119 u24 24)⟩,⟨Z1850,(R Z5326 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z5716,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6813,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3233 u64 64),Z6840,(R u65 Z28 65)⟩,⟨Z1148,Z4368,Z7734,Z1148⟩,⟨Z1870,(R Z5363 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2590 49),Z5758,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,Z7020,(R u1 Z195 1)⟩,⟨Z1352,(R (R Z4558 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨Z2755,Z5866,Z2755,Z2755⟩⟩,⟨⟨(R u14 Z476 14),Z3762,Z7318,(R u14 Z476 14)⟩,⟨(R u29 Z1505 29),Z4708,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2252 12),Z5548,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2885,Z6412,Z2885,Z2885⟩⟩,⟨⟨(R Z933 u84 84),(R Z4011 u72 72),(R (R Z7556 u64 64) u128 128),(R Z933 u84 84)⟩,⟨Z1761,(R Z4849 u72 72),Z1761,Z1761⟩,⟨(R (R Z2458 u16 16) u64 64),Z5644,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3030,Z6680,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,Z6863,(R u1 Z45 1)⟩,⟨Z1195,Z4435,Z7770,Z1195⟩,⟨Z1945,(R Z5387 u84 84),Z1945,Z1945⟩,⟨Z2640,Z5785,Z2640,Z2640⟩⟩,⟨⟨(R u14 Z262 14),Z3595,(R (R Z7094 u64 64) u128 128),(R u14 Z262 14)⟩,⟨Z1390,Z4597,Z1390,Z1390⟩,⟨(R u106 Z2175 106),Z5472,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2778,Z6004,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z567 12),Z3811,Z7381,(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),(R (R Z4787 u72 72) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2293 u76 76),Z5574,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2942,(R Z6476 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z986 u84 84),(R Z4042 u72 72),Z7612,(R Z986 u84 84)⟩,⟨Z1819,(R Z4873 u72 72),Z1819,Z1819⟩,⟨(R u49 Z2502 49),(R (R Z5672 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3049,(R Z6736 u24 24),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z6918,(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z4470,(R (R Z7817 u64 64) u128 128),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5410 u84 84),Z1969,Z1969⟩,⟨Z2662,Z5809,Z2662,Z2662⟩⟩,⟨⟨(R Z321 u15 15),Z3642,Z7180,(R Z321 u15 15)⟩,⟨Z1440,(R (R Z4626 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2197,Z5498,Z2197,Z2197⟩,⟨Z2809,Z6080,Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3857,(R Z7505 u24 24),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z4808 u72 72),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2320 109),Z5596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2978 106),Z6552,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z7660 u24 24),(R u93 Z1076 93)⟩,⟨Z1835,(R Z4900 u72 72),Z1835,Z1835⟩,⟨(R u113 Z2521 113),Z5697,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3092,Z6777,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z6963,Z141⟩,⟨(R Z1329 u28 28),Z4512,(R (R Z7852 u64 64) u128 128),(R Z1329 u28 28)⟩,⟨Z2049,Z5431,Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R (R Z5832 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3691,(R Z7241 u28 28),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),(R (R Z4646 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z5519,Z2230,Z2230⟩,⟨Z2841,Z6216,Z2841,Z2841⟩⟩,⟨⟨Z895,Z3885,Z7529,Z895⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5620,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3002,Z6616,Z3002,Z3002⟩⟩,⟨⟨Z1125,Z4326,(R Z7691 u28 28),Z1125⟩,⟨Z1854,(R Z5335 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z5722,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6819 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38407 ok38407)
