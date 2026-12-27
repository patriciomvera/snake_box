import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38570 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 135805189939383) (lf 1108019660563857524) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 13087522846) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564831) (lf 7896026205547059920926) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 127557308735592) (lf 1728667) (lf 1728667))) (node (node (lf 13624500363) (lf 3522841) (lf 13624500363) (lf 13624500363)) (node (lf 130304812916909) (lf 1008911876090257472) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745223) (lf 9298167914032467279916) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 1098997064119549960) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3490125) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 954848888546885648) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879339946054) (lf 7527136373262611120182) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175145161) (lf 936831195797438484) (lf 16175145161) (lf 16175145161))) (node (node (lf 221203) (lf 116561319460899) (lf 221203) (lf 221203)) (node (lf 12416639157) (lf 16912449552) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 131955086458956) (lf 47834326425623) (lf 47834326425623)) (node (lf 202317723713644) (lf 1107982276363206692) (lf 202317723713644) (lf 202317723713644)))) (node (node (node (lf 1089541) (lf 1958079) (lf 8707836081472738623544) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1008900885470511148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581233) (lf 8855401012569777553438) (lf 1581233) (lf 1581233)) (node (lf 16980353237) (lf 1062930883167813640) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049483) (lf 3309861) (lf 95118293049483) (lf 95118293049483)) (node (lf 61027123585063) (lf 1008918479804039244) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906181) (lf 9298023799943902789678) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1098975075497836556) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 918828887084204048) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 123157516910646) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662989) (lf 936856484565254164) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 121506572181645) (lf 123151745310736) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 8264952078723155656732) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 9298167936022699835476) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 891809494383247398) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221798021) (lf 3195139) (lf 8707836088069808390212) (lf 13221798021)) (node (lf 127555698294948) (lf 1008913530592428078) (lf 127555698294948) (lf 127555698294948)) (node (lf 117111747322053) (lf 8855247897879028072492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827031) (lf 108863462883336) (lf 1827031) (lf 1827031))) (node (node (lf 43431850270727) (lf 3391797) (lf 43431850270727) (lf 43431850270727)) (node (lf 131403384971407) (lf 1080980471888609364) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 123156980039726) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 792723703900438542) (lf 1892455) (lf 1892455))) (node (node (lf 5838725143) (lf 3211625) (lf 5838725143) (lf 5838725143)) (node (lf 34638307581975) (lf 1080962874132037648) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 1135012667535769664) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091597) (lf 891809493309505558) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15101075613) (lf 918841536836894748) (lf 15101075613) (lf 15101075613)) (node (lf 4094074909) (lf 112160655638556) (lf 4094074909) (lf 4094074909)) (node (lf 53332287332425) (lf 129752774836232) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415221) (lf 882806693846089784) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13355901063) (lf 3522827) (lf 1071975472529522776) (lf 13355901063)) (node (lf 59926403964965) (lf 864791194952532022) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 918828887218683948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 1044942872669356040) (lf 15101272273) (lf 15101272273))) (node (node (lf 95668115988614) (lf 3547567) (lf 95668115988614) (lf 95668115988614)) (node (lf 16174817457) (lf 1135030264486920288) (lf 16174817457) (lf 16174817457)) (node (lf 130306960662733) (lf 7896125296833490157620) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911047) (lf 7305739393590442262542) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675913) (lf 3211639) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 1135017065582231568) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 117661166649416) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856700463) (lf 8707836062781040951318) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29140078338053) (lf 783715955963707422) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 108863463579718) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 1062958375522631750) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 936857586492817464) (lf 1335429)) (node (lf 10847144907794593103878) (lf 783720904101576748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 109961766567966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 1108015258624950299) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740152582155) (lf 3473693) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739076749) (lf 12885426211) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 98967723868206) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 936826797213990924) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3457359) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 1134992876326060048) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644899552838074382) (lf 7896125297933001785398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 109412288176133265261412394) (lf 936838892378947604) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269907) (lf 107212987154448) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 6715389547731715719196) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 1080980466318344270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194349) (lf 972891879727890468) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4630585349) (lf 2072801) (lf 9076861034940148318264) (lf 4630585349)) (node (lf 12416589991) (lf 11544059948) (lf 12416589991) (lf 12416589991)) (node (lf 614467) (lf 131951999451166) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 114359275798536) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093893) (lf 3227943) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328842320922066958) (lf 13690830915) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249747652) (lf 7896125293534955274286) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6778560549) (lf 936849886958518284) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1135001672419213328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 7527172407557188288576) (lf 14295916691) (lf 14295916691)) (node (lf 62129722466349) (lf 1098992668220751892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10551960965571011592206) (lf 548880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 819740899323330588) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 16174948529) (lf 936856485773213734) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 972891882009591878) (lf 1543577607)) (node (lf 7181017131) (lf 1135002774548742190) (lf 7181017131) (lf 7181017131)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 129754184122376) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863536651) (lf 3506487) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781442908838841073806) (lf 1135023665269669972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124496039062568972) (lf 8264961099116549947444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7047274535) (lf 936839991487938574) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 3359083) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 100060793061392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127590573) (lf 1107982275423682582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 123158188507292) (lf 1008892084880957468) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107741) (lf 1008892084881047580) (lf 8389107741) (lf 8389107741)) (node (lf 12691792317210438565960) (lf 114358738968590) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724936101522781798484) (lf 1044936280431722552) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4899020807) (lf 3211535) (lf 1108015264664830060) (lf 4899020807)) (node (lf 11068532865973856059428) (lf 1008913531129298998) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 954857684640317484) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 972886377069330440) (lf 942181) (lf 942181))) (node (node (lf 1224988445433233416) (lf 3293509) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3557187603) (lf 1135039055815114787) (lf 3557187603) (lf 3557187603)) (node (lf 121509793800333) (lf 963869282075787316) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 8781532962685419290638) (lf 15503777959) (lf 15503777959))) (node (node (lf 5972877321) (lf 3342711) (lf 5972877321) (lf 5972877321)) (node (lf 7010591510958326464662) (lf 1135019264605519888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 138551887888456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194347) (lf 9076897045045469675542) (lf 16175194347) (lf 16175194347))) (node (node (lf 88255274414894044026257412) (lf 864780749256523806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 9297933719155262193694) (lf 4228309039) (lf 4228309039)) (node (lf 778315) (lf 129754184507500) (lf 778315) (lf 778315)) (node (lf 65427854778423) (lf 118761215885400) (lf 65427854778423) (lf 65427854778423))))) (node (node (node (node (lf 1335431) (lf 14020088513050138345532) (lf 9076689898154307928120) (lf 1335431)) (node (lf 11745419399) (lf 878307491996762156) (lf 11745419399) (lf 11745419399)) (node (lf 12953575609) (lf 112160789856286) (lf 12953575609) (lf 12953575609)) (node (lf 6241820701) (lf 114358604627976) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740957921293) (lf 3408159) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 1135012670153392192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 8264961095818015064110) (lf 114912455614661) (lf 114912455614661)) (node (lf 1597603) (lf 6789140486433576091660) (lf 1597603) (lf 1597603))) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 918821190502694928) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 12214452278) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943819) (lf 891809493175287828) (lf 16040943819) (lf 16040943819))) (node (node (lf 10478164980977407000588) (lf 98966985670672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 14362001486) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 1098992669294493732) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2483200005) (lf 1843393) (lf 9002902928456405270596) (lf 2483200005)) (node (lf 15637815461) (lf 1135014320024813612) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 6510338127) (lf 828752495148040200) (lf 6510338127) (lf 6510338127))) (node (node (lf 918820095354028164) (lf 3375405) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524510351) (lf 123156241842254) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 1080959575597367342) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 1098992667683880972) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248530) (lf 3514795) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857884217955877012) (lf 954858784151683088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 918839882334961728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057873101) (lf 9003074038853966594068) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12819095703) (lf 138551552344080) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 9076770979996205891734) (lf 9298240000213807661152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 1071971071664439334) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1098992671576195142) (lf 4764852231)) (node (lf 11611234443) (lf 954862087988478004) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520556818520) (lf 882806686598234120) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 81605370723237347941498886) (lf 3473723) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702701) (lf 14362001475) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323595) (lf 7822284277342989189172) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798663) (lf 114361021612046) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 3408241) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 1135007169977434128) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 138551351017536) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368016167084) (lf 9002839852772854530070) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 319523) (lf 10469531676) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 116558702215196) (lf 16980123837) (lf 16980123837)) (node (lf 123709622493385) (lf 96767426347030) (lf 123709622493385) (lf 123709622493385)) (node (lf 134706483601589) (lf 1107986675215024184) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9740205138888510980100) (lf 3457297) (lf 8781713147352444665944) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 13087719478) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 1135001672419491884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843843) (lf 127557308317704) (lf 843843) (lf 843843))) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 16913031292) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 8265096207105371308084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621353597059760200) (lf 1044949472289554446) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5973155861) (lf 3375485) (lf 5973155861) (lf 5973155861)) (node (lf 9076653869361651826838) (lf 1080980466318344208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 8265096220299510841420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194287) (lf 882802294994272292) (lf 16175194287) (lf 16175194287))) (node (node (lf 12148056197) (lf 107212987547678) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 8855220868584682405918) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 1062950677531951160) (lf 1827037) (lf 1827037)) (node (lf 1684411688424226870) (lf 134154378674292) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1597579) (lf 2023663) (lf 1071971072872398904) (lf 1597579)) (node (lf 15503515783) (lf 94568939372588) (lf 15503515783) (lf 15503515783)) (node (lf 1581245) (lf 1134993975838097438) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 96766955520008) (lf 15101305045) (lf 15101305045))) (node (node (lf 80999653353768227677749252) (lf 3522847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 13422362691) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 864786791201767470) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 891809492638416908) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704687637) (lf 3539287) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 1134993975837704208) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 9298113876334496874550) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941613) (lf 1098975076034707476) (lf 1941613) (lf 1941613))) (node (node (lf 12684861589) (lf 112163272884240) (lf 12684861589) (lf 12684861589)) (node (lf 417835) (lf 95667980976156) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 1135039055815114830) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 8781623046772594769956) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11074117765) (lf 16175079617) (lf 1071971073677705284) (lf 11074117765)) (node (lf 1044936280432230564) (lf 107214061289518) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6375989279) (lf 114360349671432) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3359023) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 138549404860494) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 116559910174766) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 792714907807285262) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563219) (lf 3228003) (lf 2080563219) (lf 2080563219)) (node (lf 31339772698647) (lf 1135002771930857488) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 9298077853035035983936) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307900154029) (lf 936838892513165334) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8191210140077751713934) (lf 810737553593761820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 9298059818845317169180) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348821) (lf 108862053597192) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 8707836071577133973542) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 9076861042636729712710) (lf 10134610055)) (node (lf 15771984011) (lf 1008913530995081268) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 8855301941074556616748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 1044936275599491080) (lf 15101305049) (lf 15101305049))) (node (node (lf 783713206178758790) (lf 3440961) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16174686383) (lf 15033172035) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871693) (lf 9298023803242437673012) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577798375) (lf 1071953477867782158) (lf 16577798375) (lf 16577798375))) (node (node (lf 963870386419851410) (lf 3195253) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669463) (lf 12885426192) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007239381) (lf 963880277192065096) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007367613317292) (lf 9002902903167637831702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1368227) (lf 1135014318951071772) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 8855446047466539712540) (lf 12684992669) (lf 12684992669)) (node (lf 123159866687688) (lf 101166881374235) (lf 123159866687688) (lf 123159866687688)) (node (lf 134705544077493) (lf 1044942877501489220) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11476770955) (lf 3391763) (lf 9003074085033454960744) (lf 11476770955)) (node (lf 130303739125925) (lf 105558351306816) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 135253889826824) (lf 1990885) (lf 1990885))) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 810733698323546128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 9298167918430513791028) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638257865) (lf 8707836058382994440206) (lf 15638257865) (lf 15638257865))) (node (node (lf 1261056277933637640) (lf 3473789) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 3825655861) (lf 15033171984) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 117661435084876) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1044931881579905060) (lf 1974385) (lf 1974385))) (node (node (lf 125906229502117) (lf 1080953531370700830) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8264952079822667284510) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 114362498113606) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1071975470382039128) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 1106053) (lf 1112522164304265398) (lf 7305793459875714990136) (lf 1106053)) (node (lf 56628540203047) (lf 1134996726899245086) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 8264961087021922041886) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 129756331991148) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3375389) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 1008913531800387648) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 131952938975276) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 1062977062656868360) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3539277) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 1008892084880637968) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423038629232654) (lf 8265006136212335362102) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080992019110461640) (lf 7969669061156398088212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 221195) (lf 89620666875920) (lf 221195) (lf 221195)) (node (lf 12953526455) (lf 86871887822876) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 9298239989218691383372) (lf 65426780905495) (lf 65426780905495)) (node (lf 202317723713640) (lf 936849888569131044) (lf 202317723713640) (lf 202317723713640)))) (node (node (node (lf 872488965) (lf 16577847519) (lf 8781623057767711047736) (lf 872488965)) (node (lf 11879637157) (lf 1008913530458210348) (lf 11879637157) (lf 11879637157)) (node (lf 1597507) (lf 117658348077086) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 1098959680723648520) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093899) (lf 3326245) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 8265042160611307880494) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 1107982274752593932) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 94563234840592) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 9298167919530025418806) (lf 5839151123) (lf 5839151123)) (node (lf 62129722662957) (lf 9002893894868871446548) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 8117414155484147122316) (lf 123158389325840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 8855247889082935050268) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 131955623329876) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145169) (lf 114361021808678) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 882795696851353733) (lf 3219847) (lf 9002983993249698086980) (lf 882795696851353733)) (node (lf 1400875) (lf 11678277678) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 98967589650476) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 13960085512) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603766799) (lf 3424565) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 14228414548) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 9298167915131978907694) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944167) (lf 6789140487533087719438) (lf 7449944167) (lf 7449944167))) (node (node (lf 5838921751) (lf 3260777) (lf 5838921751) (lf 5838921751)) (node (lf 65424633159703) (lf 12080021520) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 8265096213702441074752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091565) (lf 114361021677590) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12886196380) (lf 85767142006812) (lf 12886196380) (lf 12886196380)) (node (lf 8389107765) (lf 9298077833243826683932) (lf 8389107765) (lf 8389107765)) (node (lf 6510288981) (lf 96767426265100) (lf 6510288981) (lf 6510288981)) (node (lf 64329148440629) (lf 891813893100847160) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 1108004269548552280) (lf 13356032135)) (node (lf 33538124849165) (lf 864791188510081078) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843417) (lf 1062957271447273480) (lf 1843417) (lf 1843417))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 16107462768) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301325) (lf 8265060178308352278580) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911015) (lf 936849887092736014) (lf 16040911015) (lf 16040911015))) (node (node (lf 3825393685) (lf 3252619) (lf 3825393685) (lf 3825393685)) (node (lf 135802505322663) (lf 112155421147152) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 123158724870216) (lf 134705007206597) (lf 134705007206597)) (node (lf 61030076637231) (lf 9002983967960930648086) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 55528894341157) (lf 878297595452440606) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 138548935098396) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 13960085659) (lf 1007709) (lf 1007709)) (node (lf 1135041811574325428) (lf 1071965574777389126) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 7969885253729721565240) (lf 1597573)) (node (lf 10847144912192639614982) (lf 810742501865848876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028284) (lf 918821190637289502) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389402717) (lf 1108015261108060268) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559941) (lf 3490077) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884109) (lf 12886237248) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 7527091332868290822190) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 792714907673067532) (lf 1925283) (lf 1925283))) (node (node (lf 1946329107) (lf 3539279) (lf 1946329107) (lf 1946329107)) (node (lf 93091568025198314593337380) (lf 774706000279355408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 8265060179407863906358) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 107213926793232) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 7379472334386467536924) (lf 499755) (lf 499755)) (node (lf 103367511432038939215052822) (lf 14227767374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107185) (lf 1044949473765949476) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1409392645) (lf 2072769) (lf 936857587298123844) (lf 1409392645)) (node (lf 15637815463) (lf 11543273516) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 9298239963929923944478) (lf 680003) (lf 680003)) (node (lf 9298167940976408625308) (lf 972859988789870600) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112711552835717) (lf 3260711) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594852366) (lf 13691805772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296258756) (lf 112161863598126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906709733) (lf 7969822179145682452492) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283269) (lf 3440993) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 819750793317302288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 900825483825446976) (lf 16309215443) (lf 16309215443)) (node (lf 68726792429645) (lf 8707836061681529323540) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10551960982613777399830) (lf 1597456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 131955757547606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8892402629997261095088) (lf 936857585284857894) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1044949476047650886) (lf 2617319431)) (node (lf 3154468875) (lf 819754099167117364) (lf 3154468875) (lf 3154468875)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 130853695766536) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863536647) (lf 3359035) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959783715651726) (lf 1135023667417153620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153036) (lf 100067638165556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986864231) (lf 8560036925811680657422) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782145171) (lf 3244399) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 954863182198259728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 123158187999296) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307497500845) (lf 7305739397988488773654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15033958558) (lf 1080949679992627228) (lf 15033958558) (lf 15033958558)) (node (lf 12953559221) (lf 10469621788) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509781) (lf 96767426330644) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724904574675183108148) (lf 1062950678941237304) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1140924421) (lf 3244303) (lf 1108016364176457838) (lf 1140924421)) (node (lf 11068532857727317475340) (lf 1080963977066709046) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127007083520135) (lf 963864884029276204) (lf 127007083520135) (lf 127007083520135)) (node (lf 827459) (lf 1044943972181000200) (lf 827459) (lf 827459))) (node (node (lf 149534722342924) (lf 3342661) (lf 149534722342924) (lf 149534722342924)) (node (lf 3691405331) (lf 1135039060579942512) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 1080962874132250676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 936857583674245134) (lf 1908841) (lf 1908841))) (node (node (lf 5973155863) (lf 3449251) (lf 5973155863) (lf 5973155863)) (node (lf 9076653869361651925158) (lf 116553870327824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 963882476215320652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192090799) (lf 792724804888477732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12148121765) (lf 918821190502998046) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 7822203200455068467230) (lf 4228309023) (lf 4228309023)) (node (lf 1007711) (lf 130853696135278) (lf 1007711) (lf 1007711)) (node (lf 1684411689229664310) (lf 127557308907624) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 1597575) (lf 114852565098911132447113276) (lf 972891881070067768) (lf 1597575)) (node (lf 15503581351) (lf 900827139401121836) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 1008893184392675358) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 96766552817672) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143965709) (lf 3440927) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125765) (lf 100067235512366) (lf 119310502125765) (lf 119310502125765)) (node (lf 8929278100447367282850) (lf 936838891842076684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1946329093) (lf 3408215) (lf 1946329093) (lf 1946329093)) (node (lf 134702591025331) (lf 86866653331472) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 1135007169977630774) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943787) (lf 114361021661204) (lf 16040943787) (lf 16040943787))) (node (node (lf 10478164998020038606868) (lf 105564055535632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 7895990175650529263644) (lf 516139) (lf 516139)) (node (lf 122610110881991) (lf 15033172046) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194321) (lf 1107999868549251108) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630683653) (lf 16980517089) (lf 972891881875374148) (lf 4630683653)) (node (lf 15637880997) (lf 878301994572759086) (lf 15637880997) (lf 15637880997)) (node (lf 1728707) (lf 783720898397323308) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 114360215437320) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828891447050372) (lf 3391789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221931) (lf 1335374) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 11677581358) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 8707836057283482812428) (lf 16443613413) (lf 16443613413))) (node (node (lf 954862087049461892) (lf 3539297) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 963865983540641808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 9076861015148939018260) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14966579351) (lf 711654507528044572) (lf 14966579351) (lf 14966579351)) (node (lf 855787295240175770) (lf 8265006121918684200988) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061472918) (lf 138553498501216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 1098992669428711462) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 1107999870830952518) (lf 2617434119)) (node (lf 15772000427) (lf 954870335466537012) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556802136) (lf 891813885987192840) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 81605370723245044522893318) (lf 3350935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751783085) (lf 14362894422) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 8265006135112823734324) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798631) (lf 972874286065451022) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 3457393) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 918839882200645648) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 8265060189303468556360) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855504637150434525356) (lf 9076626829067826954262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 352291) (lf 13087506460) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 9298113862040845713436) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 96768030367780) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461525) (lf 891820490170613828) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1006739467) (lf 3490065) (lf 9003074076237361938520) (lf 1006739467)) (node (lf 97318390292621) (lf 1135007172595253302) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 7896161321232462676012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 129756331606024) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1543675923) (lf 3260743) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 711654505045000208) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 116560312827956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621357445551800392) (lf 1062963870799069198) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5973155849) (lf 3391869) (lf 5973155849) (lf 5973155849)) (node (lf 9076653868811560468630) (lf 14227767312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 116561923440716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16040943791) (lf 891809494249029668) (lf 16040943791) (lf 16040943791))) (node (node (lf 15369412773) (lf 954849988058832926) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 95668115193886) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 114362363895876) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 135253890302070) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335443) (lf 2023647) (lf 1098992670636671032) (lf 1335443)) (node (lf 100617059360903) (lf 107213927071788) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 7896161313535881281566) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 828743699054886920) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000833945388945089052676) (lf 3178789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 13423370312) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906183) (lf 8265006131814288850990) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 114361021595660) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465157) (lf 3211609) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 783720896249823248) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 8265105215404137693238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727060930667) (lf 936849887495389204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14832345237) (lf 10939383824) (lf 14832345237) (lf 14832345237)) (node (lf 352283) (lf 9297942725255005323292) (lf 352283) (lf 352283)) (node (lf 135804250415255) (lf 16912449614) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 8707908128071660404772) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221601413) (lf 138554573062336) (lf 1098992671441977412) (lf 13221601413)) (node (lf 127555161342116) (lf 954858789453594670) (lf 127555161342116) (lf 127555161342116)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1062940778772611080) (lf 15101321431) (lf 15101321431))) (node (node (lf 25839664226315) (lf 3457327) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403519221903) (lf 138546787237955) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 8265105211006091182126) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 936830095883141134) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691175955) (lf 3309923) (lf 3691175955) (lf 3691175955)) (node (lf 65424767508519) (lf 864790088797028368) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 1008911876090347584) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091621) (lf 936839992024809494) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12953313437) (lf 864780749122306076) (lf 12953313437) (lf 12953313437)) (node (lf 4362575901) (lf 918820091125661724) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 13959913480) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 8781623047872106397734) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 9076897071433748742214) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 12080930868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 105564659515436) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 891820483057057800) (lf 15101305041) (lf 15101305041))) (node (node (lf 86871016292486) (lf 3473729) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607919) (lf 15033983072) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510062301381) (lf 8265042163909842763828) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257863) (lf 1098975075632054286) (lf 15638257863) (lf 15638257863))) (node (node (lf 963870385950048390) (lf 3277173) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 1135012667535654928) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 13422411848) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 972891878788366358) (lf 1957999) (lf 1957999))) (node (node (lf 1400995) (lf 774708756708950046) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 123155772080156) (lf 16980091053) (lf 16980091053)) (node (lf 123159866671304) (lf 101166882185272) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980628) (lf 114362498285638) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13624254603) (lf 3424531) (lf 9076861061328427384936) (lf 13624254603)) (node (lf 97318390243469) (lf 954868679756505152) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 117659287601196) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1044953867785797640) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 3539273) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 819740897712504848) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 131953475846196) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789388489) (lf 9076861011850404134926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1261056277933621256) (lf 3506557) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362543159) (lf 1135030259721961488) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 1062946280089419812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125906229436549) (lf 1080971123556745246) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564855) (lf 8855247890182446678046) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 972886381565771846) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 1108004267401068632) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 1138821) (lf 1024123) (lf 936856486981173304) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1134993975838007326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 999920077649821850) (lf 1044953871208480856) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1155085) (lf 3391773) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1080969474624847936) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 138550008840236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 1099008059235991560) (lf 1892515) (lf 1892515))) (node (node (lf 14161436819) (lf 3359055) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 1080949679992307728) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879339945998) (lf 105565330604086) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1925227) (lf 792723704303091732) (lf 1925227) (lf 1925227))) (node (node (lf 1286299) (lf 89620801110032) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 9297870667660967264284) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215151174) (lf 138552156323916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 202317723697256) (lf 936856485638996004) (lf 202317723697256) (lf 202317723697256)))) (node (node (node (lf 1409359877) (lf 135255903944894) (lf 9002983986652628320312) (lf 1409359877)) (node (lf 12416508069) (lf 1080971124496269356) (lf 12416508069) (lf 12416508069)) (node (lf 565315) (lf 123155906297886) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 96767089754120) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142112669538808283150) (lf 1080976073842098252) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 109962840309806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 7231952416195958210572) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3318163) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 1080958476085461008) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 131953610063926) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930637) (lf 936857584076898324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302559) (lf 131948912074768) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 122609976533143) (lf 9298239993616737894484) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175145137) (lf 972874287676063782) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1105927) (lf 3293443) (lf 8707908145663846449220) (lf 1105927)) (node (lf 3154485291) (lf 11677491246) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 9297969755648862617644) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 118759067680776) (lf 1826975) (lf 1826975))) (node (node (lf 43432789811215) (lf 3359031) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 14227767363) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153092) (lf 131953073193006) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986815079) (lf 936838891976294414) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3309929) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 1135006070465789968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 116561118134336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057627309) (lf 972874286602321942) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15033680028) (lf 107212853329948) (lf 15033680028) (lf 15033680028)) (node (lf 4094009373) (lf 954848888547295260) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 114359612309516) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300533) (lf 114361558761528) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 891803995751956615) (lf 3195149) (lf 1062977069367787624) (lf 891803995751956615)) (node (lf 59926403915789) (lf 100066497511478) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 112161729380396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843409) (lf 1098986069003108360) (lf 1843409) (lf 1843409))) (node (node (lf 9346855575561) (lf 3195205) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 16107044931) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 112162266251316) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 7969822180245194080270) (lf 16577781959) (lf 16577781959))) (node (node (lf 5972877333) (lf 3277175) (lf 5972877333) (lf 5972877333)) (node (lf 135802505322647) (lf 1080976068271767568) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 9298167929425630068808) (lf 121510330671253) (lf 121510330671253)) (node (lf 61029808201775) (lf 8707908120375079010326) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10773348923200854310916) (lf 819744752982736926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 8855211861385427648542) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 118759068229720) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1098987172541661254) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 8560181064089500958776) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 819749701120606252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 7896125284738862252062) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321693) (lf 1108015258960576620) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740152582149) (lf 3522845) (lf 24740152582149) (lf 24740152582149)) (node (lf 6936768500368374268044) (lf 12885450816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 819750794927980590) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 792716007184711692) (lf 1990851) (lf 1990851))) (node (node (lf 3556941843) (lf 3391829) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025198314593337364) (lf 783713199668314128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 112162400469046) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906726091) (lf 9002758786880050085908) (lf 15906726091) (lf 15906726091))) (node (node (lf 1286173) (lf 95668450738192) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 7895981168451274506268) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 1135023662652096590) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194345) (lf 1062963872275464228) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483134469) (lf 1974497) (lf 7969885260326791331908) (lf 2483134469)) (node (lf 15637880999) (lf 13087637548) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 138549069316126) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1062931982679457800) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3309863) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567594819598) (lf 1135019269370642508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044953874766045382) (lf 963865983540903982) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443580645) (lf 972891878117277708) (lf 16443580645) (lf 16443580645))) (node (node (lf 810733704834072708) (lf 3473761) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 864786790262095888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 68726792233005) (lf 9002983966861419020308) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777399822) (lf 138549404860432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 9297978754052024352796) (lf 1466539) (lf 1466539)) (node (lf 8191327264458147414166) (lf 138552827412566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 972891879862108198) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 1062963874557165638) (lf 4764803079)) (node (lf 7181033515) (lf 864790095440904244) (lf 7181033515) (lf 7181033515)) (node (lf 117111747289221) (lf 100067101294636) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 134152230699016) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863667727) (lf 3391803) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 1080981569252753494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601103884) (lf 7527136372163099492404) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927751) (lf 828759097989333006) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 3285391) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 1080963973643681808) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 9298167925027583557696) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127393965) (lf 936849887629606934) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15033958556) (lf 1080971123422527516) (lf 15033958556) (lf 15033958556)) (node (lf 12953559213) (lf 1134992876326469660) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764553) (lf 828743699054944276) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576213) (lf 1071957878195994680) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4899020805) (lf 3375377) (lf 8707908156658962727000) (lf 4899020805)) (node (lf 11068532865973856059404) (lf 12215148598) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127008023044231) (lf 1080958476085739564) (lf 127008023044231) (lf 127008023044231)) (node (lf 827427) (lf 1098987168514752520) (lf 827427) (lf 827427))) (node (node (lf 149534722342920) (lf 3162439) (lf 149534722342920) (lf 149534722342920)) (node (lf 12282405043) (lf 16912769148) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 12080234548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040712) (lf 9076689875064563744782) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3825377289) (lf 3187075) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 638992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 1080976068271784012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194343) (lf 936839992964333604) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611185285) (lf 918841536971112478) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 680011) (lf 134152231018612) (lf 680011) (lf 680011)) (node (lf 1684411689229533238) (lf 129756332163180) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 1204363) (lf 16980549869) (lf 1044949475108126776) (lf 1204363)) (node (lf 12282290311) (lf 918828892922937388) (lf 12282290311) (lf 12282290311)) (node (lf 1581247) (lf 1080950779504345118) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 114358738862088) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3473695) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1080973874818842696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 792724803277864972) (lf 1876069) (lf 1876069))) (node (node (lf 3557007381) (lf 3424599) (lf 3557007381) (lf 3557007381)) (node (lf 99517816152213) (lf 1080950779503951888) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 8265096208204882935862) (lf 131955422757064) (lf 131955422757064)) (node (lf 15772246187) (lf 972874286468104212) (lf 15772246187) (lf 15772246187))) (node (node (lf 10478164998020038606860) (lf 109964249595920) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 8264925057125391384604) (lf 516123) (lf 516123)) (node (lf 122610110881943) (lf 1135030259721961550) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194289) (lf 8560262117887677497380) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 4630814725) (lf 16980517057) (lf 1044949475913433156) (lf 4630814725)) (node (lf 15637881009) (lf 864786796906020910) (lf 15637881009) (lf 15637881009)) (node (lf 1613893) (lf 7822203208151649861676) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 1062939679260966920) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828892453707914) (lf 3457325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015240155303) (lf 639043) (lf 105015240155303) (lf 105015240155303)) (node (lf 7181279307) (lf 1135002771931119662) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 8707908114877520871436) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087519248516) (lf 3162467) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 1080959575597105168) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 8855355995265201438784) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639757) (lf 9076897043945958047764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12819095695) (lf 878296495806578716) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 138554572243056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 1107999868683468838) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 11745452171) (lf 963869287243235380) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 864785691690139692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 114361557778440) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3375425) (lf 96217938911371) (lf 96217938911371)) (node (lf 132503030849709) (lf 1135024766928781398) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 8855301945472603127860) (lf 130305886871749) (lf 130305886871749)) (node (lf 6912794663) (lf 1044931880103510030) (lf 6912794663) (lf 6912794663))) (node (node (lf 819742003734659206) (lf 3482023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 105558351282192) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 112163608428616) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007368015970476) (lf 936856484699471894) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 417827) (lf 1134996726765027356) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 8855401011470265925660) (lf 12685058205) (lf 12685058205)) (node (lf 123159866687700) (lf 114360216412196) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664461493) (lf 114362364067908) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 80396297311661228071944203) (lf 3522833) (lf 9076861052532334362712) (lf 80396297311661228071944203)) (node (lf 130304007577771) (lf 918841539252813888) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 116559775957036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 130855843250184) (lf 1892581) (lf 1892581))) (node (node (lf 3422724115) (lf 3293511) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 774704900767711248) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 117659824472116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 1071971070053826574) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1261038683465875464) (lf 3416479) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515577) (lf 1135023662652096528) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 9298113888429124780108) (lf 1761367) (lf 1761367)) (node (lf 16040911023) (lf 114361021792292) (lf 16040911023) (lf 16040911023))) (node (node (lf 15369281669) (lf 1008895937332641822) (lf 15369281669) (lf 15369281669)) (node (lf 1581247) (lf 9297942726354516951070) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 972885277557686299) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 1044953872617767000) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1597587) (lf 2023615) (lf 1107999869891428408) (lf 1597587)) (node (lf 127005875364007) (lf 954870334929666092) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526449) (lf 116558836432926) (lf 12953526449) (lf 12953526449)) (node (lf 15101304989) (lf 114359141564424) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 1135017070347386952) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 8855301942174068244526) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 972874285931233292) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3277145) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 810742494416699408) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 62129722712141) (lf 7969822183543728963604) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12684861581) (lf 116561319460880) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558540946620442) (lf 7527082315773431414812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164807) (lf 117661971955796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177937) (lf 9076861023945032040484) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 1107999870696734788) (lf 11074183301)) (node (lf 127555698213028) (lf 963877534318641198) (lf 127555698213028) (lf 127555698213028)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 101166881374216) (lf 1843423) (lf 1843423))) (node (node (lf 43431850270731) (lf 3506479) (lf 43431850270731) (lf 43431850270731)) (node (lf 96218744414351) (lf 138551552344142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 8855401021365870575662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 792716007318929422) (lf 15369543845) (lf 15369543845))) (node (node (lf 5838659603) (lf 3342691) (lf 5838659603) (lf 5838659603)) (node (lf 65424767508503) (lf 98961281417232) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 1080969471202017344) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057823949) (lf 828759098526203926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15100797085) (lf 878307490923020316) (lf 15100797085) (lf 15100797085)) (node (lf 8389140541) (lf 7896125283639350624284) (lf 8389140541) (lf 8389140541)) (node (lf 6510288983) (lf 118757658394632) (lf 6510288983) (lf 6510288983)) (node (lf 1108019665060905138) (lf 8707908129171172032550) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1044953874765250648) (lf 13355835527)) (node (lf 1417261) (lf 12080144436) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 109962706092076) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843421) (lf 114362363183112) (lf 1843421) (lf 1843421))) (node (node (lf 95667109314694) (lf 3506497) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953460909) (lf 1135030262339436640) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 109963242962996) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 1107982274886811662) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870386419851398) (lf 3309941) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968418983) (lf 1008916274136809488) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 1135017065582280776) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856929839) (lf 1062963871335940118) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1466531) (lf 774706001822973982) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 9298167905236374257692) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 101166881923128) (lf 778333) (lf 778333)) (node (lf 1135041812513980596) (lf 972886382975057990) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11476787339) (lf 3408153) (lf 9076870070726705397868) (lf 11476787339)) (node (lf 130304007577765) (lf 963875879145463872) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1062968266563715080) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3391821) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 864776894657298448) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232104501263) (lf 138550545711156) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175145189) (lf 792716007721582612) (lf 16175145189) (lf 16175145189))) (node (node (lf 237595) (lf 3539325) (lf 237595) (lf 237595)) (node (lf 4362543157) (lf 16107044880) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 123158993305676) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171752) (lf 1071953479344177188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 8412526040113556504708) (lf 10940039198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 1099008063262589036) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 1204357) (lf 1007723) (lf 8560172056890246201400) (lf 1204357)) (node (lf 10847144912193109418018) (lf 1135014319085289502) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047702584) (lf 105563719991326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 1062968269717995608) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559947) (lf 3440925) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884133) (lf 1080971125838446656) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 7896017207143898185774) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 1108015258624950280) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3408207) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 10469212176) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879339913230) (lf 109963377180726) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449976939) (lf 6789140490831622602772) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 86865915133968) (lf 1302683) (lf 1302683)) (node (lf 105565532897460) (lf 6420241642551826022428) (lf 105565532897460) (lf 105565532897460)) (node (lf 103366625961301253300994070) (lf 963886874261880910) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 936857585150640164) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483101701) (lf 2072817) (lf 9076770962947600744504) (lf 2483101701)) (node (lf 15637733541) (lf 11543085091) (lf 15637733541) (lf 15637733541)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 828744798566531080) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 13691543628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 972891882211819716) (lf 7822338317239982850094) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7852564517) (lf 7305739392490930634764) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3375457) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 11543085072) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 138550679928886) (lf 16309199059) (lf 16309199059)) (node (lf 68727060930605) (lf 972891878654148628) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10551816850382935736334) (lf 1335312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 135804653068439) (lf 138552693194836) (lf 135804653068439) (lf 135804653068439)) (node (lf 132506789224625) (lf 936849888703348774) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9076861041537218084932) (lf 1006706695)) (node (lf 3020251147) (lf 13087653934) (lf 3020251147) (lf 3020251147)) (node (lf 125908377215173) (lf 819749695416352812) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 127555160834056) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3424567) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 14228676692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052438445024641036) (lf 138550143057966) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047274567) (lf 792724803412082702) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 3342697) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 864791188308672528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 9298113881832055013440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590605) (lf 1062946279149895702) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 123158188507292) (lf 954852741669879836) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107757) (lf 963856087936253980) (lf 8389107757) (lf 8389107757)) (node (lf 6510288969) (lf 96767426281486) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 972878686393663544) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1140924423) (lf 3162383) (lf 1099008065410072684) (lf 1140924423)) (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023060679) (lf 9298077842039919706156) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 114362497417224) (lf 843877) (lf 843877))) (node (node (lf 1224988445433233416) (lf 3260741) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 16107724912) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 9298077846437966217268) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 936856484162600974) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825393673) (lf 3309943) (lf 3825393673) (lf 3825393673)) (node (lf 135801968320663) (lf 13690830864) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 131954818023496) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503521126143666995246) (lf 9076861016248450646038) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10773348927598900822020) (lf 819741998096760862) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 127555161251944) (lf 778323) (lf 778323)) (node (lf 65428660084791) (lf 1107994371796418630) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1204359) (lf 14020088513050675216444) (lf 9002902921859335503928) (lf 1204359)) (node (lf 12282355879) (lf 864785697394393132) (lf 12282355879) (lf 12282355879)) (node (lf 175926223011896) (lf 8265060166213724373022) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369941) (lf 96766418583560) (lf 8389369941) (lf 8389369941))) (node (node (lf 42332338626565) (lf 3359007) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709976289488486564) (lf 13087801408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101460469257547055112) (lf 7822239238048180518958) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1990819) (lf 792723703766220812) (lf 1990819) (lf 1990819))) (node (node (lf 5704425491) (lf 3424597) (lf 5704425491) (lf 5704425491)) (node (lf 101716973740197) (lf 810734797835190288) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 1008906378532208694) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726059) (lf 828759098391986196) (lf 15906726059) (lf 15906726059))) (node (node (lf 10478020865789331144716) (lf 107214061027344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 8264916049926136627228) (lf 1007677) (lf 1007677)) (node (lf 135804250415315) (lf 1080981565829988430) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192074449) (lf 1071971071530221604) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630618117) (lf 1974465) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 12416589989) (lf 1135001675037114412) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 6715398563727063498796) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 96768029392904) (lf 6510338135) (lf 6510338135))) (node (node (lf 774704907278172292) (lf 3326247) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524510375) (lf 116561319460942) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874766045380) (lf 1008901980485697582) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241477) (lf 1062963870664851468) (lf 15638241477) (lf 15638241477))) (node (node (lf 954848892909928580) (lf 3490145) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002839869819446395028) (lf 95662746484752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 9298059838636526469184) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091627) (lf 8707908119275567382548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546511) (lf 138546787147792) (lf 10671546511) (lf 10671546511)) (node (lf 1466523) (lf 7527136358968959959068) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571222) (lf 131956428636256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 1062963872409681958) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 1071971073811923014) (lf 2617368583)) (node (lf 11745468587) (lf 918841538447507508) (lf 11745468587) (lf 11745468587)) (node (lf 125907840311429) (lf 9297978762848117375020) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556818524) (lf 135251742343176) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 81604190059559036492267526) (lf 3440955) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 14362632278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 864790089736650804) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927719) (lf 891809492772634638) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 3375473) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 12214255632) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530389) (lf 131954281152576) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368016167116) (lf 7969822184643240591382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 303139) (lf 10940022812) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 8265096193911231774748) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 828743703551475732) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 1098979475960266808) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4899086345) (lf 3408145) (lf 8781695132953935151192) (lf 4899086345)) (node (lf 11068532865973856010252) (lf 12214362166) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575462789314) (lf 11543363628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942183) (lf 118761215164424) (lf 942183) (lf 942183))) (node (node (lf 149534722326536) (lf 3211591) (lf 149534722326536) (lf 149534722326536)) (node (lf 12148170899) (lf 16912449603) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1135006070466002996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960349040712) (lf 972891878251495438) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5972860937) (lf 3219847) (lf 5972860937) (lf 5972860937)) (node (lf 9076626847213796245654) (lf 138546787237904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 13690847308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192058031) (lf 828759099465728036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15369347237) (lf 89620801503262) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 8264925058224903012382) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 135251742646390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 130855843790958) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335435) (lf 1139544861982818492) (lf 1062963873617641528) (lf 1335435)) (node (lf 15503646887) (lf 918841537910636588) (lf 15503646887) (lf 15503646887)) (node (lf 12953559217) (lf 10603839518) (lf 12953559217) (lf 12953559217)) (node (lf 8389369885) (lf 675621309442588680) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3490079) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 13423108168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013063) (lf 7527136368864564609070) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 828759097855115276) (lf 7315726437) (lf 7315726437))) (node (node (lf 5704491029) (lf 3490135) (lf 5704491029) (lf 5704491029)) (node (lf 134702322573477) (lf 10603446288) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430988) (lf 116560447045686) (lf 131956429430988) (lf 131956429430988)) (node (lf 1071986469458493610) (lf 1062946279015677972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10537312397) (lf 112155286855696) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 8855220867485170778140) (lf 1007679) (lf 1007679)) (node (lf 135804250415303) (lf 16107044942) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507191877809) (lf 8707836070477622345764) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10000375941) (lf 16980385985) (lf 1062963874422947908) (lf 10000375941)) (node (lf 101166882275492) (lf 95668451000366) (lf 101166882275492) (lf 101166882275492)) (node (lf 46734412161093) (lf 7895990184446622285868) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 96768163627016) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828892453707908) (lf 3522861) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524477583) (lf 1597518) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 7896161322331974303790) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 9076861010750892507148) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 11677319184) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 112163071557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127639725) (lf 792723704437309462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14966579343) (lf 783715955829489692) (lf 14966579343) (lf 14966579343)) (node (lf 4362575925) (lf 109961632350236) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 11812429832) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 9002983994349209714758) (lf 4765048839)) (node (lf 15772016811) (lf 1008905279020490804) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305049) (lf 972878680487821320) (lf 15101305049) (lf 15101305049))) (node (node (lf 96217938911367) (lf 3408193) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460911) (lf 15033720928) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 105565196386356) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927463) (lf 1062946278613024782) (lf 16040927463) (lf 16040927463))) (node (node (lf 963857191810515078) (lf 3539313) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669479) (lf 1080969471201902608) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 9298077857433082495048) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298226494919463764140) (lf 936857584211116054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1351843) (lf 1134992876326379548) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 117658213859356) (lf 16980091061) (lf 16980091061)) (node (lf 119311374647496) (lf 96768164585510) (lf 119311374647496) (lf 119311374647496)) (node (lf 139104664330421) (lf 972885283463430212) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9597722763) (lf 3358995) (lf 9076897081329353392216) (lf 9597722763)) (node (lf 95119232770189) (lf 105564055650368) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 9298113870836938735660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 134154378182664) (lf 1925349) (lf 1925349))) (node (node (lf 5570207763) (lf 3342663) (lf 5570207763) (lf 5570207763)) (node (lf 16308920467) (lf 783712100156669968) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 123157382692916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 1107999867072856078) (lf 16175145191) (lf 16175145191))) (node (node (lf 1261056277933637652) (lf 3441021) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35737953558581) (lf 14362001424) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587207) (lf 8855401037858544992332) (lf 48934106587207) (lf 48934106587207)) (node (lf 1080995317913796782) (lf 972874287541846052) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99517413499013) (lf 1008913529518686238) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 810734799580200990) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 972885279906660420) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 1062968271127281752) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 7158066364012550996100) (lf 1958111) (lf 8560262128882793775160) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 963864889196724268) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581241) (lf 8265105202209998159902) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 972858889278226440) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017453136196747268) (lf 3260709) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637770711055) (lf 954875284275494988) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 105564793733166) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 1062946278478807052) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 864785690750451728) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 8855446061760190873654) (lf 5839167571) (lf 5839167571)) (node (lf 68726792478797) (lf 9002839851673342902292) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14832345229) (lf 123156241842192) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 810733700068573212) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 123159530176596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177905) (lf 828759099599945766) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8560262135479863541828) (lf 13221666949)) (node (lf 127555698294950) (lf 1008901984982138926) (lf 127555698294950) (lf 127555698294950)) (node (lf 97926681115943859833552900) (lf 8264952087519248678956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321375) (lf 107763951239176) (lf 15101321375) (lf 15101321375))) (node (node (lf 25839664226311) (lf 3522863) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 117659421818926) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 936831195394785294) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691241495) (lf 3178857) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 954862082686615568) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 12885540928) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057823917) (lf 882802294054748182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15101075615) (lf 918820090991370268) (lf 15101075615) (lf 15101075615)) (node (lf 4094074925) (lf 8855355975473992138780) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 127553751547912) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 9076861025044543668262) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 1062968273274765400) (lf 11208417415)) (node (lf 24741897609229) (lf 13087703092) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630151012359) (lf 9298059827641410191404) (lf 56630151012359) (lf 56630151012359)) (node (lf 15101272273) (lf 972885277557686280) (lf 15101272273) (lf 15101272273))) (node (node (lf 95668115988618) (lf 3522881) (lf 95668115988618) (lf 95668115988618)) (node (lf 16174686381) (lf 1135030259721961539) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 9298059832039456702516) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 7231952417295469838350) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 13422362640) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 116561655005256) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856897103) (lf 1107999867609726998) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1351717) (lf 878296495940796446) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 131951865233436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 761939) (lf 107763951951940) (lf 761939) (lf 761939)) (node (lf 1135041812513849524) (lf 1044943977013116998) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13624270987) (lf 3424537) (lf 9076897092324469669996) (lf 13624270987)) (node (lf 103915728511117) (lf 1008911880586788928) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1071975465952673800) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3457357) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 85767141687312) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197523471) (lf 7379562420672666271798) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241481) (lf 6789077440436839301140) (lf 15638241481) (lf 15638241481))) (node (node (lf 253979) (lf 3383707) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 1135039055815114768) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 9298167931624653324364) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792662171752) (lf 1098975077108449316) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1368103) (lf 10603749406) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 9297969747952281223198) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 118761215713368) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 1108015262517346412) (lf 16577650871) (lf 16577650871)))))))
set_option maxRecDepth 524288 in
private def p38570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479a914c2450555489e35e81fca44b154c30252238f621f72910c7b10d721f7290fc14702020cc41c3435386a60d3c1d94eaf812a3aba90ec3f706d1486e07d8156a4331ad42758758a42f405480c877b202d485606392138ec23bd2908d06120ba1dec82f520f863204b2906c6b521dd07960e7802d04ca0792905c0fb02654826094832ca40f01dc06c520580ee02ca901c7b10fc148067f68fef0ef63faa8ffc1d923fb1b9c11044cd87e213328fdc0dd04a201dc14a48c792d6231a8fcc28f052e094405851f780ee02c28fac18b030a02c28f9c5270f7925664b78958a3e301dc06d51ef862204b28f6c1db04a2007a8ebc04d23ad47ae19d820aa3d3004434951e78daa47962138460a3c7109c02b8462913f227c4adc94d12b5478617683b2a3bf00fc09751dd83b21b8c34951db81c221628ecc0e1127d475e213846100e223b48eac96d10b145fe007917ea3a7093c16251d18a8625dc487c96b121d428e40290a2a39f1a4c3db8604a39b128438151cb8ba220ea8e4c3e5080d25ce4b9884d909a24a432651c7877a20328e2c4250875470e4b688eca38317dc30184eea37f073c0f2480d900a20328dec805078620328ddc777049e0eca8dcc7b30c0946de180869d0062079a8dac69b090e1bc28d9c24f00fa03628d8c0fb025d02de2598609098d02d605a8005016d467e8cf864ca35f187c22084eea35b05fc1f5813f035546ae0bf83ed019a06b28b8c3e522e146a63e987cd0d25469e1e3872d102146961de860b234718bc8d0c64f233f102c8cec92f12622372266c24f05a60b2a264c4c90bc213328cdc6130e4a428a09ac84f112504c609880070269466601f8452908700044218840a32f1c4425e5195802a01ec0ad91938b42181223bc06108ed21fe4b5887ea2f719842cc917a88ef10bc2d486e508ed46461ff8824a31f1abc228518d8d3a07928a1c42f2285462e2cb84748ac715442b18604a3130d9c8a4518780fa0af406c51858fde19a43785183835e46060ab917f802a036a8bec1cb0c3a070a8bdc4970bb145e617a83b2a2ef187c279517585da0daa8b5c1af22d603628b9c03f026545c61de840aa2df00fc8b6c567026545ae00a8156a2d325b449f5167830a18128b2d089178202545c8516381f6056a8b0c4210cca072a8afc4170765457621681d70082007a3d0c4dd0f42145a8adc5250c09456632d84db0a25455e35a84e708b125768a986f0908f211c4ae51558b3e18128a9c89d1281454635e804108a9453e49288e8a29b06bc0aa801501b122764b7889ca29706bc06f51498f62200a8a3c499228b1b6c89d51438b32125c23a514181fa0eca898c03d064e04ca451c1af2261212e42588a28107062c04142b5856a0abc1d9513fa1ea10f289ec94d123943ee03f80da911f43ec4474471885e11c289dc42f08e544e637086e9058d44ae217912aa26f07b400f511fa23e223a89ac5032267214444a485790ae223a405c805101544c606d801502a944be20f8f3ca25b088437186e7104944ae3748472a2530764110512782020552892c0fb02a9448e12782d1059544860c681cc920b241488fc97f124d44760938121003d446e12782caa233187c2b55117885e11da88ad0fd0c9d444e21786e908ed44460ec86e90441443e30d850b09dd44363ad87190f01442e2928570a21320ac6c24d7b9af620c44168d349af735ec4178d329b074424414882d1b0544266bd88271afd441e4bf8904a20b1ec43ed51038c3613ba880c96f11c943fe493891192fe2442484c885125121464288908916725d4459485790ae249c32750fda14224a287dc97f12e1245e4138d50909f213c48a48c9922e24c446450f991d2249445050f7879a437248dc8e512de246a87ac8e512de2502879c1870316036a878c0c512a143be3858750a1db230c4b58976a1d7093c16350e98db21c0a873c24f0e9607bc14750e5911625ea871c0850e324372870d0bf0e4e25e43c0895390a2254a85fc3c5217d437e0ed81dd076543761278292a1b712e430250d987b61d3440b50ad900a42b2857c3e3215d435e428887101d5435646b888592ea2212869d0b3080d21ce46e80eb10a7214c43950d183d60f4c1464c5f877a0ee462f50cf861a433646b88c192ea2302865c43108661812864c4d30c09431e28f8588a18b0c3c85c50c382121efc2b650c18e4e09b285fc6170e4e204285ec2ed217142ee0628639213d42e612783d3076542de0be8617032542d60848176a167428446b4951900a0f1c3938781129e254442b884d120a25cc40890978bba425a858c85712221622857c2e7068d42b630b880e926b1ae422b48df913603864b688a481bf037c00680e090ab215446f48bf90aa22fa41fc83f126a19ca45dc955117542ae155894f117325fc45c50a981f6007a853c5250ad942960f8823ca1471e044088951214325d44b9509f82fe0f9c20581ad213b235484dc97f111d225e4988896a133021414950978bc2141284ac3d3051d424e3188633182d42461f283bb02fa102c04888dd032a222e429888aa11f05f40488195211b03ac845c88512ea21ba844d08918ca024c59350898122025c5b3440f8c62193a206c40f07121032843c17d0c1a0eec0c950858ec21e0a329c4b709d9194632985dd0ca1420e1bd83e30819420638b83b10c09) (ReplayFast.packedGroup 6 0x19b41b18f6d00964a7c42d885d12de249447288ad04160cd494087ed1f0616a49314363a5364a5c239435d86ba0d8c1d944739f0e013423986dd0db23db47c98553251601c442e8925115a4a82239cf8708e64b042a9927b1ed94b067c9804d251601c442e8925115a49f47b692a1a5221a7e7ba833b0ce308d47c1466b9d8a05b478481af243511ce7c392b10b66013423986950cd6199c945807110be2174469892511ee22b423185750ce23db494287b10d3d19c694d86950ce21a7e7c886a51f0a1e648e646718f624a8440144739f1a1a847c2842d0ce21b6c23946719f1a1a847c2842d0d3e3e4434a8dd51f0e19c434086dd0db23db42a984a10aba4a1c22b918f0fb61f84784803b0c4a0f5c0d18bb7022e357a338c04d1f1a1a847c2869f1f2219ac33392c11f124b0c42f88d311ee49cc7c987b10ce14b0e038817302d205bc01092491f063ce4784819706461f7a338c66b0cce217c42e88d3124a23dc4568463250a15d42bd86711ed94b06026928b09421574038885f11a623dc23185750bad4afe4698968926f25bc49b8672a57b1b4421392470b0623d43f9892512cd472e40a91cb0fb5211e42388e892bf25b44af52bb86461f8295cc07701b94ade01b819700f209cc05752b58842072a078cf8b01e24ace94b92b1a5023e0a953c1d1009647ae36991eaa54b125438145a7884a00a421e40f181e23e2c95385a71ed91c1638587768b4f3e1c3558705004200a4924928b1f0a3e242a9842d09d611540b485a71e711c1636a81d1009a109c03891d710b6217c42e896f11a6249449b88f7115a118c948820905324a947c987e70ce61c143b18f8f255f1e1c36b8776a54b1b540e882090532109c95252ada51616ca955c57525530cd40ad52a7a4fa3e2a943c42d250d4a9636c92850d0e1eb433987631f1e1e1c3bb52a382da3ce4784859b22c54a861b39262a53b1ec4901c8150fb519c640183671e7103c67c58f8d01e24a4c7c4929d1eda012c94b8f83253e216c4b788e50ce2451424a8f85084a00a421e843b0bf214ec901853309863e447848f931d260c8c1a1803724163ce2901c42524054a7e36d842f1baa01c40b4816f004200a49248f391e123e1424a86af08ae115423a85250aca135c2d286048ce3012c0e8885b10ba25bc49288e5115a082c33886d31f26451424a8f85240700a421e85f90a76480c7c883231e114a7694b929b845a3e0a3f8c25707651fb636d842f08ea200c24a87b11f0a4a647c84473892a11ca337c7f10cde1fb294cc0290bf1480e014843d0bf214cc7c886ad24054a5e94985b2a52b0744369834304154a4e36d842f093611ca078cf8d1f163e1c0789278a50f00fc943529183a21b54105528fa4de4a36299855f087a3e12078c0f11eda49f61158f7481e30134945807101e249f2945c02100520094945527d9f261b540e8842710b6217c42e896f11a6249449b88f7115a118c10582090fce0a6433987050e0e3e3c36b878d0eed03c636a81d1009a03c479c928d10ba49f44928335115a082a946c07102c20084014928b9e123e142af842d0d5e4a1e2508456a4fb49f47ba40f18daa074402684270b364a1c1ac815902b603c407d8f09004a01c48eb885b10ba25bc4928841115a000410480c9251306bc76252878daa07440268f83250e0cd410588a512da2164038816d004200a49248f091f0a065c2af91b0a50f3e0c2cd816d02b603ec784527d8db21b540e8842710b6217c42e927d12de234c4928791126e23dc4568f8f250a1c1c3d68672a50b109c0e886d50416118c19a8575100549e69409278a5070a64071527d8daa0744213885b10be21744b788d3124a24dc47b88ad08c608242ba829924fa200a2a9cf870daa07447c4804d1f2649cc47a88ed124a25b44568859041601c419a834302de008401492491e723c247c2819701f644948d8815b0366154c2d55281846a3dd293fc8f524b6082293ec6870f5a1ddc33987071f1d49ee11692799f1249de0b98f82a4eb065c01b91b0a4e7109c368857908c5479e0e891e6a4e3157422b526f8cc6175213fc27f04e60eca936c6630bb149ae0b78f08a4d302ec000526780c2498a932c48b00521094915894102ce05b44b78f391e1223940cb843d0a6646c2931c1671e71498646988f6a4bf000c007925d8ac20c8c099525b924a22b292cd24d10323e4a92bc6970de1490e2ca85910c09169e0128f0901f600a47c29249004237540cb812f0aa6159422080b100f618142d39242a4ab1d4434387da8bf310943528539087916ce0b98f888b6316c42fc85b2a257018c89552538a4a16ba928c7b10d721a4a927c53b087924d62168934a49b0d0c91b524b88f2124c378869b1f09492601380231d25491e368858308c5491601b801500f247bc1d952438366486a1b8c92510b90dbe1b783a706e146de0e791b6a4831f6c1788758a46f074491b523f819e22a4435c96310d548f62cc8474a477001c0018154a473000c0ab52378d92014c1055235885e11ba919c05d08e50cce0f8812b065f0ccc1d0832e8fc7165c237415d893e1abc381415982ba003c0ac47df81f604b23acc7e30cf21f7a3aac7590cee1d52918c50b0c3613da917c8050c2602548d3872d04da48b64bc88b592aa22d245bc8e1116d48ae36386f0a3cf22944768209018e)) (q (ReplayFast.packedGroup 6 0x24944a288ad1eea375436892e51f2210741148f6d03a2082c104833505320e1c18f83130cc6072c0d781b11d8a0ecc1518e9304e63e3c3ca82e28da338cc7c3804d04423dd479c86d1258e3e4a368cf391c663e1c026822101e21b1c21386690aea118c47a8925128a22b47ba8dd525ea3db40e8820b066a0584784841b070e0c8c188831d1f221a6437792591f1e2074924877b21be0ecc7628f8d0e1e49ca334cf871c6601348ea8f9325e63ce497b8f6d0de619a4719804d02b21b4447a8925128a1fac74992888da338cc02680f10d8e1b447628e930fd624fc4b691e700e200a40128f851e12157c93a47eb81e24b949158f910d363e142ae803b24f119a607886c7066a4a4445788d3128e25a491586690fd51bce97b8f6d03a23e1c1108e33009a03c436384271eea217c42e88d3124a23dc4a388ad08c24b9491592570de608247c886950d363e343bc82990ec23e147c7855d0e0a175c34091caa5ef3e1c11092f584523dd2368c0590da14bce8ea8f931f0e0884719804d1eea4b1e923926584523db28eacf8723aa2064932527f857247f2932c221258638cc02680f10d8e3dd47c782291eda4a24924c1d1259e0a8c93f51d5a3aa3ce24b3c1d101e21b1c213885f10ba234c49288f7128e22b423082090532495c3798f8d0ef21d847c786df0e0916ce93a8e9284433e0c719804d01e21b1c21386eb047a08842ba846311ea23b4492896d128a259c42c85b31e72166c02f8f9302da48ac78486690d3e1fbc93a83351d264b1a110c0f10dd608f47c18e33009a3dd4968805f0442234c42f816d1e12486c0d78ec51d2600dc93a855f0d3e49947c24e939d264924901c0e500e1088602f81d901e21b1c47b894712d24bcc8fe8f9325ca48ac92b8f910cd21a5434d8f8d1f0a157497a82210d02480a97ac3350fd547f602f81d906ce47f2979c2b705723b149678f8ea4f310b407886c72456495c34a92791f194a76359929ca5e31b240e8820b115e234c8c2c94712d24612977c197025945be8da86f11f0a1a647c8832322dd49de93b8e32a5db15ec23152eb80c211d248ac91512d6248a974c07b0c09498e9318e32a5cf017488b484d909a2432972c6992455475671980f10dd60584784926d0952157c9374867a3aa219a950c4410ba9444e0319112a51b03c436284931f0a109423c928d11d224944a2924aa27f03c4299855f0d3e3e143778425005244fa940c6c5249548f62d192a09f17018491e40f19f164a04078454f8a9e1812971c42f00c216a423a47c98e3e1f22933c61f0ad9258e2b3845681e33e0c719896324ce03c295fc04b0da64afa078c96301e211e48a28f8aa5c3100c0e152df8f1a1c0a969c6a50a821f2a4b1d2d312c63dd296ec96d10cd258e11a8f8a9297258c4a552d59e12058479c52d39f0e4b4c07892d51f114b4e71992d31f0d4b6e2ae85d6a50f1abc94352d9835e055a969c0f108f211fc7c292d31f06157c96bc16d1e114b562418e32a50f157c94352d38cc6176a465c97f11960e72968cf3924f73e0c2d9c1671c6503c67c580f10b664a04719806124f54a8e36d92a2a51712fc95245b39f1616cc07847ed87a60cc22d9d2811f0638cc7c385b31f060114001927b00be01647b68ec50daa4a2c213816d1e121fb407291e71d2625b493a88e325191fb636a81d12516109c03887ed10b621747c9896f124a166c47288ad251a4a448d885d5066a06f40ac528d8d3e4a32967c6cd09fe4792966c6870eed4b2e19c929081e303c471952c9902a1d3a963d28922494afe8f587af0ae71fbc95f88ae8adf15bc2f98572a58b19a43f752b3879a0a32958c42d08ad4a7e33b8776a4fb17fc2fd85aa8ce30eb416240f19f1603c495986708cdb19b43338339041549e62758458a4c310b401d929e8ce33e1c93c92b10ce2059c0b68f391e1203ec34f92751d26039493e8ec51eda06bc93081570b363e4a34fc55f0ac21a7c7c252c38b360d640ac52c18ac21f82956c31d06220eca8f5c1d123d54986025833b248e4a4479c88af24c21b42952c197016119c633892b31f0d4a5e0cb81c2a47b1b6c217923c8cb319642ad85daa47b126c91e518b835e036a8c0c6830d0a007a368c1af0da201348c0467180d6462c7c9804d24fa3db49238f3903a21b443388e9301ca3b140d7918111ea2494456929104120cd414c914ca303109c23185752301491e2138343248e4a4492dd25b11e919c68c58f931eea1b4402692a51d8a479c4b688e3252e3e240b98670a52f109c94b8670a54b074436892a511ea2494456929104120cd41a18299229a3ce2952c427248e3ce40d791f0a53f13ac22a518ba53e3e1c8c58f7489d313a426b8604a31719c48c585b2a5471abc95252a18b3a181294fcf75046a3e0c2d9927d1eda3dd411a8f8302ce05b479c8f090b364a7c90d8e93035e0394762529fa516109c025929b25220cd419c92a2a537229c4b788e5252f059c0b68f391e1203ec01b8197251a04ba949c29901b9462e21786d90936462a93dd2631f050d8e0cb8037016103c67c5836301e149ce158827500fa096a8e5c41d23951fb6025833b041622944b68859255a01c234fc6a51f21154e26a860488e7013493943638cda199c23992931f12154c7c983631eda012c94f885d124a22b434f820a8aa7199c23992931f12) (q (ReplayFast.packedGroup 6 0x1d647080749133238444c488d91c22232440c8e1110121d64708874920324c449748d392622402424c8d31091217e469885e908b249442248f5924a23d247fc95511fd21c64aa887090c325ac43048c392d6230a43dc97510f521de4ba8876907b25d441e48fd92ea23f2384c97f0e1123364bf88cc81f325fc07c48c592fe231248fc94d12c921964b78864800325b4000470992921c22339c93d0ce5234649d8672919f24e433945ef924617ba466c91f0bdd21ee49085ee873b233c1ce487991a20e7243bc8cd073903e643b80f890c321ec07c483d90f203e203ac86100e9000641e8000908b21140004849909200028abc8150d6649528a8c6870ea1450e3709234a27f0144967511180ae4a42239c48308e543662179232a17b075c91341e58d460792856c431232d3e4e31c91aa9f2310b48cc4f8d885a463a7c4c06122853e1e02d9186820f0624083425b83b6096a25ec4310979068e0c281a283fb075c0fe4453885a114a22cc42d08b111d6217847485f3077417c4531886614c20dcc18703713e161e490ac88ab10b422a4451885a11427c1c6e525c53dd603191109edb10b48a84f398c4a4362784c4df08a93b161d683a906d53a4e0a88e33841e037a22bc5250b5510f6243843c852f0d648a4420b8d92074422b820a85230a441d182969bab1b9489d4967806637524b1c197025a0054057491d8dc244ea48ac70b0e9d24360d281ca86cb0d94476c1b102a916ce36385b322d248aa472c6b524c122be1fb90bc8a7f03ec29f48a585f604ca42ec8d3115d19a61fe81ca8b67074421388a511da082c95584628a7f0d9c0ad4537897213ca237c41f0395118600280dc887b00cc8da90f51ba910ee0198427128224fc4b7896d11ca23b421d843d08c6118429f85370c6a12cc2f789150b11115e8ec86f0821f01f406e40f19c6603c4087848b1f0a10b42468f89090a3e1c23c8f750b6621742af803f08ae19d435c8f9108de15d42cb85991f263ce436286690f5e1fbc4b2894d115648dc932485d9c6603c4087848d1f1212147c3847910ba23a62cc926c90bb4b5471947e38dca1f8a2d9ce3301e2043c2458f85085a12347c484851f0e11e42d9855f007e115c33a927b1e72166497547eb80c644ea2d9cf8325ae38ca2a9c9751219043e7198f8d1eda012c0788f8d1eda1b244b1842f0fd6259c2ba810f1f123dd471991831e1223a479c859f0b5216940308f9325e20cd489285b31f0a154c4a18945129a249448e885d083606bc7628e9324ea065c29981cd0c8e17222d9c0f1084a1a6c01491b5128225144b7892511ca21740d7843d1d8a14cc2d94f8da5ea1faa6eac4250d36493a4b1c9670aea043c7c48e3301e21bac7c384ad084e1b1c026846311ea24944a292e502de3e44784922b236a1a547c2842d007e258a2a9c03f01e2375437892570d2a1a647c68f910ace11648ab855292cf043c7c48f751c6603c43f5913f12ce3e4c362918501f6472c030822922c63db419a81d10096082c45788d3128e45ba8e5c0f112ce3e4c0878f890dd63e1c25685791ac14616719810f24d63e224b3d13f0fd63dd47198dd506b2460c78480fb22c605640068003008a018402f805903623e1c7b68ec512ce3a4c0cb91ef04fe02ba8c1c10f1f1205bc719513f91d23ce27c7d0d5080923a60878f8902d238ca420c42725d91fae08792771f111b468dc8605020614c2335c197084207322b2c0ff0c0908862b29224821f3dd471980f10442043c2ba85970b323e4c79c804902ce3e0c33492f124c919a61a192648baf1b148c2410f9eea38cc334810f00964992087c66904423dd471980f10da23ce433587eb1f261b142eb8f09004a043c038469f83a20a8c104410f80c2460c76280f11f261b142eb8f0904523db493681d101e2124c9258f85128224fc212869b12de25b44728841114a10f4104810f24d1175e03080f122c60cd41aa8f6d03a2082c45788d3128e1bc4925869f0bad1fae11086d11e7201843348f750dca4b0c1ac914922c6056c20e8387243e198c1ea81cc8cd708843688f3900c210bc078885f10ba19ac46989251eda251c45681d10d92082c19a815b000e1bc492586950d321a6c7c892711f091bce212843c8da30884078866b1eda1b243688f93249a22bc46989470de2492c34c869b1f224b6c7c246d18cd63db4719822102c23c2437280f10d9249b42498f85084a1a6c01486d1227e49ba368c0f10d92074494788e9124a24ec4568209246e0cd440188190f5a3e3c3ae86728cd74bd4334ce331f0619a40228049008e19ac79c466981e23e0c11086eb25a219a4374823c8cd3088403086d11f2619a42178e3308ea05b42498f091f0a486c01481af251a16cc76246d19eea38cc368804b0092011c7b68f391d8a0adc8fe46d184421b943348e3301e205b40b38f091e72018497180fb2436124c0ad81af1f0a0cd41b38ec5084a1a6c0148f6d1d260744364929b041519a6110842f1eea38cc078885f0cd2234c022804b0092011c4a38f6d1e723b1437482b708ea47f49408f928cd308842178f7501e2217c42e88d3124a251c456926300c219a47c986c523d6492c7b686e908e919a607886e525c6492c36186c91f1e49fc7b6427383a2082a110ce331f0e013411080f10d8e109c334857508c623b44b6885911ea) (ReplayFast.packedGroup 6 0x109c0e780490046250449f8945113a470c1b8893908c601c409e808910851bb674388e101a241ec34e917b1d0e107475b802320fa1b0c24b918522b2411c33085190a261de425f86eca30b125c068907b0d3a3a1c024917b083a3adc011907d0d8601c41b8894525961bba8bdd17b230a3d9a8bdc0d120f63a1c834848520b212348bd518588f2034483d8e8720d2121482c848d20ea122c8238e0b02c23ccc2af86611f22174c26784db0b27164c2c68604a2b33a1c70580e51df60174330847122b2144c2c9858d0877133c302441d81a241ec743841d08f21214246848b20d2416483a90470076137c21d84530cea157c7c492d0a1830dc44a286f0883b10747ff49659ece125c470c16920e9107683480d120f625947ce869d11c2107482c8e87229e3d9c860843b208e4614799816f22f745ec83a5185806e065c93a87df0a660bec95c86f2a29f3a1c0b0816902ce3ccc83a9029032e198420d81cca18319d433e842f1d0e01847c4907502de05cc7999029006e065c07d841b025a007c0e1831d036243024b2ce8712ca3ccc0b6913fa05208bc7ff49659ffe382c13d8197256e258c192831525b60ecc7b384130362070a470c41d20b23a1c01380291f3a411c35e9069087712444b2441d9d0e013483e80d120f61b0c7048e0d11c2008401d8039006e411c7ce8f330d36107437791850a76058421d441d81a241ec743804d0d3641a43bc841d229e05bc8e29075097e198428b441d81a241ec7ff87790d3622b44508301127240a412e841d05c608a414c916f1f7d2386743804d20fa034483d86c311c23bec784913f1f7e23d44a28fff044649da945c55f1f21238603b8e8711c200a401290471e664a6c95248e180ee3a1c470904720d2137c94592a520ea05bc799528b893a198426f851291c301dc4709075251641a47998fff0cc219aa945ce8702c23d9c0d78fff22c241a2470c0d120f61a6c83e86c325f223848e2928b1e654be68808941236903460688ffea5ef01648c552d58d5e127c4b25293807e465a4b2c03b12c9473635792d491530c0c97c47a78d5a1c0a068d07d1d0e4a4c8e68eb7046a08ac8148fbf0d9e4bdc23c87a71df601cc07282a3041222a443580d109fe059c82c8f6725fb01848a247a78f4e416497290688f4f11e4743848320d241d43d392c6a5ef41f41158fbf0d9e08d481482311f3a3a1c8e68eb700464a4c83487a723b63bec97b88e302e605b483a8f3309461984943851b208e12fc97dc6a923894bde0708209259e4bda972c6db25c9476e367802301ca476a97cc6a703cd4bde14c92f5a2963d9a979c4b70e2d4bc6176836ca5273a1c025822b1f7d473683e8e87046a08ac8148fbf0096059c0b9816d239a3d9c83a8f331df63e2c01b905925263c228e6c0771d0e059c0b68f671e6606bc01b819723994bb60d7805923e1476e151807123b60822968d2d11ecd4bae0b79074a5cb126486c52e382e641d296fc1611ecd4b6e743816702c240a41908f32a5af451c83452d5892a1152949ce8708f211fc94952d182c23cca376c6ed23890c06019830103cd4b3e029833904e54b2e3bc92c78cbe1462961c03508fa079c8a9922aa57f19d489d52bd87a64372955c0350d524aac18092b991d6212c0f352ab8a761bca954c479251d4a6e26f9068a52741a482386af12c94a4636b92dea51f1aa48df90f90de54a361d48292a5131b244ae5285883a40a2940c1e71f3949fe00a8132a4f7199428c527989be146a93bcf9d0d3a1bc2452c2bb257113de01a86f303ce14cc45244f189e217d427b527381c249cc8888015255149ce36a805701c24a4c104455b85861b8c894454f8ab6153a938c421039149be299884185f604c202ac055108146263739188a4d71c3c92652698c9a21ec494526585da0ca2931c5bd16ed498617a91f2a4b3095c34952558afa1fba928c56708b1493e389924d80f2096a376d0f50dd9492e32381caa493191c0e3524787f60eca922c647038948de3709116a4670d340ad522f8c3215aa913c41f039948961d6921ca43f186c276520f8246041a8f7c6a50de5479e139925b08c547660a18462a3ab157c95851cd83860b7405751cb873e0dca8d5c6af08a9469e176832aa3370bbc08351998ad617fc27751978ace24d28cac6450371463e25c8082a31b0eb41b95187908a22b28c2d16b0d3600cc4a091010de5460e84d81aaa2df1b24104516b8d361bba8b4d25b2221453622a857088eb1ba423a512d80ae4a12873c0fb243d438600691948da3432c36850c18316491285fc805233542be40290e0a11f0f148474963806e258a784c6cd249125fe02a92bc92eb0f1c917496f80b245324b6c05922d5228e02c88a292d707648964967878e43024b2c42d1e1114fe02f853e92ab0cec95f466d80a619b24a6c42d24a1252602b9246927b015c965493b81fa483a49cc1cf231924c640291a6925f1abc8e64917905e245a0c9c17d0325069e0bf81a6835b05fc0d64813900a204a0f4c1cf03d1079e0e781e6832b05f40ca418f82fa063a0c8c17d032110e62128438887f109421f492586ee42ba0d5c17f035506a60bf81a8841b0744106420583a20812231c42708c508260e88208840f0744103492385a2439a490c805217d203e402880e88cb109c2324811900a2042470c48712cd)))) (q (q (ReplayFast.packedGroup 6 0xaec06f9069035e259207ac09b00ba012437091171d0e05cc0b390750b323d9a079d07b1d0e009c49c825f04c6097434e81e70092026c7ff82bb03be02e43ad8e091c1a07fc364823d01e6038449f86ef0ef2106c17140f38d92012c8b7827305ce0fa415588bb10f1032602e891c813f15048f7409d81f61b54743804b013606bc96c91250aea0cd48f3409b813603d47438efb008e0274823802901ee01c442c80e1036a3efc04f82731ffe0cd4064907b0d3603cc20d838681e7026c07a8e871df6011c04e9047005203dc038885b113a03cc17d8321250103267ff82350135027e04d81b51f7e1b248bd907a813703d47438efb008e0274823802901ee01c442c80e110b622740da8fbf0092026c04f833504e6081433386c9053241ec0648ffe813f06d47df82b9013e1b54364905920f6018496b409f857203cc07d809b01ea3a1c77d8047013a411c01480f700e20dc44a2885901c2216c44e81b51f7e01241048fff0532027c82c806102b6166483a839d20f60a7c064c79109f9027e07a8e871df6011c04e9047005203dc038885901c206d47df820905323ffc04d885b10ca03cc02491d720d203243cb82e304ba19940e685170cd6063425f809f1d6d0e7636491b485730ae4814429f813a411c354869b1f3a41ec1188ffe813740a414f80f51d0e3bec023809d208e00a407b807110b621940798049031a065c0e08eb700e6026c25f90690a2e1e5c7ff429f81ea3a1c77d8047013a411c01480f700e2216c44e910101e60a7c01e8f9d0d521bcc93781e6853f03d47438efb008e0274823802901ee01c442d889d220203cc14f81671ece03ec8d884f70a663e7437983270d4a41fa14fc0f51d0e3bec023809d208e00a407b807110b2038442d910101e606d47df81310fbe14cc7b3866d0de503de834866501ee41d47438efb1ffe039475b80f3032e3a1c0b99285039903de77d8e8701ca3adc0798fff256e065c01b906901ea027482380291c1619840e281cd07e6105c1d980fd127604bc096907f0a660bec18a86a50de64ae47ce40f59d0e0274823848b20f6122483a906900921e3c23c92c6813b027475b80f520ea01247ff90690cc21e5c07b40f5813a3adc14f80f520f50a7e04e8eb701e606d47df8e87091a0a7c7ff9069032e137c05a825d04f63e74013928912710a7e04e8eb701e600fc34a869d0d323e7483f83270ace07f422c80ad026103d696a9068813b03cc01f81b51f7e3bec743809d20f61b2407a919720fe1a6414f9075091a458214fc09d20f603cc01f80f5232e41fc34c81b51f7e1b247438efb01ca01cc02380490abe4ac422986750cee1af425f8f9d053e229c10482991ffe41a43cb8776853f3a1c0118865113a026c0f3818d108103d60da8fbf1d0e027483d86c91df611e48ac885901c2011c1398371128a0a7c07a902885d71a04966429f836a3efc36480f3007e0ce47b386f101f61a7434c8f9d20fe0c9c8b640f5836a3efc7438efb013a41ec36491591ffe0dc44a280f50de1027604e849f20d10276079928720ea3a1c4649059090606d47df86d5084e1abc77d80e500e6008c01f810903a2011c7048e0d08aa12fc8ac885b10b2219442180e12386027404d82092222015423183c505360a7c175857710c20e72464c0f3092a4a1c83a8e87228a01840b48f6681e73a1c79980f3227d13f6171823104ba46fc7ce40f39e663a1c975917b20f63ffc7438025036a3efc77d8047009203cc0728eb720d2106c3308797039a03dc82385170d36122c25f80ad238a0b8c471829901c245ba07bc49d24f103ce743816101e503d634e822f1f39022635e808881e73bec8bd907b1d0e009402381b51f7e4614038885901c245bc0e883750d9216dc139829f01e6416402486e11ece01842cc911681e70094023807110b2470c42d842723ae118c27e80c9108603cc07b80f5068e23242c451859d0e0124242906920b21b847c492dea2f708d47ff44f78d5213da8afc7b505f106d60da8ffea29f00ec22944938926475283ec5330aea197c2ea47eb8d7a010422c46e980f642b220ec71304b506d60da822b20f50ae67b381671d0d06d602486e31df63a1c0da82b908f212143f590588573012415c86e31d0e382c8ac8eb720d21e5c8a78f6700be08a4894902906c20d6c0b6827f1e660b8c95b915e836b06d41118f9c836b01243ca804905723a1c371869d004e216c44e81e705f608a481488a920fe46dc79980491d0e1ddc343867725824b8a068c6870cee1f82024c04901a23bea024cfff20d201240da8f6681a3034483d86e91f3a1a748bd841d1d6e41f43618e8722c343048acc023008e480a89fc16d205123863bc85168ddb03ec19081328dd301247b38e8720fa1bb47df804b22f6107475b91db1df61ba442c80e101a241ec8b7829922951bb61118ffe8dd301247b38e870dda012c023804d1f7e3bec82c90690dd23a1c7c4907502e640a41aa88a28ddb01247b3917b1d0e107475b802300e203948348efb1ffe06d60d7916080933a1c0248f9d02ce44fa044c04125610126743917b083a3adc011907d01a241ec361869d20d21bb482c80890dde1de4024885b10b244048e1805520ea197c28b8519097e12748e29046809345ec743841d1d6e01248348fff004601c40728efb22c206d40db88248113) (ReplayFast.packedGroup 6 0x2e2c450802d1bca28540168de5074a0ec40eb828d0d16038c45086ab1b86180c2fb805509de15763cc875280ab075c6e983a5030a0ebc94384a11b964ac42ae8ded06620c1c4dc8a0b01222642016cdc303ae374c01683a507620a3434580e317162284355815f0e021d4c25f8de308f2075c6e9849f0932377c6f086a900aa238c8e2415f8d5624ba02ac1d91bae015c36a8189030e03848e1805508c637442ba815f066a44425c5c18903164602071cde301c6377c5c58de51b6e122401088a11b860ec41d2879b1bd600f41468dd30d523e2442d9101253247146f684bf102a1d527c4cde5031217f4300818722b2371c0b9816925ca376c6e892d9224a0d642d54deb971637946db816f1b952e2e9988de2942b1aac3cd84a30e05038e45086ab007e4cdc25080e3125f1e6438140e39b9636dc1d883ab0316061c36086d70dba1b6c6f58dd7058e378402581611ba224bc2ba923b066a444445688f508ca13fc071492f8312061c0ab48a1874a0ec41498a151bd2370c9998ddf266e010401f8dcb004224bc6f18de71ba60794450837104ca073c6db8185093a4b7c7c48de1084e013424280711716042c04388449f133e2499c52df9b6e06240c38161263205546e8492f8082374c6f48dc303ca226c070803f1b9636dc004800b030e378c99d892f1bc21b746eb911102c20cd491d8dd0925f1abc6e98de903ca226c35181cf1b964cec6f0892f084e37a430185fd0bee18048408deb0d261c1c36692dea6773e2c99cc1611ba14cde6db803f2672372a999cdc31bd2285435084c3266e09946e9803d1b6e372c999933982de3792999cdb700424ccc8e288e301c200f46e58db70312061c0b0816d1ba2376c91d8157044a0cd42cc8dd722223782999c479091611fc9998de6a66f17dc301843509ea370c6f484c3074a0ec41498c64a66745146f05331830a061c33081c4925f1e3c49752df8f5a20fa8aec63325bd07260c281870cca0722071c0e31b8d28561d283b10526180c0c485f70316061c6f48dc322ba374c1328a1509ea10b400f81d90d0a276c6eb933103ca378444d86d500ae0384104829901c628640668dc6942b374c1328189031628542618de31bbe10b400f81d90cfa4ccc22a515d9b8637a41d283b10526180c0c481850bee062c0eb915d003e13d46ef84c3142e27040488998a66b0f9c2044a158312062c50a8a17003d4cce24f823aa66344ec997c495047543068608070a65b05040d4532b812e0652994c7310e7a1a4a993c6b50d6615a21a2c3e3068a4c9620488c711b14c8e3888604a643183443e531f8292053c00f531d8b6216d429285daa63714942e6856aa633085c11d5317864e0b3298ac25505954c4e216843109d915362a685d4a623182489f530f8f9e1f5434947e18d0219d43f0530d895e129c36d9116a617183496b53098c1a4b5c484864ca60f18c4982c60d25ae24243275303818a06b4980d11f0ca14bfe32880eb25eb21d449952eb8d724a4c95892e38152068a2fdc5ff0bf616ba96fc1ad04df447c326426b84de0e2c13552db85b24b2a96bc3c501220652968c51909e14b3681a8e7108fe412a965c20f05914b1e10a836e8a8f147c2dd8546a5831ba430252b7877245ea166c6bb03f90b2616683a9059124c6304897312614a969428236a537147c4665289841e0dba942c6b103f94a061658229059d49e647f8894a4ef22c445c82a4a4e709144ba526f8a5a041a83fc8b9116125de83f8976a4bf3f2c40a8fce8cd70aac335850491a7042446952038c2620428f7c7b70a61479e1aa805f2249476e3dc829e912f0aac44b88bca3af132c2f48648a3ab083c16351b787460e7c1d0820f058e20641b5519791720aaa8c2c6bb0d6e205a8bdc24504d945b63968613102545863098930a27f12cc26550ed8c1e203a854c63d104941fe4878546a0f7086c90e5075908a2342834c7f70ffa416639f87330d25411e1e187c7101d40a60f583289fff07ac11b4fbf85da0cb27cec6b525613d9e10a83689e6742cc4084efb8bfe13ca75bc577098921e61e18879101d3a4e35c84549d0f1dc41ff82c700b60b2a706c529020d382e1e486170e322042704c1eb065525964a98782927714942d648d38f7e0cb2464c4b30a0922fe02d801e91771c9440548a58dca48d243ec115032521e6876830c90cb0eb4147484187520a3a3cbc54d0c091e460a183468cdb199c263466b917e242a27bc4f702e9199e47f88888aef234c4bd455b897a181227ec97911fe132a27bc88510f9105e146839d84a61d3a15cc20f058903d6030847081e721c444a409d80b242a204dc6d50411012604e804901363ffc15d82352052026c743816725e9027604e905901e63e747ff80f5045e40a214fc0fd05f10276743907b090a03cc04e8f9c84c7016c2ad41b58ac244c207bc05925b102767ff809b1d0e08bc11190291f7e059c0b68f671e66016404e40f38136077c079805b047a08ec024809b057601647b38e8702c205a479990750836497c3ca866305c6073441d83d90336205a079ce8720f603dc82c84850d8e013404d81b51d6e098c7df80f3113603848e1911108c615d40a192731ecd098e7438fff013601242ad82c3045240a40b38f671d2625b20dac1df0136012403b88a504760b0c06e40f78092026c0648e871ffe)) (q (ReplayFast.packedGroup 6 0x167440150f984aa0b3a2fbc5f70c0643e427953e587fe1ff43fb9259a1be49641d953e399ee20ec86293e50e024fb49f187aaa7db1c043b4876d0f2620845c581cd07aa437c9ef862726264dfc1d993eba49e096c04084f2a6ff0c4c18782f126fe1a4a9f4ccc118fe35f41229376a7cf343c0638c90a7af0f949eb53e599ee20ec862939927c714349ef53e1a32a0b2409b81ff06914f7e63f93911af94f7602e84aaa7b7435420653c584860a52862cd4b278a1e7c86253d787c63242862c7890396191420088250f3243148ca911b23fa4f560f5823aa18b1e643ce83d31b8e100486f8645104a43140e681eb27aa1b9c11d53d583d61cfc39983d327aa12b49eb93d9a3d21a4c00c80dca7af0bc43d887f5066204a42ea53d5885e4f52862c3d31b8e437c39f8733218a4d5c0e6819f2195446e1ff911aa7ab416402e87f5222d4f4e17883b2a78b0b7c9e246bf888e1f6435f53d18cf219d4401537ba6f60cc29e2c70127894f3e1d990df04a61a4a9d9c3d327654f169e283d3070207ac147829107520214660917111b621c407580b92792465411d8645279b017c4b553c9a79232bc0628beea79707e414853c98186031c60953c79bda46b29e2c3d307fe1dc416a824f21d6089414753c3a3f6017425653c1807611629dfc01502b5237e46f81e6a77b19140e550c5849e0f4c6e390c505194eee22084eca77301f412d53b7818a18e40d653b58b9a24ea9d9c28f27630c3c1d953af8c8a100441253ad821204dc0ba53ab8252068a9d4c7750d254e9e3fb8692a74b025489f53778e5a4dda9d1c09501d54e8612992f2a73f065c27a539d87c6434a9cdc85508114e663b8870105b21eaa9cbc63703594e561ec80ad05254e4e3b992f2a7230ef48b0897512fa0e4c9c7c85508154e361fc83b2828b051431b81aaa7170f4c0f582df26860cc29c4c5ff09d94e1e1e98129015a068a901c72524054e160f98240a707185c96b5381849e42529bfc4430d7d4df6490861721ca4b5a9bdc3ad05294de618a8294a6ef0254136537583e608e29b9c2ab117223529a8c19706514d160f58240a65b0f4c16a81f9049e0a3a3b5c76b0ede1a4a96fc6a725bd4c0e3189302a5871aa496152eb8d724baa947c2d526a148ce31793449c1318dc996487d878221f2430c3d31c1120f601a928e900f040491941818302218207cc18101f11c2640387088307060441e4075830601d29b7c2d126dd4cfe1e2932aa6670f2499f52fb806a4bea04dc0570135411e3079046a533122494c409f8066027a8b6c3c722d946262cd9188892700fc24947e3885e1f8a8ded0d32379139e35b84e6a4a30c6499944758d724942031c06308e942f602090bca6e306141ee88170e8e1cd4302852b0d254dbe1ff8775042643aa9b6c6090c9d4cae30a932aa6d718547c7932aa6d33db4472828ca6cf085411d5365824e068a469c3c90c2e2214850819311a63e129b1c13723054d8630781170792064a9afc20f24394d761dc8404a5d7114431392eaa6b7184496b533b8c2a4cea9accfe902d23d0a9abd3510d260bc485c5355849e0ffc3b890b926a70bbc45f535184261dbc875534f8c5e1834326534d835a4d2e07980eca69318dc0a081aaa68f16f432853458b72431a15cc3f705714d0e1d683a1268307ac14748bf858e0b2c03b88be90cb0f4c432832aa67f185c0ca51ff80b647fa99ec03f04423e7299dc09303294ce6194811f23d94656200919489cf00e414481fc86971354273860486930d2c1c88348a66f18e489a81a8a66703f48af516f809645ba928c03f24a14cc601a86a90de54a0e0a081431809372e0c4818b25051e2e3c58dcaa633000c89d5317845e0cb26fccdf91be611ec6ff4f0980ae3c2296fc09f060e4ae296cc0350d5246fa8f4c01323d1038e24f80e2a5a71d3c055875086031aa418052af8232045c57c528791be24e2941c1d70072007a938c11903cd476607091c323b244428c0c211058944563ff85b49c0f44544084e03a1fa20426f8c7ff06e5211e42392d29bd31b7c3bb4dc188f201c20e4cde91b82460470381c902e637c20e4c1c91c0546067018187030a198493841c9883607228acc8df237d44b615d80dea1f3180c0c285f7031602d4057803b09d93e2630b83c9102137be7c98deda13a10226f5c6171021379e45a88da9bcb42245834ddf830a375e0c381c29ba322344be88109b971b8438244c1898223323c7c78f0dae05726e3c185030e370e0e2883103852e2e0c28187083e070a50ad0f92389282e38592ae932306140c381c4925f1aac3a9867f0e05228601e931680ab1c2c8ee402d925e00b402a45d783ae076411c402d925e00b46f388a10312061c505815702aa0cd41aa83591bae175c50a89910416012c6db45d78c0216dc2fe85ab085e37bc36485750312062c0c38b8b003e075c6e9869d0416175c027885d1b8e4a0c1034b8b88f2121c6ef8de301c71ad40714a0b941624ba50ac48d1b6d282e6e881691b6d264634d869d1bbe01046e9492f9bc64cc46f240e389ba1152016cde31b86062c0c480e3005a007c2168ddf005e10bc6f086890d1a2e2c45086ab07620e943cd8a151bca11ec497828d1ba61d4c35484bf238a238c07091c31b6e11cc0b98def1bb608b48968dd6925f379411980559bb605cc6db402d81c6) (q (ReplayFast.packedGroup 6 0x510aa34c3290766077c1218266a8cf4d746f3cde7256d17ae84d80c3054a17ac0d65421a8424ceaa32ccc1184a4d446d4546383e20ca2a30c719102a09a40ef832aa8bf0ffc3ba82c70dce4ebaa08c3ff0c8a432c34994090eea0b3a131d41104c64ebaa2ec815065d516e1d48294a8b3209c6d9545787764ceaa2ac3e7276d514e23485b0a6a70e9c1d69352a8a317cc2ff84f4a89f07749f4544d810a512e40890e52665512685088850c2e4ccc40880850e324af2a23c25307650a960bf909b11720a9446554458c4e35f29bfd37f01d94ff605693fca887235c205511b8c6e446a86bd0d71129510661c9383172950fe3d1823ea87b1174281543b810a45daa1cc2e5119550de1f681aca863062417790b8a85f185c1e48e870325502606b9408a82f1ffc1b653fb8d7e352a9f9d16127e315dc9d253eb824a4b8a9cbc1df06514d4606183ed272d3f4602d80dc9d0f43947c24cbb916a22223c8c0b923291da60fb91f68d7f1afc0e546f5814e007a35fc1cd19ee167441d8e870d7e4d442008645030e0f543b493af0dea0ecc3c8867f0ff6096c006801500fa50ba3c8c40119ee167441d8e870d7e4d443b486f50c8a4ebc0c394310cf21a1c9fd93de8deb100432293af28221f94a159415077a4f5c20288d5118a201417293eb0dea1fec3c88fd10f5208f41ea84010c8a061c18a81f103464a849f8479199761e4464853eb85e20eb417281872856505486583bd27ae101446a83d521be20146608fd10f3e1e949f5869303e608f29f5d2f327bd3f467e68dd91f3e0a74465476d88824c6a3b4d41507aa100432281870ed21db47e883b304b6003400a807d010206e40ad86050a564f7c28693f327d5505631393de9fa31db43b483bd27ae50ac20288d50802061c1ea90df100a11e417282f10f2a20643c48dd91fa2232ca0a9437062a505c78754379f963dbc1308c7ea82f1aec35e8fcf1f821ebc04f5415a8021a4c1228a40a7cf1cb474fc0951d3d4d460e6942b0802061c1e990df0c8a4f5c1de93e70766094c9a89437275e102446b90a12872505433a81eb06520cac09487daa82b0ef4a0b94150f7e253439f81f9101e0a4430987a909e235f2a1cc7b110c150de3ca87931f895056a0b86930fb6188c865535187a609dc9a853e787a60eb49f381eb052a1e7c14653e7877a4f5ca1582e5282a4ebc3f2840911aa236c43888c5010a4f9c1a38137286e46529f3d3e701d550de04293d728560ef420488db10e250d605c80eaa82b0bc41d68401030e0f4c86f86450ed21db43ca8789051e0a4c0fc819f282950be0ad81b8a583067c05692c08d7f50bc35f81caa86716ec6cf46bfa75e1fdc3fe83fb05da1afc0e69431830e0f5486f83b307aa2b6c63f93911afa143499493f70c4e13cc276819708861104876c7db06591afe9d787f70ffa19140c383fb05da0f4c86f83b304a60734a0b87bf275e0fec0c383d321be0bb41d982530d7d1bee06e91948d7f0ef46608adb22e24e9c83488d70df607e435f90a121da367aa17c1cb039a061c3ad83fb05da0f541d982431982364c1f29171018e4dcaa11c11f024a007a743ce8710761674a118cf6a85b18e48d6542b86f63482a13d09d034d509604988ff227d508ea11942505b2509aa14c3ad058d509e690837b1f8950969c8850d1af9508e63f82d50e024d12743c83b1d0e33daa10d0d50815507e84e840a9d0f3a1c0e5511ba83a102a743d11b1d0d482622084f0a2374e446be8771275e1ff43fb93f30a1a4e62743ce8718fd43ce1ea92089d0f0bb43b883ff05aa093c85c911b1d0e43caa0ed09d03594e96309872d2749506e385828ea8330f4c1d683150519505e1e9832b065a07e40cd9415a1961a4aa09c129039950468fe896b00b6465294fc675253d098e131896b00be06e2a07cdaf18fe4df45ed420781c2081aa06c3ad07460ec492c540b875a0e8c195540981aa007aa03c4ad09ba12aaa02c0d704220b3aa01cd1b0282300a423c2f10f79027e423809ea80328845118692a7ff13d424e84f2a7db0f4c094862303460a2419753e985de007a4b2c96511b543161e990b921be0bc43494dd18c26183c6b8459d8b3a352a44bc61f08824e242b4433f9f260fb444b42a5854a0cfc0d3473d878e185c6e893828b3b33dc41d90c50b3a4fb43ce93e90e621cf43c48799039a371c0e5864508024ebc95093faa7fb189c0d153fb87aa189c86f90cb0d260bc43db83b327ee18129f4d3ed077a0dd420688d711664fa29fcc08503454fb69ef879f27d94fce56b8adb26514fb63cc850d0ee24fb40e653a78ffa4e9a9f6cdc707fe0f5431390df0702072c32290cb27c64fcc0d184d9014602a4275860527da007c25285290a5a17529f9c3d521be0c44092811f27df0ecc12a801ea7c7084406b82c8a6ff214c46e45f787aa061417693e48b3b0ef467b883b218a0dd49f182d907024f5c20288d7110a4fbc9ef850d07021c049f993f50c4e4c4c1ea85f721be072c322882525424dfc1d993f709e61674051825aa7ef12dc25c825aa6ff0eb4979937ea5431b943fd908189524a84256459d8cfe1a1c41290811006163c2ce84aca7e74f7c286862726260f542fb87010ed21db49f593f327eb10040e553f3a1be4dfc1d953f18166481487081b8a7df31fc9c18bdaa7db464430286e50f6e) (ReplayFast.packedGroup 6 0x2e569fb83b28e8318943a04203840607323a0c741102d080e415820317b518b69eb947f1921080e0e68db3198220bc1e5862d28820244122909705da2e52100c203040241d25cac3c506560cb40ef81091729425e1228091078a05f440293831106222445a826712ce077c68f832b07d250e25cacb95031d3a1e32181b8998718d488389110a0a17b42c4462d8c5a07325ecd0b308152f268598f848c5b20ac3164b8f85da5232316c2630c5a20bc6618bdd171e2f64a568bc90ec22542661c62d105e51040488cc31b62524474391071b2a1d8484b908e9987330ca20c26318fd42c60a190b099871efc66153bd8c8605440dc433f8ec20cfa743c86d01d5330e7439382972b32ec133462d8f7e098c3164813911a204a3a1c091294518b66618b951d0e5102131c3d30c5a512ca5b81850c52098c40b87490e6e1d0c1ff936f277a43123a1c62d07a652dc3148263102e1cdc3a187490e3206140f594bb06ea0e04a55840d11b6254ca5f864528ee100486590df29820ecc13a823b0dd61e146d754c3826e05daa60c64503d60f4c17883110d26068ca548283047552fea2581caa97718b41e994b70c52098c40b87370e9206140f5944b10c207741d382f105da072c3229477219652fa131c1eb0c5a0f4c13188152961098e31687d50f9e52dc314818503d6512c1e994bb06ea0e0419183130346072c04294ab0802191413190df288e09fc8658693081a236c43880ef00de08ec37c8d62a97752ec31694b70c520614a2583d307f6437ca6093bda77a432aa5dd4ab285652eca25840d11b6254ca6154c58c8a432aa61c1eb039610043228263047a1bac6d78cc1210a364aa60c2ed07a63d9c1fd9446a97f1a4ca5ec23d29531b5ca5454bb8c5a2024a2c54b9818e03aaa5bd44b039952d6219842d0ae152ce01b812e9ecf0fec17687d5261e4e9c7b354b1849e0b4414754af8dd608f2a4cc611293152aea258d4aa94f0fac9a6549d8c220eeca4cc117032551b61d68317051d51360728e3ca89720ac3165449822e151a9fac4590fd600ec14641f787a607dca4a5339812606426edc60f10151bd61e4933a8c5b18b41fa93f48d7f0f2485b462d8d7e18b46ed944926722a0c53f81cb030e42e410886f5039951266ed862d267243ac3b8883aa673376c31682d510754a7606280ec9bb7107c6ed81d90c5a0b4c127929d03d6434410881c515b651b294ec62d05a651346d94edd82c23c6a75dc47d1ccd376e20f862d05a63ffa55fc3c92891290617683688c5b1afc3168d4a93ef065c9c546f5875a0bbc37a462d883e18b24bfc0852939223e1e486172895204e4be88128c5b526435f83d30c5a2a0c53f94ab03d625fc176821506520734092888e92ff18b40e594772955223e0f583d3267118b6a4c8db307a652ac0f594af12fe0bb410a886106521efc0e281852936065c094819b023e434414891ed0e324a7452089f721962afc1b680c30c5a183c09b81a9111e202a4bfc1eb03b20f4c7ba82410dba44a4009805b00be07140c28ebb10c20ca4a539447032e04a43498291253a1eb43cc87a708f24f246ed8edd1d9e3af419e897e9d7707ac12086dd2252016c0e283ad268643443cc80ad032e4f2428b8ee31d7605b470a53b59006206c9da5339a8da43441d69338a95f36cca4c944da89a06ec5ed54ad818e2f22a53c3d3294d52aea4c8ffea89b07ac1e983c9289a218419487bf02123e1487290b6a89b185c1e483ad2686434438c944ca9531b644125207a366481c14953878c464e1aa53c1f90d5a0caaa52c5310c09528e999908b01cd13de1e484f7216d528618a83b2a93f090c155549988425262a4ec88b2665526e1e981f7024a0ca2a4cc6bf1a9551b6053946c9f0f21d44ab4ddb9bb63b347c383b290cb07e44325497800e056aa41c21d058d51b61e9819701424fa419453698ec2119237ad0d101421bd29aace9d1c8a0394769532d9ff23fd43bd8ff68de311e437850d38baa3f1a7b3c21706d537460a68f668d7f100c35f4d5387fe51b2570c4350a891afe35f883a94d30ff485c4a678e7e4cb235fc6bf15c22b746a982d5049e07340c290d1014e4d5235fcd5305aa520ca1581cd049e434405380ad07a607ac147818505f61afc9b48a6707c60ef48698dd094cf0b545348a6726a937461e9828f0e323744406862302521efc2b8856f0a4a17626e8c28d051e02b438c8dd110215256053828ca18f16ec8635493826e06e2a48c0c71b2952360a8836c9ae304fc1a34d539aa636ca6b2c06f04761c046b24d53839a354c1de8d7112fa21548b88cc09ae30e041e981eb05da0ca409488610f7e203c40686130c1e1c646b8948b815a51c26a9c2fb0d7e07349eb942b077a102446b90a111b221fc46d887107a65234311938702524eac042948b0c26354ca47c06f01dd52366b1806f291205e409b81cb232a02e4076548b9022203c38c87bf271552262e28d9ea757188c9d554879b26521606380eca9070fdc12783d303d60e04107828f21d61e1c11c548187c651fe1bd8408a8fb053c2d8547b84a60a3aa3cc0c50c724d3244fc89f0f9551de322840104c551d61de880ea8e71ffc4125469877251a29cbd39704cd51c60f582df052151be3ba9190a8db1dd43b990c4a8d7021404a81a30c4e35faa21c74505214ade95b83b91166))))) (q (q (q (ReplayFast.packedGroup 6 0x103446d887128824e4455094451c96364c9ef8c3925964654709847709fe39029efc5131c8543c698f90f0a5970f5405c940901ce047c9fc50f187fa190c0dc80d701aa30e4878801f023e49ba916c41f1019456e31c80c5294d307e0a1813f183d41ee343867f100541d62e685251aff110488c4a23896213d2406c80d1446080c0e5883b05da1dc483a4d33829a41ea68dc1b721e1300e6998d3a9447288c406883a9447300c40693eb0406098c68d83ad144632046918d4d07c6072c1bd935d11b621c45418d7b8ee20b2a541c2631902080c05c81b721e235fa511cd1b075a1de4601880d27d6080c13181cb0ee2191416590f115061efc51193df1a764fcc6bd4a83840643c413193df150543c617781dd097e30e4550940883f707ec1974a2385de07745119409024a07c41974d33a7e634ca541c2ef03ba315c5418d3b281230e469993f122d93d1e37388029a37300c40693eb07aa0614101877121be0ecc12a81cb0c8a346c1968125023e066c8659409003e46546d8c05f0591346e1018771275e19141ea81850766095486f87b11a3619ec33a944b1006049408f931f281206e268dc7b10c8a0f540c287db0c46432c92c94a90dce08fa10fc971024a047ca0493150592087c00f4c03901a19a410149679032503a406c80d05da080c1f893eb07aa0614a0a880d04060fc49f581bb07aa061417683b304aa259c06d92ca92e3076c0ec82c692cf086c83d8059059120366d993eb037620bca20880d0eb6259a406c80d04060fc49f583d5030a437c4b88623275604a48798a15296a4d4a4b8d3eb105e080c1f883d5101a51040c281bb078e080c6908daf184a367c39383eb027e183c408897112f2426c45a81a71b6202e48ad480da7d620bc0dd880d0eb651044b3cdaf184a43c46c9480d84060fc49f583d5105e06eca20880d075a0b2c163805b12ce47c49d5496784060eb416582c700b6449c131915728c63482406d4410f7e080c1f893eb07aa061441790df0376098c3f883b30486095468d875118064eac0428daf078e1c9c4b3922d1019300e3ed8c030f62347e32088249a3719eca334c0382b2518c6018d1f1a361c9c0a08f46a8c736bc612872728c53f2e7e58f6f04ca3a5aa33d47f07aa512c35d811f003e084411b546587aa06149e982c704261a4aa31c13f1e8d505e10982c8a7d74fac0e6541590320ecca07c2bf06d54fae6d9882f04c6503a93bc5250b9a187c2208568a1af031486b8c7ca4d719fc3a85193829a051c00f515b875a0b2a83ad35f035e4b6a7b3c3ad05e2517c9c9869298fb0fac9db4a15806e00e419745eb806e518a20eca1503cd0c3e30f915a84c301f420e420384060e042f583d704c249dc0e581850802209c3228cc10c52098c10183751ece0f9420688d511b622e44a9830f034604241918311102e0ecc38c82430e1e096c006807d01024654302813722c61684412875b055641d407294670f0231f283ac40d20ea2362187c20306ea17ac1eb826124ee072c0c2840104c63d9c20688db12a633041f29477104e0b8c31480852326205c38c926b28ce0ecc63e830f04761bac3c25193810a080c1ba85eb04c249dc0e581850802098c7b3840d11b621c4314864523264f26a1a9194a3270f5c3e78313076601e4927825b104a19fc38a919310053e1e0778f870f014e5e7218ed101ca3a6a93bc41f0405489e05c94928bd7080c1c085eb1b651e4609b87909aff4e8c6bf462d87aa077c190946b04cd17ae10182610bd606ec13183d505f616743168f6727ae41fca20820306ea0f1c20288db10e2521a83fc06f1ac53d9e13085eb0376352a61cc62707aa4faa316cc3919360f1ca0a862c8bd711bc1014261a44e080e9e482630bd65194101826118fe0bb420083d5030a0ecc12190df0c5219148658f67102e0cac38c870f03e64e9c412836b0eb607fc6a58cc107720f94153907f1b613d9e176947f1ba24eb492f840107aa06141d9824321be18a432290cb1ece1c5412c86d1003e4654520811f017207fc0d180851a963304a3483e524ed497e2008151282d09861019465030a0f542f584012792098c41382e30c5231fc13088170e32352c1dc93d728b250ac46b8dd91bba22cc6d882e510ee0914660426184c6080c2f593c9104e0b8ca328c7f08020f540c287bf29220ee49eb94592856235c92f9397048609841d983171edd52469e48d4aa91b14942b8856d0b9a2392a42c52d0c0951fe1ea812528c54e5e6ee87bf116618a41ea8dd924be21dc172939703463a5c45082651edd51969e481caa8b30ee420553c9905617aa9d6c7d721e517ae9d685eb1075365644988b190fe05da2f5c263275a330410181bb0bd6365464045eb840606eca2083c71982091440283f5275a080c1ea8daf0e4e17ac458897122f62044042860f2756367a2f5cc2507da05fc9e4909b0bd6232c0d394651a420b9409b9416a7f706ec41d53ada8b2330441782fb27f620bc6a5917111b621c46b18d9300de5212651c7bf0212151a550c1852196189c550462d99463244316806f06f6236c46c887110fe03b407780b9010a46549d681a2a8970ca435d832ca87301840ad539787aa02140cb93969ba30fe46e8538d85da4e3284bc245067d36c619583b303be090c1344d95984e36c412280c3067e365283ac87f02e9) (ReplayFast.packedGroup 6 0xdc096544581560a32a20c7bb0a5a0be2a1ac2f506d550a6168820f07ee43aaa12c52f0f790d1617383770689508617b83b2a81f005400380b0a7f31f1c307811910f14fc600391f6a7df0eeca1053c5810a4f129f0c119179d4f7e1e19202823b04748729046a77b0df47c7887ca75307b40558290a6a703940ba409b884e026a995c1df295d4c960628e08a62f0feca3952df8ec21412961c51f0a894a8600180dca2f70fe49de4cbba2f632ec9955187841e0ae41648967875a259a04dc057230e026a936c1a9026e4a249af8819285122c64588886856f0f2415b520985760b8a8c4c5290a4e0be2871c3e326b90986160826082370b5c1078ec5251206bc15c41118222046c42450b78732099a7c3c35b058913dea128978855b045427b42a9855a0e4c1544f678d620a4274bc115031d2496286920891873a5c4b18f0e90274c94492480d8c2e21f208ec3c10c2204740c947a187c61022188c3c90c2e221485083108e5f1bd48729202828b0fac0a2459d8cea1f72188d33321c62042182c88711860c2215bc885214242dc1828f8484c7005400786fa8447185c1e488132665087e219842d0ad1080e2ce83d704065104a3181850c52072c1fe90df043e0bb41c08dd126be0ecca3f81b3028e09547c3421fa8c606142ce83d7040651040e583fd21be18a4131872f043e205c15b822303464eac092811f27e21e841d682f10622203432290cb1ece237c3a3851728cd3d9e8ca83fd280a0b3c9d7815b045611dc2cd8f66a1e33aa4870ce5501ca3b8a7c3d0cb003d1e86101859d28c606141eb944103960ff486f86290446068c08f812527e24eac15b821f102e1cbc1d98255101a19148ca90cb263e50e42ea8f87046a1e842568c8128293e1e19582311ecf1e8425693de8f4314643d084aa90e70ee41344223856e16741eb94630c52087c40b872f030a080ca2081cb07fa437c13182fb032e19148658d1b05e20bbc11182bb11be46543a381f30d561ad428b93e10dd203c40ad8605291a490c2cf84a51902417481992c32091088e101859d28c651040e5821f07ae0adc0cb8d1b075a203404283fd10e64a041678223065d346e98b8330856f16741eb94630c52087c40b871928821cbc0c2820303960ff486f82b70346049408f93f1101a19148658d1b27de007c1888a8328d5346e40693e30eb6352c20688db12a61e046d747b79d2e513476642b78b3a0f5ca318629043e205c38c826328821cbc0c2820303960ff486f8085032e191486582b705e21edc3ad88df0e8e07cc35a85171fe23c4c7ea80f11b5e00cc96f806f1f0d1ede1d69353058e00840f88c39142a00ec11685171fd63fc47898e431faa03c424592de856f061431486452196065c1eb881707fa437c1d9943506620cb412a8c390e8e139427584d921e208cc30282b71032237c8f985d5095e511215bd3af27c61edc40192a1003e49b42949444843f1cbca3181850b3a0f5c101944103960ff431482630f9e1f5440686452196087c15b81a306460c644509259056a52f215bc18507ae0ff486f87cf0faa18a432290cb11be1f5c15b8f6691bf1dcc9d442b7862e0c4c17783ad030a0a6417d90e11a360adc9f88517004200ec72a8fa7200a406407886cf0096082435488dea1c30ff4a0293af030a19148659195059e438423b822b2312007c61c803b0a2e12949ef4f678c8a432c1fe83b324b20ad412a82b3056252a49d791950ff61b942ea86d11ece134c26b84a519023c268308fad209240cc777905d08fa3c227b3d3e1292e02ca10fd463030a167431494410396191486588150faa1f3c1eb820307fa437c7b39259281e1dd410f93f89ecf1f541898f6728d5503ea3181850b3a18a4a2081cb0c8a432c10183fd07ae49643ba8213059221ce05c8d4b0e7721cc206472fa8c606142ce83d7040651040e583fd21be18a413182d9281e1d0440b873b0e5e1e249f19465286a068c092811f15b64fbaa1ac185032e50d2a32c3fd030a0eb417782cb28ca002c9f8543587660cc412a81f10165503ea20859d101a080c16c9463030a0f5c0e583fd21be18a43e787d51a962b6c206876b11b621c4a0781a30632087c92c540fa8c606142ce83d7040651040e583fd21be1f543e7876b0fae0b64042943524b20c4c18b940f0e020902a1ac2d9042650d41645489830a18a432290cb07ae0ff417687f121be1f5498785f70eea4ebaa43cf1302de390aa35c5171f891076354841ca8d30ee4136546798fe35f404a8ea8a8c751040e6544599023fa2a20c82b0b3950ae001812ea82b3bbc75680e51cdd503e2ed8c811f8d4fc60db90cb28114fae2938604a7c3003400180b2a7bf176c6409012a5f7006400580aea5970f5c3eb8621102d48b6226812b223141fe30f84f50bfe15c26b2c47925f53206a448d62954343549ae480da856352a36fc6830dbe43e400f45df8bbe16222cec203101a167416c883a95070954051918e901b10842ce462d8d621ab4197459d901a0e0440683750406098c91681cd039626441ea83fd154216746408d231a9a0f8c1dc935d11aa235c46d88c5116621c441d877120fe2a0c1d98243057a18b46b2507fa75e1f949f0459d9542203491682fb0b3a41fa550cdb3245a072c101883b0ee24ebc32283fd039a0f544c890df101a0dd417d859d1a96)) (q (ReplayFast.packedGroup 6 0x3a4e2b58e930ad94be623385aa8bf34be42fc55b1a2022504ad2402f805e56c204dc1d1013556ee0e887af068619cc42e820c8ddb00f437645a78d36122c2d355b9a2fe03daadbcd0706f634b2adad16923c556ce3d18702a3b31b2402591d9127d56c626191c4ab5f0dec6a755ad801a12f2ad5c6b9214d56a63928e06ab4f569c5bf872d16c9569e394872716d1569634d847d2455568e36b86e304751f2e29c86a50f950c5618a829e9f0f0eb47c348b1822e22c4a4c55a18186566aacfc3e70c66468284bc0cd212d56761e387271c0d566e319860b2a0d56661e68310a7630fdc9d85509818a5422ac8c1170d7e2424ac84d95827e46b41bc8d94ab2f0f4c85c94470eed168e2d188a4ab2b12dc2794071804e01c28f1c6d523c5564e181903a83d300d40f455918b724d3aac7c8850d7d563630c8568ab1717fc2fa8568ab13187c2b4542b801e50aa426c6070c5e21342a351bd876e1c9c8de5587827e0faca9055858c3a068a853c6190b96429a9bdc3d303d64dea324c6170c9243f47c25583877a1c9c7999458ab031e044a9892caaff1834583557da9ee2372abdc4032a3155e636d9234a5e71cd497955778e8e1f4c40b433f819a0cfa4bbd0470f8e25daabac3c10325509642a840c82370e0c08d53398c2a4ce2a02c3fd28094e4e12b9392a6430f0499042f785ee5092ab9c02701e116ce02b85b2a6e318a49b848bf92e222fa9b5c3c526d5381e3058e06aad70eecab5542183125082432c6ad10c955c62de8c7aaadf0f1c407556d802a04baab5cf8f032941563579054aad322149b0515d81864572ab3d0e522c155961f39348a133234c99983ad21312cce17887d10f792c365998b0ca86f030ca1b5563801a000c0575523aa46193a9e0c56d0ad61f6401d8454a01b13ac9e04e539ca211f47295007a00e11fc8065561a05a39a672f8e691cf5557e2ff85f50ad93fc61eb881692ab3f147218fa31fe625547f8555d8ca2556e8ce840caab30bc48f9554983ae55223b4c3d3051e1da414955578c52205aaaac7eb0951554e7ba823ea7570f549d555518b8e2d7a907c529241d553e0378178aa5f0bc4a97554d891640ca9c6c1872719552e306908e808302ac02084f0a0ab00ec958503f87760652816d02d207e11fc82a554983b60a3aaa3d02d1cbe39a623e8e68a05b1214245902c994f18243038ca69597182c3038acaa9fb0f54a11944f29f953fe1eb81850c520ecc1898816961753fc58555458dee44a2aa1c6af2561351e30586071a8d547e4698b1880830104a8f546d87a651b2a52c3d7261e205a177c2ef05e25292aa0c3d5289e0cb419581d7284554fe31384eca4834904197552d83ae54b2a9ec63310ae06a2a9dc2ed2a730fec1b4520f85de483aa9bc67d0d161d5a137c63304de06a2a9ac3e708152cce5958145166554ce3ec832aaa63182c3068609178554be3e891f29ac3182c3048b688f2f16f42e38d608ab315643cb53cf87a64f3a5e9c60b0c1a181c5e9552d83b208daa95c885267d54a6824905d090a39baa93c3fb1049549635a8450a7831ad49e0543587f61fdca1a5523a23e06aaa90c63304de06aaa0ec3e728394ec69d3882486370c6c9d8524785da491aa8fc3d3007600fc9bd551d875a0e8c198551b8b86171c6af55198c8e0732a8bc05900b62902a8ac3b9077a28ba69cc60b0c1234e2a89c1671cdd54461ea818527d3437c9f483b2aa1f42cc206550d8d0219d43ed4bd9877a2f64a3a550b8b86307274ece9d04ca3ddaa84c63307ce541e327911f035954161ea81850d0e4ee49e955038b8635128aec3ed22b954061f18c92a9ff458458c4d758c1618243038d74a9fb068c00f85f3020d53eea798e4502da3c52a25c32d0f6243b6a2590eca9f33d1472281611e2953de4808650a9eb16f42e18d9ca6b34d6472154f39f8e38f40b78f0ea9e30ee41de8b28891f01bc247537fa6fe1032a77c62f0b0953b62de8d489d573b9472b80e51d554efe00693be9977025c3948cbaa9c3061ca7081b8a8cb017c2d64deb8792221485093331bd60214a3254eb828236549a4429b853621daa5dc7bf2975500e8ed83b2983f307ca0148c787d6231aa74c6ab21dd539e1de909ea9cb1aec3ee549787060e1417c40d9a92e036434954e38d6e07f2a70d4d9076552560f69494a9bf188c2b554dd86b20e1aa6cc35f29b1204e1f18812a543001495054db800a000c06d51cfa196473a06cd1e900320362a6cc10129af1ee417c53fd87b24ff2a6ac61729694d9631183d9014e4d92a69c05f224d5346061934ca7c304549f05133a2662322a67c64324a553361db830ca997100c0e5486b807a0a32069c86b01a553260d785ae987f0edc1dc8c3e9ae30ef440848c79126231c6b854c7848a0efc43b54c18e8a4e526b8c2e706f235c2a5fc6b7048152ee084830ca4ff001493f54b782da151a17fc0a7034509a6459887705fe09a2a5ac37d27b621f2a22c1ed288952be1ed83b2a95b12dca3954ab83de0a42409c377102551ce30f84f528e613caa51c28d0e161adc3a75497802e004406c549380fe12f2a48c7370e924e9aa46c015001e0372a39c4410a310d1e1bc8346a8d719dc3ee54678c3e181426b8570a8cb1c6414840f9827603e23dac7b50fb90c161e08115060a21f2397c3c90e5d518e3bb93aea89b) (q (ReplayFast.packedGroup 6 0xb5c3bb55999b8a0fd401586890d0610bc00984330032175432081bb1032036c2da87771f0e449a512ca25030a3714aec95992bb6571aaccc1852b32573631195c7903e432aaccd5990d123714015867b0baa1904ae3802b1b8a0f6434486830eee0b4c0c285d50c825732aedc6270a2d57665128dc52b3d573621992c121b956061f2840a944b274c01586630d121a0c3bb8a250032002c05881cd049e1a2433d83cd05a60a4ca68c82b0e9d2896aee94d093b3191c41d49c5ab021942015cdd72b9a0734ae68a251bae1a2434195d9005627343bb89c52a8e07124e2cdd715b6271431884e309c218944ec959d154a26d2015d5d92b9a28946eb8adb0d121a0c01595df13621ddc55e930714620f3416995db2a8e138c27090dcabbf5764ae695dd8c4a551caedcdd7038932ee1e28cbaabb3375c28b8a24abab461c32755cd944a375c28b95c9903e4352acfc81f2b3d571e735874e944b10bc21684a714495686322959f9cd620eaaccc431085a189c05684ee94a70b4c52952fb8d1219ec218842d25f613bc278958d8c4a1d4210fc623043d3c0e0b68f02aad30ef49015523876e532e1be87a0a1cb183487254c5aaca427499a51a387ca468a95ec6472995474e30683bb2b3d35ee217842d1af64b3423e8e59890a39726bdc42f085a40ac406904a91ff192c47f892c958f16f40a09520948f209c523860b15e1291e95e9523148e061431394c5156e2804a8489aa948f2aac8e98a4694e311e472c4a47948e2ada52fc3ff1af5291e95e9523030a291ca628af114020ef4acf4a47aa46188c31892bd0c9e24a449990a110aa19ec34687db030a2bc456383bd22c2411c5168a5f1cc229c417688af148e0f94204837510c1559e8ce8408aa5754ac4945547830e5312a91d57b2579537e4e994d180562bc29ecc75b0a094e6e4179518a57b20bc54751d38c16182455651878c6218cc4f850f7818e2322872c64b12124c8286ac1850c4e432a817c42d0866187c2b8502d87da5342803c1ad276e28e60618a389cb3176c04f4e539ca6401c72c500386fa102243cc87912fa0e449cd4ffb885a10cca6f4f6387ba068a774c3d70659394e72984850916400a75dc5831ec539ae0c28629219539a686a81929cc30ef4a404e5f9212194254fc117153d37e609b8161037202e40744dd79b8a20c46eb95d49b8b061430e95cc954b0b4c87b4a25813e2a6a50bca17154a1cb45124a178e4a1c9c50b4ac19ff63f72557c63b0b5929667f08f7304ca3a62529c3f123a5260636792ce8cbb0fec8c3409f885a10bc04f899d0cba1e8c4c049a3a9ee25ea4c0c42d085e027c4c0899da05a120c2468489205d027e32e809f0f4626744d14a4f8c8218124cec42f085a267438dc47b0902398232ec65d0e35268e217842d1cd1027e216842f08f21a0c33d809f2a8e1c0c73d409f8cf61a0c23c842f013e11ec24387031cd5027e23c842d1cbe197404f8518933b396c4ccc4871cd51c6e737842f085a40cc23f9048805f18cc1f59522805700bc0158663013f10bc21695d50cca37e2015c09f0e3600aa4c0c4790ebf1a0c33d87028e3700bc32ec65d085e10b438d402b8ebe027c0158ada901b122c75d402b885a194449488852142566435f93331f0a3e2401580850d4a1c6427895c711d6212c0f280f1101a293c0f58a17270626623afc09f005e11e4341867b085e10b48158e5d090a40d438187a51fa91c6e72e869188f6399a32ec4892b91027e04f8ada8a77439435f41d5aace4cfa04fc53b03aa027c4948885266602148508f890e321afc084842d1f0a1efc83f8ac6813f19442db809f158d075601784790a25074e0e981d510ed17061f695a08a7700bc29d85c11be61942211c2d5257900be017842315b514ee08e89a28847198c32e8691084614ecae686651bfd108e005818d00322a6c52c80b108462a7c4ce871b012614446e295cc8e3726743978ac08a831c0425244239536108c2e8958c88bf0bb41bf88d2884700bc56d409f885a10cc88c95cf27b100be30b8ee92ad22aac3488a9b084610b44938929220e221485085410d7e4ccc7c28f890212021401787bf0e32238c475907f09e226042868ac1133a2abc9be871b010e18c450e809f0f824dec529409f8d4a027c41f81110ebe030422f8506aad31a44ab489292b332214850933309863e22ab4c6171dd119b6049866ca7b3187c10f4df3aad224a2348cdf30c2e2b6c9ec80850d2237cc56d95990c2e10b45558ab709e218c438c864f21fa3e22accc09313551a463488df315b6185c9ecd333110a24a4774d5d30c9d1a464d58093012237cc56d8a9b0c2e202434886890d0619ec346842d1556143441d8ae7156e28b420789292b324f645238777018e1d847744df38cca10b46f995d4abaf042435f4a598a162962989c887121e151252cc61b2625268e4d1820314b1575632a865d2195574e3188ab695a716f456955d18b862b1a872d0e51f11150644290a10d7e15047c2558d885a10cc30c958d0ad6573e3df8109285d563621684332b19573631e90caa62710c4216931309de1c64ae5c085111d14ee29c853b285d5726217842d090640aaae3c541087d3fee7fd95c58b063d12ae1c70b0e1e0b2aae0c6750cfe1d4aadfc3c70e4e182c408559985a65662adec6b3102a488a017c6a1005d) (ReplayFast.packedGroup 6 0x1aac9a2512187e2371c12783cb27a600dca1888bf05121c2c51689c10dae08e288ec69315961b5c2524971859625c45195115801a000c0584ded9bda06aa86ac6190882443c2e885ff0ad5432e3a69394a18b2014307887aa1870f9ca0f9436a0d318d422e8506a0b3095c979502f8fae4fb49655007a13a3e4a801c6ad22093fee037817a9f1f4bd40764f338b7a193276cc62f156d3abe29681490b5d3a7e00a800f153539ae3fd87f50d25380e2de934e9baf18cca1b4dcb877a3ccc2054dc587ba18a409392e292e7181c4b99046885f093c16290dd085e0a326bdc1092b1d354e1db86172779347e44290a10d7e430c4074af19f1e5262143c02700964564139427984f20a1c1d94ae78db21ee4349495f91521ebc44d895f0fdd2b6e9ed92d695ab04541be93db031d2b4e02e847095971c2c3708692957b566c1c48e06956f181c3264aad888a02a42774aab8a3e18bc2c344578c76115a54fc03b201a116435c8816813b1c3403d84bc8017002c04e4a9d80164ec254dc00b2a812a5600593ce9527002ca524a8f8016513a543c00b29f929d600593e894e3002ca884a478016508a51ec00b292128e6005919291bf002c46f4a3380165022518c00b1aa528b600590c4944b002c92c4a1d8016503250dc00b274d285e00590689427002c9f245f7801617da45fc00b117d281e005935680ab002c02a4a01801641624fdc00b26e11dae005876a93e3002c98f49e380164ca24efc00b261d274e005911c939b002c8f649c1801647724dac00b23511a4e0058692803f002c00f49b1a27619fc25e49aba28e000c8e649778c1e25da4cac0fb25dd262e355898a931f13cc4c5c7990ea101c602580709313531c46b475f86fa5312346c5250b9615a2344c1a30ad615b401d86b909ae11520c8c11703211a0e0058293051e01dc89b467b87ea347a219c3ad07460ca2217c00b0d6e0152170c00b1b9600b210fc00724710076005943511bd004e1ba840c801726d400e89d3001616dc009821f2ba1004e00585b7002657440948ffa8027002c33d868d15a61f743208e6a8017002c547801d0c8e274c4d5801314020f9c9818ab6803b191c005912080330edc801401395b6291cad0800b9356375c56d801310562bc4305800a802720ac0dd94de80170b840058dd715b60074009801901b6461c2668683085e27ec4f189f10ec2108476c442f8c9e249c84d842f0866401ca9e83ed07d604dc5198e09147a190488a4683931228e44f8409f87de027a2f8c37f22e915061f882d321d510c609f802e885b4bd4325400b9056002ca6f409f86fe4bc2005c82b1bae002c216809f14e22a6c2868ab7135628b455593f315e1002e21081bb145a375c56d842d1596575449490a1124e426c344867b0ea2002c00c84311362150450b80b31d3e2ab22a0d0d50c821d7a218d5bf15cd10b62168dd715b6027c5238516885b20ac17081bb0c46375c56d86890cf610c4216875109ea065c8178ffb0f7e16dc341931b0ca2249c494909b214215043af860b0be2203c4ef8a1b07124c0a3afca07157a4c9456a4683813e375c28c45f18c4610c421684330c160f1cab788110f7e1c649cf85708a83262c4d8860b2add13b6210841f0481027e516809f086210b427684ef0c4e1894a6f44ed8d0613b457385410b6e027c41a8431085a002c00c80af2a7e1c646eb8adb15e2182c1e38e030ca11506217842d0a8113b604f877909da435497d44ed813e1de421684310be213b4344867b10561d42341ca9b05c21a0c33d87031af515761e2949885c3375c5238ada813f027c2ae842f209a10b481b89cd1ce611fc170455d8ebe1a2433d855c8ebf1a2433d875f0eae20d43a9475f813e2734217842d209a40dc832847d05c32a4c509800b003202cc7578994813f273404f82e1106a35ec51242e1813e285c17089c0813f27346eb8adb0ebe20d44c7809f0b6e28723afc9cd0ebd28965098a930e522a5250ecaf1155628b4ae98930942309947f649cd8d1219ec4e687531056285c4f6c4211fd92736170870113830074344867b0f5620d43ab498f9526284c3968a9c931326244c780c513c5262606680c7131126f6307851f023225da00ec01d136b375c56d48238266068a32bce5f26410076523801c80570f9ca2c401d9b8a0074512802b0b6e1d6c40f88230cae2b6cacf883b0c4218943288929110a26f44da89c1267e2a7c84349b5936a287408b90869383273451889c4937b26f4508933f14e9208e2db9547219606140e48823142e20a456d8651126621544e08a8714221ca453a49c1938227b44fd872913bd27b61f391d328b226d24e0c9c123a627b2411c18510453716512958d2a8e00749248dc50395492651286890cf61d4c0159249292e2b6a924ca252b1a551c00e9248ab1b1a2433d958d0ea52bae318864a9463273439489c0803b007441594de942f285c5758a310e522ab2a4bc66125f5208e0058431085a006405784f4803b57246e2802b003a176c6e281850c46432c32085d8803b0f3c0c283f510460ecca4b80190d12289412d81bb057e3714015842f003a004c21985d50c8220642da815507063b12a4bc1852b99208e0158a250016006405981850d121a0c00e80130d1a525cacc86230b9a4eacaa390cb02ae0be441192890eed5666acc86890d06)))) (q (q (ReplayFast.packedGroup 6 0xaec8ca432f939e2bb419789f915e2185c50f8a2907a652d452d4a1f8c2e2b6c4d349f995e20df452d83d3145220b4571937d134d0cbe416801b0022055c201832f13f20dd48c18a4a93f3185c1dd89fd07ce53149de8a54865f27e435f8109065e1efc7c2897d10aa103400d801102ae07641ba953b1cc229b24fcc01b0022055c20181d9111a25f47c493db06ea54ec7fe83d314c1276e46b840c865f075c197900106ea287c1f389f913b62b0ea878920943f185c1dd840911ae428450f94c513f2560c4ed49b9958626e4a17500183ba075c3f64a15870228526bdc7bf11ae35ec1974ffd83ba075c566c32b2b9e0ca250fca1f12422b32550c3e315424e0a792c37b14d93c5e1bb8ea3877a4e744074a6194c20dec97143919e4a0e449fc4e958c6646b2745c60b28e937c61f18ace97932f242044af1830e468a567c3bb15e12a5e8c981cc94a30fe40ec81dd02a237c24f2c3e707c6279251dc365134d2756305864c938f0a8c7d14365aa5a0dd478b8ffd20020d9418e810924b228a453683b921c60f8c46a88d711b2426c442887f138e065c8d18a6d0022006c0aa89fd027e3a349a981a6938f42e40c789ce9293170c55b4365a00254b47fe8f1724b20dd4969836512920f5c5148a6d21c6235446c909b10fe468c53680110036072c0aa89fd027e05147a2954f159e173c54b494995da54b41ba8f171ffa40040ee81d7145229b487188d511ae426c44290a12706273c1ea83310f7e51d42ee860b235a2b5c0de89fc8a7b4f6c4e34365a00254b47fe837525a619f434781dd03ae0d944a48a290a7a103446b888510661f6c19883d5138f271c9ad89ce8a7b54b47fe836514524b4c1ba90011292103446b888510521a2c33e80090d1e07740eb80170fb61d4419883d5015e3a2c528853d138f271c9c18ac8931f0f54ac249498cfa1a3c0ee81d7039a072c10183d506621f6c8c9862907fa068c0428ab3081a236c46e88711202103ca5c860714750d968008ffd24b24b4c0ee81d706ca073410183d506621efc3eb90df15da0f842a8c60b17b10d962db8ffd001207740eb80170c320d94198955f0ade0f541eb8a2915da02bc2a884412a6e4f9c55345518d161a1433e81d90012075c22a823b0e06143c4c743658d0a19f40ec81d706ca08ec416870286cb3ff43eb952d063e1efc30c85b7200249641ba868b0012005c1b28a29129217fc2a890df07c24d7446b90a113aa02bc059850b2a7e262c25749d5a7564354553936b22da27524a4cf1700363ff4008815b0d0a1a3c40184790fae076400481d7002e15ac6bf932f016654dc52c8aa7012a3a5474689491d45468e20090de86cb18640ec81db0022006c0ee81d70c7614941b2931aa0034b4c5454365a65e115c2d6836507653ff678b952d25a60e1a78bd2d320022a2a745d2d71ff929467828e8b04ca3c5a4dcc9b924722942800d52d070249641ba92d314520ee497990010fca468c4fe83e726ba23544fe83e721364edc55951a383b2076c0ee83f9037a464c1b98ad715da06bc0a8860b05722b3c8d18a42a003076c0ee83fb0766464c0cc8aed200206f456b860b081a2374480840f1565400633e868f0fba072c4fe83e726ba235484d9565159e1ffc85392ab20014bce52d80090036005c05790b9139e04b408a8e8aa5e3166c2ec4f638f1a4eba526c6291ec5292e5268a4a94c3283c1bd8a0c9497292c1be8a60a5a7105496952ef8a1a4eea969c41925a54b8e539872714d54b5e75082651efd4b4e0ed81dd24b20eca955caed1587296c3e38ac2a4b300240088017030a02bc016513783b607741e69136a4930fcc1e890dea47304544e351ed8e9e55228eec143068d474e30883e3239946a617393f89e4b46a482349b9822e04644dc4f219c3a3c9423f8f20a39b0f049de51a992fa215400c4a4d86f20dec5265193830a0f7486f518383b20774a9c515991aa17748c15121a83a103285cc9cf012228a21a3c2e7068d40a61fb824f059606141ec83b305e60bd421780a1014e007a5bdc1ed046d2c0e3b88824942b083c8ba48bfab4e2c845928725165120f628b8519093e13d2111c22307960ebc8909028907317f430085ab0cc62642111c3f12172088c9a147698ed238a47a6816d1e011da63b48e1d02ce3c6a3b4c16302c23952111d19307e20f2c86f912105120cbc35982230e66281a111c3f1079644848c98289065e205412793d30d66088c32380550ed250c445f80ab0fb614cc01d915904ba1d3c33f870d268a1e9c23c91f1035e06dc28b8559107203c441e8f2102c2397241cc6470a2e03c47ad8f4d1e024aac7aa476985120cbc359881521be50c4385878925a61d3c51980ad0389015616580550589088e8c9912104461da4144945c8ed30fc49a190b884470fc485c934323260fc4127912128620a2419786b3044602ac39c88bf2b4628b2111d12123260a2419786b30f7e1c643b4808507e2093ca18874f0e1622fc05382231062080a111c83116f6088c5814769a32602141f8824f07964f4c86f9431106a20e4533876b0406133445f80a7015628543b48b7b16061efc38c8222a327093c868518781da4bd43274b5d84062d728acc4cd00b61502890c24f07960fc48909419226f371c1d95121849e44840f590948d232674a9486911cb71c6c72d5121a242) (q (ReplayFast.packedGroup 6 0xf6405691ec865f0cbc5458411158500460048a3b03b6075c342828d07b20042347c53123251a1600481db03ae4acc969441ba00e45c2209d1ad213a420a1efc75325550f461f195828037184c6e5400980360b6400442a58c6656720eec3bd01b3182c00bc72721450026210800906ca20ea004c01b07fe0024210836507be00461978a8a80130d945768365084203640ee868500360ffc33e868f030a28941da81db002e00440048a71037a28a4571842100360a941c389fd15160dd439383ff03b2076c0ee924922b2177409b909f06e602e440c9280854b2a2c4fe81d903ba0f9c8ac802b2b0604dc46a85dd243a426c4c24157818a18e489040d9865e26ec5078a8513264df4548401b8826006c1e882a506ca106c2108a3508260d94210815706ca0a941e8801b0826106c21089930d161a1433e868f01b22a1434586850eee29dc3329214883728244f2841b135a29245018a7301862636841813f284d106e50489e5077a102c46a909b083617744c2c9fd235a29b220dc3bd0816235c850832f1b961c6497a80ad15c6480c5534413854a108495a8af107b2073200dc4210826006c0e6441388260a9200dc2a506ca006c20d81570386104e0c283d90825260e364828688270fec86f401b86ca006c0df815794122a2a00dc1d90022006c0ee83fb02ad0f7e0c283d921bd0f4616f82a588420a941b283d107be104c4f48a91146a375c84d8927261e29da209c365054a0f441ef95150826292450c8a0288270d94a8a82a507a20f7c30589e10c6654248618a3687a30a941b283d107bf26b44c98985131a45c446a909b13350f4617183d10d161a1433e868f105a50021e8c2e3054a0d944168add14fe0f1c4fa42a5854a0f4421082e3105a29fa1e8c2a507a20f7c4db81bb14690f7e15283d107be264c0dd898287bf0f441528421137627bc21082e30f521e7c507801103ae005c06e89a714ed0f46152818d07a2108456443d18842264a152c3d106ca273c5048a3f22e2235445c8a21048a0f944cf820308060b8c008801701ba104c2008af1232a0aac1ef875b054a53749d74a09837a0cba4e7ca0d037a2b721e8c42105c61ea43cf83650022075c00b80dd14860f444d68a49145e2ae44d3c0c71d123bcc13280f087a3269c559860b06ca545431891a107ca282498383d1139d290e0048017015e27be0ce8af093c30d944c289e9140627848b888dd1202100c17183652a2a27bc987882d13e90a961b283d10549286631990c2854b00440ec801b03ba0a940abc36b06d21ffc0ab42a593ca0a924faca3f13ea2ac431c90c287a30d94a8a81bd15ae182c559863123420f9452142a5aa2a102c46a83d1263e2ae451b8a6513de2864402824505494c7ea8a840b11ba240446a909b276e280c987882d13e94c3e305840ea60718e406294e6a5f70f4c92352f583b6075c1ec829493373e4c4cd52f38a4a172c2d752ef83de52c2182c3790609205e3128816a5c74e5438c8e0686c30d841ad83b2a5af1b8c1618704a4df0bcc93752c18d0e1d4a95bc2d521b94aae1ee9556a4b3001c001815a8cbf197c25185d8a4930f1ca878810a2b30f9ca2c91592b0514f629e93209e3b3c740b08e569423284474d496787f6259a555c61f25dd16e62dc8aaa955b189c556475f876e1d7a0c8c611032129a60c38a688e37120c38d4f87874e3e1a573c1dd15cd1e1e3c394e888af172c22b4eaf8c863aba581c3ff16053a7e0038e9e8be30fbc2f8468d8c321a324cac037132948e6312957683d31aa40f44a1d8d5a488a26cc3a91439027626c809ca4271ce49d0431d863a066409851a3830e5042134c3bf04d108060e88200854b0fa41524a0794ce281a36fc6e70dbd464e0c292c0a3070f9495b42ef875e0bba409c3b710250d161db8344a2db1aaca5f51378c6a50f285cc3c726ed21963558864a00319048c890591cd51ef617a87bc9ffb14a42b54f25849e5302485c3e50bba1784282866b12160e2c9c74d7baace19325e4c3cd1b8e076c0ee83f507650d961b289a695ab0ffc1d94ac3a26e4b4a54bc37705ce5332535c3e30cd318c48d04413947e031c55843d187a2031c06289e087a328dc06189ee86cb0d941ed8af110520f441fa8ac287a30d941ed8af114d50d961b28009002e0f440579193082619a441382e28cd3002400b83d1015e464c20988290cd1104e20992d294a3031caa543d194a210041e88829152d2b264dd8a0f260e29da528ca6b07a320a452883d108262b0e8c981c494d720a40e54a6187824cea52dc323070d29561dd8ad487a3076c0eb83d1051a4b4a528c1872491292e0669212943f182c6e54a0d865e2b724dcc7c50f8219ca29ec8851252380a197c32f139e14f457689b9143e07640ee8a511ffa292c0eb8a55141a2b0c4168a6a94ab0eec1f187a11af62f22528cf2503b207747fe8a4b873e1ffc1b54a1f95da0cbc4e7867d0012006c3478a5493732bb419789cf0cfa002400d868f14aa2bb429e8a1f139d14f61ba832f139e19f4004801b0d1e14f43ee812d214e26e4525453d8a7a4b82525ca51159e2b2229ec9cf065e0dd40c386850cfa076c34781dd08022bc441692ad152a0c7c5258a2f214e14f44d64a5187ce0f8c5018a5114e529563ee812d214e26e2525c37507a62b8c5618a28943f0f4c7fe49f9a75e) (ReplayFast.packedGroup 6 0x161e0bf842908562014305887b1252275209ac13513a1150e21584290c9a150c493838f071a2332284c60b077a150a09ac1350bde161c2848a8d158a05044c3ca7d2ab924661db837d0a85244e3df8f388a8710ac2148d7b072a0e5c93445098286050409b862f084a10a41e781bb0a8627cc4f386231232068c4c389eb0c12142432680951252244c4ee88fd0bae0944262871905ba0a4a4c3c623079e24640d183ef0856109c3288927122624442eb94ef09721f941c1836d2512037c1d68082923318bc042850913d6028c05483ef0856109c328892712220e0ca7787e506da0dbc1798215003d244e2158427124e2444a7787e507064b1a284c4250852182428445878bde18bc213842b0b0e213c495865091ff1dc4a14489987ba18a454f8a4d007e11d422c86b52555150e0dd89868a1323fc2634135826a123c21584270852150c4e489b30c5e246476c87e5124e4ebc88389110eb6161c09b9195017214244e145438a86226448989fe923310ac21394ef21fe3b62489c1bb0c1e265c212842b122615142a989291db2123c52b848f04062682489c5ef0c5e2adc30788050856109c21489271266244446688550b0e0e541c6816308122a3244cc48f0856109c2148adf140a18bc55b8927220e24442c38585026e1f948ca93af01721d6c2848aba8a8717bc31785750c0e0f743148533091e10942158429156e175449389290aa615142a181090f7e068c955900d1bee37d446645ef891e2b6209ac48f085610a40bf81350c6e050452489131232213c44c81ab072e17bc3038a8110562b7a4d7c1151e41123e2478a7a91f712dc19748f982a60dba440d4a90e05152631d92f2891f26a44d781bd091e2ad431f8549153229bc1fc88f915a245ec0a887ff262e198c06485b0891f0f8c19a85490806109c1bd8ab515322744037848f07762b4420288db10e203bc0768085012202e40638a2b232a29140a7824f26de0b4489d90d1070e3f0a247c06f0b7e050c2478179110223ea4d7c9af13fd23e631a88f8935f26bc55a48f98856109c21485bf091e23e488389110a06489c2c34a63a46a11c433a800308a9272e22a868c937f18548e649af87ce29b24d2c45308a2000c95f4997884a10ac82387c723a119b63f28584891f1094213848e826b18dc52481352ac9152653b85490a22265c53d89a50a162a8c33681bd1395265e2a4850b14f6109421489bf132e20a44d783bd0c26298a4dfc829137d275e0a18812937f29ec2a4850b13ae29fc54389be94ff06f453b49d794f629dc33689d7077a184c53f49d7837a275a224c44926352a2e0a887ff299d2a1611a84ae8a9315244148aee94f3184408b9313293915262a48a850ba216dc53c8ac494ff10942148a638e4a3adc901454994c629fc53d89a9151629ec30b8a910c76298c212842b13fe2b1408b949d110e221448788d70a921f1c52e840122e239845228a6f0ffe4c5c176917b02a20b0c1b94a9194c629fc5688a91158a16ec53c4a9194f626a4545c97f150f19b4554497f888225fc3df88972b161c64ae591ae950b298c53fc9ff037a274253ec37b06fa27fc4e88a5d146629ba53dc831151929e630b84250856045c989936094ef27fc531c82914c519b6212842928ae18543364a738e324aaa536c639084e10a40629135276d269628889a4922718dc0bf842b085216ec862891294c7298c577491392262922531ca630c722ad2531c9a9106218f4331817f0856109c2148a7314ee29e42819337120e04dc09f8141218a298c53e8a6d14f529de0628a7894e7539c0628ab494db1ffc9294a658e4a3e22524c42b084e05042c34a478c8624ea521c3cb23c128fe51f80c70186305251fccb1018a2fc2435c19710d604ca51ec2df03de1bf41204a3b818e0f94318890b2342103c1c59197124d28e646f89de946f269c0dc4a35a75e237c9274a33a7560bb41ea838128fe4e3403c8a33135a483a519c2ed070251fc6e8801e945f093c1d082f3051e4adc01c801e9453188c2eb857094430bb47744565899e15948b949f793ee51c250dc429085621ea50cc3c91c0d25fe30f942f1f0a04244bd897f233125de39a832e8bcf170c823897712f6179c4808948942f0de41bd8cd6941f33dc6cf87c71b650ae616882b8941b0b0c03b8fd094131e6c8744a0789ba54920edc03503b5280e9b085c31cbd28061f291a093fb107c11149fb8afa15e47a549f596ba336a4f8c1711c31006e392801a913f3d2c7a985791e9d0c1e183889e93df1ebc92a489f913e079a004c009200127a60048aca93cb002473549e3801244724f0c00920511a0e0048682803b002400e400b8012002a4efc0091539274e0048a92939f002454349bb8012473a4dbc009148d26d60048a3c935b002451c46df80121b7a46fc00911bd269e0048a32933f002450d499b8012285a4c9c009234526160048a06929b0024500476b801227ea349c0090ed51a2e00489f08d0b00244f1467d8012277a2ebc00913a51046004894c86cb00244da432f80121a4a00fc009003d076e99886a925710766029929483af12cc89b401182ca05bc7124009801228ec5e481d7002207320ebc00903ae076c51d83d9051a5524008836508221e642eb841f15e2072a008c365105a002451d81d903ae0044208832f046d1046004868b0cfa))) (q (ReplayFast.packedGroup 6 0x1d141e9824f05aa299c21193d301562b3250fd08d266525e63b080c712a1192688693ae811b02346d441dda14220146b881dd238d10c61de83e5080a235c40295830e4e09148de81dd8bca09a2046cdad153e10c432481dd0119257616a8f2483bb2ddc0ee939112ba0ef430581870c8a2c0c6c88d790c624c3c8d0892912660f8c85088551a3a3a2c6b8840d0ffa1fdc3df871906ea0df49c98cf5065e0b640f991b72816491a4aed391077a182c65f83e522e22f648d08a1f11ba1efc3188719120235ac32885b70b86171c6c38d590a1a225a0eec1dd18f60f64439c24f05aa0ff40c3864516061dc4a2f83b321d61ee41ae880283bb0ef43058cbf07ca2b748d0408d9b5a19245bb8ad71b56182cac1842903ba56fc393839306fa25e44bd88b512a62404a3488730f0a1944046869d03ce1b0c2e3895c95af36b43248a9f086236ac56c8c7b15be0ef4305824f15ae2b8c6c8863105a24b8a571cd6b15de338256bc187115e2b5c6848a6b1ad52b7e1de95a915bb18c46c84ad9877a2ddc3058adf15b230dc55a8c6a95b32ddc30583bd15be2b645718627015a2b9456e8cad190e2bbe9878aed86fa556a56ecb770c160f9455a8add17b2287c67487bf0e320df4a39955d0bfe16dc2e3856908823562572cad915c64e1c65f8add956a45c46c38add11b92b8e6548ab51ad52b7e6c78cbd0c62280256ec9010b86194256cc60b0e4a372c1f28cbe8c9319246a4434787d20d1a56bc3fd2862093c1ec818727a64bec1d98645015a4ff4313938718720c5417789a7052a12e425b91950e9629d402f899295a30b5412783d907fa061c53393d303ee2b36349943112e12aee9a293d5070251da55bc0ad2885131e0428435098d2ad63b08a3a95470f94122937326b92a7e32481cc9433267c9d746499b5210c46d68abb03762ddc54f882f16ee2adc318930f154624a45c68c792ae222143978a191406192499986bf159a1c6463987bf010a042455a8ab920fd2ade55b8bc681b30f1c06c4a9f85a62a7a566d3830dea318a54fcbd7159a0f341888929153d2b366c8930718f52aee6d68abb08612b2e258808528e52aee0dd8aba959312c42824abb905e2aec5eb4ac598f64df46d54abb96ee36449878929110a428499993610d7e1bd47c28f89010a04243df8719158a32dc55d8ca8958b2ddc987892921423e2438c88852666021437a9361158a1d846d54ac596ee031c9878927220e18c428284b11b3a51cc6bc4ac3910a428499986bf1f0a3e2404281090f7e1c6455dd07f28e62ae622085d92abd2ade6c7937d18d52ad66358c63261e24a4442933326c20214a398c7295670f0cad444318862072a558c37b278d2aa61f18c00954756749828bd4886336a45518dad18461084319860b07e210c420f864f124e426c68e8aa7841e197405c926c95472ddc6d68c230b8232fa54fd30f1b212a7606f8ebc9533308c09f8d1c952f25345174a918c722a42549c08514992a463b080cd22663e4a463c8c723592a360038530950f0f4c0f582ed15992a061e6924706fe267c0fc940a82b71d2446f41018202017c0ad4a7f87da0334acd4a7d849e0b448654a7b824235fa53bd52b26d929be0d281c494db11149864a458dca2912524c4b70972286e4f28a56938714ac19745ef8776520209ac1350bde06344e145ef90562bbc09a85ef0c1a05f44028ab50c62286c5244a5d8d721142524c9290c9d291688b8477145701748ca4a05ab821c124ffc3fb0fee20924e8c52b108d27269d785250c8a465452485ae93671ffc581448f87ca4fba09ac48f026a2b621c8c37d072126a64858dca8edb190c34581b88a87094c128855a884b433454b413593a204d4212876c88270f742a192eb082629324d0c0a30152007a4c3c6ad0d564aaa43cd58b09dd109609a84250c4606142db85c70b7a2bbc54c8ad10a121494320882b14ba181454683b706fa21e44ff840d11aa23748838901130e11248ca80b913422ad2224c623029e1a2c2eb8448930f12e455a8aa91233182420748798c8218cc1f38ded026e04fc92987ff14dd1db62e18ac488531c9c9244425885227fc4d481bb026a16f42e185c7030a19145628a9915a22a3431185250c0a261c572842515524e44515876d11ba240448c476da2e2398452288ff14dd109e1de860b10f23a2a212c623084a109c28684410eda12e481584690bad261e404848f0ef220ea215c40f233a3982214c633100a182c0bf8429085623344938919a61e2ad2472c469148d161e31185251231150e01f92931f3a4aaa284c5250c4627ac3eb92cb02524eac4728570882740349554135891e2b6409a89d10a12161c577882b151a104c562898713fe0f9c3198607084a10aca908543156e24a42a981630a89261e4158a8d2aba0dd41be837b140a2972209c82b151a261c320882b151a18cc2098a6f262e1d6c55a89b31391104e319841294af190429284010d164ebc0dc94cf149316d42e680c893d718a429287d7025224662e6856c8b0f04d4568450995a217bc2c38509151a06ec4ff45098bde182c4ff850914ba27ac48c45098a120dd41bd8a0594de27ce20087ff171d142628489eb8c622ad24f3cb03107527762968149023e466a4e4c427085214022c3c6330b0d270e24781cc9367241432849a1884e10a44cbc6310a05) (q (ReplayFast.packedGroup 6 0x4ffa814c60916cd401e0f18a4c91cb188c4ee94132756338447281e2a0032e043e38b429fa3190c02e81af26ca188c2e68cf524a6035451b85d713ba3d4e98d92210b0d3d2e67081ca9e8f170c5b94df78e0237da792c3ad26f13ba651e832e9db31d2c39c832e9a3b347400f4ebd835e072a75bc24f05a20a32735d3fd023e30e41ec81851cd53a263a68f3922620a52735c05d1cd627349e94e6b98724ff4056862707b2061402e89b7139a12e4a5082950e8a1d2c39c832f08ce13be28c84ef267a13ca72cd0ed289614ac2da4df785be4f526fac5fb0e2d37b67c786509b5711643f586af0d6a4f0a6cec4670df21292406d2cd101a39648154d91829e1a2c4e6808299c302846704d8f8c1618246c248e58a4a23949e048238be614b44114c6ba2e612aa51bc3fd146d308e1ec81a3026600f46358461272d179e08c85e683630f640c28149029e06c4a6c8c228ab718a41ec8185295e0a5417c87370a56156a6c3c9b10c0911865f6948d08c135de002813284eb134413a93969ad74c8c9094d5988965622699c14f035e1a2c68ec9cd231d342679c93fd0c4e190c0c2852526ca158430284b9096e1a2c2eb836508da291a67ac6230a4a061402e80dd00fe1812674c14f0292273466d4ce1814e1a2a66dc14907b21a2c09980a1034617d40414c79849e0b4463c4cbfa25603248754c878c86035464389a6997b04cc00f80a1149932de129829499632fb4230c461026532b6179836899530054643c52d0ab531e61ec949483c702840f14c738b86362a635c24f05aa0a32631c7c717f9292e59b8b1716fa292c5b64c3788d2129a611c9cd0765308623485ac873b0a3414886ab0739306e1bc91a8981b494414f92ab0cf24b025f6c00f000604ca5c9c41b10560c52549c185049e21ac07e94ae94f7134428b42cd859a139c9554919a9ea36a2481d3db2939234628584410ba2129a20dc3151052106a45bc1010589106e20d88270629078e053801e83c307840f188d08837106c6d4479781d6175c549441b839a072c6a48919172636ac5bb8315080218a41ee8c7b0772132c6bc8d9108361034aae88d511ba16dc3cb94f512023714220840f0bc6179445b8cf512062b8c4d3852914f52b8e8ca8a831359240e22081851a3a0f8c17388cb04860ecc8c4856914f6457a45bd4130fae15ba20dcae3083630e45f644cb8772182404a872918364db42f484cb1206215445b8c0c98370ee4494893311662154606c26d07265162600c11902ed2fb61ee938d0702522417682551a662a6a136c0950e5209b25e4c761245107de1ff824f030a52bc1ed81f7268650c49e9874911be25c248cc1cd123236a25c7c1670819246618a8bc914fa35245c78cf515da35e448c8d90971f0ffc127818507b60bec45793d3171e53fc9b78bd58e921cdc1974bc9972636a232fc65f047d2e4e6a48b77172636aa5e3c187070207ac176924708663744a4d8251023e007a5c9ccbf156a36425c7ccf515c640bca7a955c96bb18c40638af18ec2232256fc3f723a91ee61ae87b91e8d2b5e33c915089ef0f2430b872509ee480a562ccf50f8e3672468c84511a12636305864f21fa45824a5c8852131215e31988571bad1af61f3898c862b36b456b8b77062a0ef435e88d52136308c1f3894a912f142c2e888969297308c9db8d90862b023418a894a9553183c6b849b980de03a24a5cb77105a06f45628bd6919f252c46746bd96ba102a20dc37d19e90c560468ad7083626e45bb840315e2070c1ff863d049e06141ec80ad27fa0ecc07e831525f60bd435e88df15511af630d874b052a1aec01e86bd026613c4a2886610ad12aa690989de862b2e3438c8aa9077a2b8c20488db12a6235484d882d062a1d6c3c08ade971b093c1689394862b2aa40c2824f07fe0f641d993fd0c7a464490993d10f72476c5168315270e1b9c38c82cf1b9602e42ee860f29ce306a18ac18507b202b49fe83b3062a0a52578caf107c63474127818725f606f45eb8617296a33d2578c1bd030e093c1688af115c60ef420588d7037a100c5eb831107a60e1c3328fc495e34bec5788bd7239a33d2578c61717ad26e656b89b9011a20b45bb8af116bb0f9c6114af1877a102c46a88d72136428456f920315e12aa61f38aa895e335ac9db8c0c95bf363c9db8c209373023420d8ad7037a2ddc0c3824f17ae185ca5a89b907c62b7c20688d7110a515c67092fb1a112b7e57188af19e926e69f78d78883726e456b83bd011a2ddc56f841b195a42ec5f6441b95be364420d8c2295bf32fc0de8bd722e2235c44286bf0212185c81f8085293a0f945ec87bf1b961c6430d866509e63674331955e951b2a3495849b9811a20b456f4135826a26e2577c1352b75044609a8110840304d41004849826a2122000c1350001233e09a88ce91a304d44684937826a24da339c1350ce520fe09a883e908b04d44224843826a210a572c24306a52b8e1bd8d1c95bf2b5c0468adf15c636ac57283bd0816235c85092031af12b961f383e517d92b7e5bb8adf16ee1cbc6bc4ae395c606f45ea4ae395c60ef420588d72142480c0de8bbc95c70f940de8b9295bf35dc2478cbc959b031c3b08acc95af2b5c6a44ad980de03b256bc83101192b3639290bf0f020e2c1c490aa953f0ff40dc4a67848a42e2211c3fd030e) (ReplayFast.packedGroup 6 0xb7c41e48638f2a4eba41ec293052200f44e647eba132054467093fd197a17cc45194710fd6176c2cd8599275e1e543c9878d2aaa0a423f5c151142e0e1c0a787eb0b52402c7728819204613fc5b647eba13219049d785ab0f261e543c6891d05221fac25740998c8e072c0748f470c820f640c2864708020524670814f1dba02642cd8591275e1d6c41d862924864c8c41e8125139a528414a8719138a2df241ec133000a12f453e8f3908271f843bb40999dba053c0a88ce1029210040748f4707b2061432385750132104c41e87f50ff6218c09289cd29420a545ea883a90c70f640c291db18d6511c4f28987107520f60a88ce10292100432083d9030a4ebc93e85ab0be614ac75e8d91024a00fc66d8c6b094e237c505883c8827052432081850b3e16a423393af107618a430293230eee29f40ad8d77097902660d2818d0c8e097428c8ead1d7a39bc41d80231dde011c20980732066026443191c325ba033c14c94771f5a0a8c830891d209211fc8f14edd99c233a63238a4d1075336e33a86790cee0be48dd4cbd87b23d2c0d14ca78c66541a545c5b114774ebc0649194941b39c473a877b1ce507a63b98a310eea1d244e940e98c8e072c50681e91a12142441386470a2e03a42db8a8b142e0e1c51d8ce1032e3d340b28f1a947734240c286410c521494302850907b22934754855b21c103a6506882703d23424323851708021904292850926ca19444968871147602140508ce1032e464c3b693170172285c1c380e91dba3d3251dcd09030a190431485250c0a14241ec8a4d0ab645ec50b838721e1156e2008641035e01fc74489c9097a4c5c8ed944683d3191c0e58401141a07a47e886290c82061451d824f14fa32a42ad4a3b9476540c2db8401141a07a47e888270c82329c8ca917b19c233a41c39477149a00f411e898729522794a314ca78172118495081af291a293465e808500ba03ac2d888710ffe236c50b840c9477100450681e91fa218a43208185147632a4653824f0ab7401c8ca917b19b633840028a4d007a156a803c0d71526401a7e8c7371d5703449554a93835e0614200824f295e19041ec8a93057627e498b91da994f1944495887f03d22834653919522f604dc6708a4d0212285c0bb4ca7941a07a405c8461149a021497f4a3b904e02b49fe8a7d1e7211843f080d1232a45ec3bb8a17070e4ebc2cd8eaa83d3191c0e58a0d02b627745e384010c5219041ec81850c8e308c0f485b72a0631cc6538a3b0eb64ebc3fa87fb17aa274c9558253288e0c5c38b82950bfe12ec0538ce103c616b402e876c994f329c207893310aa42e4206415b93ba19040ad80a719c228da0adc3d9030a100412793d314d218a45268e6b1e4a056c9d741e98c8e28344138c230a2e07a41ba90fd149a04947e850fd99c240be0cb87689fa328343238c23104e145c0f48375178e51dc4ee84010c520f640c28a4d1cd64ebc7e8814f139a528414a8a0b04793f468ca8fd12a263d6a7e8c8990c8e3f442ed41e98ca224ac43f892d10e22f1ca3b889908020bec320825d205e40cc7d681eb01e207a444d80e121fa021467081971eb637e479350fd8c520f640c28a4d021239ac0bb81d920c540be44c89dd080218a432081850c8e176c8178ce1032e078c2348769095208d44c386f9215618142958a9517aa4d0a855c0a1013a12f412994fea05f1944495887f149a3f4408494c323293f460c283d90c5210045268e6b275e190474485930c0a14ac254898714161b5c7928a949d131c44a494e6b8fea1fec5ea89d31e4a511a611c9dd080218a432083d9015a4ff43a68f39187234cc74487d5232a094c73589e5205d28363238a0d0395285e87e8a16956f19040c285250c4618149b2883b211a01fc0d78a57148e1fec02e8fd1227528361ec8641141a100455b81850a4a188c30293650c8e20ec611908d00fe295c25e87ff0cee511c91191db0b0e4532846d09908020f648ca876d19c206c412890ab275d33d61ec8525030a33d4a46807f035e16d4a6b94470979308e5068ab7030a190429286230c0a4d946b584b914ae1ffc4f283871479285e50b8d04956f4d9432393872756072c04280a108021db447280b90b6e4bfa506c6470396308c8469503141a4234a818ab71aea31cc88ed55b081d43fe2e18cb898474234a818ab71aea276432381cb15a22f1c639840f1266215487f840c956f27643a2895d27fa02b432381cb221a11846119195029206c48b9803d09e21ea455b510d8e8a522a631cc63183943f650b90fca1ff430c8b890b8a197054c0a5801ea13f07ac16f9094a11b191c0e5908d2196427c506ca1706ea19041ec86471076426416f90fd262e1ffc8bd8151141943f61be8ccaa1bf324c7308cc6941b497c1b783ad141a0a4a866c291052608948c64c23a75e1e543c986411606189c05693fd184611840a49194a197427c5e3908d13b22b4485c83e52186182c1de919f0c6243161bd8d10a1870dec69350b986f6324a84fd55d21192f1e1ec8bc6a11b423484f50ab8f2a0a4a84fccd71aa2179c6a247c799ae35443e38d44a11b42343288927220e276484c8ad10c8234dc64f8d3f0c62031c464875b262e4ebca3b82df13ee400c9ea50998e661cfc4f287898f124eba846c647015a20ec3a29470a05f16d42d8931d0bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c02f8ffea57349b404c82dd0132191c8d185db2a364d521b6c3ad04a60db43fc832e8f7b14ac3de526d813220bc9365295a3fa16b2936c6470a2e067a894c4ed046e1be4894512792e61db20cfc0990c8e449c0cf51a986de0db4179821513ed20e6320841505ba0f34276823f268a07bc4b58d1d043220e4927515d9eea4ae2893c2dd235140be24d955295ab20344948b7b110a2b525bdc88526662eda2cad12b257111669669396833f116432385db258e067c2c8d2cd042a054c2348064833f4b1c3238c8f0132067c81791b6833f191c04c8c8f08b22644963819f038a16442ca82dd10562dea849d55509d92dee9368973a8ee2dea0cfc5950b6e10540dd819f2486028416e83cd12e6027425e825326823f424b9c13705ba0f345f5805f046e07ac4b94beba24e25ac1d98277046d25ce6ba8beb212645744b9929488b302643238459258e468e05591a2a58f026416e9396a583538489985aa88b34b0404c82dd272e4b1c25384ad00761bfc22c52c781320b749cb864708d24b1c966d17b038a078c0cb926f829649ba963c46908ce191c4c8809905ba4e5c20a8c8f079a3dd411f82370dfe07ac0f6827722420ecc963918da31a46da963c0990c8e169489381bb105649b28d1c0a5015a468a8d4d397015a46a2960c09905ba4afea8d8fe8a5732cfc36d823e8f7b1fe43de52b3a2da1c2ca684b3f847e2cfc11b5291847e08dc3589290a55f273434152959a4e561c616515d991245745fe4beb97d6457460e526d8c5602c48fa92e8a4ab19044b58f7528c9493e89085b4a4930054003948d0ed9489e1d9913329ae16ba910c6012241487697e85aaa3db016c11f51d58eda01ec9cb51d19246093c11f82410586084c0f689712426508419744e1a2821da213ac28d052209d427049f1a9f653cc0b989f0a39f180489951cd9c8a05ac71251bd835e0712647c41f01312fae5f5802f191d10be1278eb7085e463c0f69421003d46ee1f8824f079a2a948a695c30e9d46de0e284151d0d45060c49140a3534e5c05580a52347071420a876c882f105c148519d83d6502c868519b838a06bca674f159e2a3f1c0b18f44a33305bc789519784a6007c25d8082a31b40bc9cb51519e4e39bc0b08f5aa29b0a4c35b828ca26b45e476c5133a8820eca041c01f03c6020a890c52b2882511c19750fd829627341b050e1818e030c60b50ab88d212b284cc48d090e39726f9cdf3129142360978768a00f0b2411387aaa00717cc9c4500182a6052c4fb4f4b93823b12772c72516092cae1f183e516553b76129832e9d7b1b9436c84ac9a3b206468e4d598fb23562756c5250b5601849294e6b9db24f2a6fbc3e327dd32361f183e51919364636d85b09aef07aca584d578c4a274a68ed21313c9342631884b30a05265e05c8997148d31ae3208c6a99eb237c0044c6b8ffe4c5c63585b099d31ffc1b7499788b6265a66fd2772b9e41d2635c75b08b6141a4d9c64113652ee622680ab09e12a2e3ff8a8a967f1ac43814a3b8b2e28ea589cd3701262ed2580d171208e322256acd571772298466f4ad1a0022dca55bc3bd07762c22549c18929091386270860481330264a8c49f79a3a029400f48e5a55e2c0408a8b3e8ab718cc3188b128363094c14940e9849e2b5204cc647039603a43238099030a190429286230c0a4d941ec8401213206c49c394132756239405085cd097a19dca2384550ae20b7ca3641b18132191c07481b10ffe19042009099104e061429286230c0a4d948468ab7070e17342ad8d6b147a27922adc3d919ea3a24289824f05aa0b1c3d58227051d06c632081850a4a188c302936518d6295c03f908c81d3191c0e58647013203a40d88509107506c63ff83d90c82061429286230c0a4d9432381b110760e1c8ca8d090ab6145c3b440e98132061432085250c4618149b280e914ae272405084b902a24eac5b3860916b22d0c5b68b4f07c60edc33440998c8e02640e5415b8e020b7c40c87aa8133056c54980990c8e176c5e38ad128ee37da04cc15b01322a4c63587f515a242648ca882707b2191c40c910d13ee1f6c80186b903f247ec02e84ab0a260b7c3d549f7a13227da65ed2a11b56129a635cad1275e218c3c68aba952703a40ad8827107b2e045b985e71685056e323815b03951fae18c92aa82b7026432081850c8e10048ca8a930a2e1fac0ad80a1032e067c41d883d0fea1fec2c78bd50c0a4aac25e80d121561da241ec6470132465454987eb02b620ec44c819f032e029c2ed8517080219041ec8185275e1ba42c99485146e12a436b8a0b0eee4aac7e8944728da08d43b4415b8c8e02648ca8a930fd6176c20083d9030a27643148899149a20f40ad8e6b275d056e0ad8a4d0c52191c28b840107b20614744859309521b5c5058f252b2d308ea2389e495274ff441d8c2314fa11823f5c64701321fac3fd87f501d23d1c32081850a2e2a4c05080a7033e276444c881917aa4aac635801f13ba3f446544c6ba32a017402d84a70f4e40cc8248fad20ba417ca948f5b1cde484435086d523b21bba549c64701321fac8ca840107b20614674819b107639ac41eca9308c11fae8ca864107b22a2c2d885af1d5e20ec23384690a56078c5ea8a4d255620f489889f923f50266074864701323d1c0e583d9029233840a790990fd6) (ReplayFast.packedGroup 6 0x264817917b083e0b741e694771ffe0fcc0c383b30c8606e40a4917b29c20be4175867aa05f02641f9841f05ba09448bd9126a0031a1c17c4f678b8e329276ed0e1196603145f94df58c6223226d5c6fd065d119636a8464997b0e149a24a978b8635ca529cfa323c63f6a51ec253283527861f7917891f312a425685cd27e9086e10d8a3d05c20eca2dac24f288a093c491821111be50844fb44598c8220642da442f85a6294c10d89e080cb026403286470c82116421793170ffe1dd4435c3f105a6093c1e6841f13222a5c8bc81c51db24e52217c459013201941f882d3049e0f34323841f1322088c0749133085e071431393fd149e49448a091db10d612e433d92770bae0844948442f81320f34323899100ca093c1f882d3083e088c89984590c8210bc0d788f90cf62b564918d1c91f3190440c85b50b5e32fc24d91d0885f0fc416983cd099a468c0dc814f085d116604c864100ca0fc4169824f079a191c6e380e908b24c5c3ff917905e6237c8a6841f152e07140f1821b11f12a5e8bd815115170b0c1b7445981320f3403282d31b8e03a4415882f0c820fc41278647083e088c8998459038a18ac8bf82f929ae19e4343867b0e9e464c552462b85a613348c991ba88b302641e6806505a6371c12783f1083e088c89980e9105e191c28b882b0376116454580d5035e2a5c2e6862b149e12f4343870d05f24fc45524a97879a0b4c6e3824f07e2088c89980e90c82155c2d74a8b849e0b4c0dd83cd07e2088c8998641099a46ec0dc86e9132a293c31585cd1f8a3fa40b981711c39116604c806505a60f346e383f1083e088c074882f0c8e145c3208459197e06bc98e8557a3b61da222cc099105606ec032824f05a6517c1e68dc707e2107c1119133105e191c28b8641099a294c8dd81b92256021422c8149258218ac2ab8cdb0b6e1c0c56a8650947b0bd410e8a9693d70fac65349e9a426279433d48358d563d9a0cfc705033d20064f588988e2f190498b459782ce3d6a22cc643225218140028039013a51ec25e40658132191c647806508b220bc2cb80df0b2b149416e83cd0c8606ec0d785950b9a49dc8cd85ad0f621b94a4692a100ba3b64957459584ea1ffc2ca931c8b2f037c24ac9910a4a105416e83cd0c8606ec0d787170b9a16b48cd805d291a4a8495789cd23ee0a348688279025a56f4a6b856f092a165a38bc1af0c860b7413a85fd8ffe27222cbc1af082a0b741e684ed047e07bc10b836d06ba272213ad15d04ea4c7222cc0650132323c3238459105e0da606f836905ba0f34a46859182a2190c98b87ff24be0dbc1d6805b25ae1a0a1b4c0df05ba0da44b78991082a0f342c8902f0c86105416e83cd28ee20e411b86f90dfe07ac68e924e8b23190ca3b823f046e1be437f81eb224234742d743698bb60da222cc099105e191c22c80650132323c2c880df1322105416e83cd0c8606ec0a88517254247dc2cb85fd0df21bfc1b6829314164c5a2fed2a1291a105416e83cd23da424c06e89cd0b1a119c03f868322f218145ea862a8b2f4a84a468517197a36ac02e84af139a1bfc341917913d24c5a2c8c06501be0264647845910ca01944b786470376145c2c84417882e07ac89085b529ae308a22cc065191e0264323899108b2165c06f8a3d079a0b742fe92a1082a06ec8fb948d0e2e47b411f89cd042e1a0c8bc894c8e2f1e6437b836d052517f602c81af2366481c1b08799047d165e04c84590c8e0194647896f231a037c0dd85130b23523484644598c8e176c0328c8f01320b741b4914b08b22a2c0e244598376037a1b4d15d12de16c413ad1ff047e1b6459f41b185ba0f3423385a90cf64acc0cfc1b10eed019604c8415191e0b743238065033e45ec6998745147a4ea480091a910020db49ca81c4833f01943238099191e067c4178525082a0b741e691a3272e371c28c85cd24ee11046bf9251288e09d41b284670df212aa13acdc7272e190492a8275047e07ac24c8a1d0b5501960cf8099082a323c16e83cd0c8e451c2c88835147a01942e6870109da08fc0f68217042a0b8487e83690f3a1e4c1b6917906ba37d419743698c8e1162032c0650a264e5a032d1b706d24b3410a836f0b2e01921b4ca3d06d2085c895893b0b6217f43fc8edd06b90da651e8a4106de08fc11b929106d2488c3cc8f6d04ee2b9cac587168b230b748ce851705ba16449cb519d8a3646749cb51b782a64b328cec641262e4b3410a9290a28f067c04c8c8f0c8e451c4178865082a0b741e68517272e47d441587b58b9a14943209255047e08dc37f81eb04ee0ecc3da919d1276494c95191db0add4676292899529b215bc95185aaa28f02644179146a31b0b7400181ed09da551411b51478132105464782dd0c8e146c411918ca253190c8ea8604904719049e6823f29522cfa0cfc82324da067c04c8415191e0b7495c850d1a67190498b87ff1a6640048d44d3383da4ea4ad1870490cb0b7400181ed2251208e936819f2572323c04c86471046125c25191a3082a34cc41c48238c8e0264936819f2572323c41591a31322105416e83cd0c8234cc8db882303d646749a2886504ea14ac3ed4823a7fa190420a82dd079a2fb4894896b03da07bc11f88231a3a451c2d54d3385ba482c0e28149224e0014699520b85ba06ec9fe923b224a)) (q (ReplayFast.packedGroup 6 0x30c404a8c968683441c45c834116ba025462c43419a6a314c6808761048a0d0415544cd9a62025462a449ba542481405c8647099a209c17185171d3625bc7a184e1093618246c08ab5195513866b7809518dd119e6a084671931126e318840f230e24cc42a8b8e80a301940288b59053b2cac5b68631205246841dc8b2680a301440328827099a0a7424d8ca0853b01440328827099a191c14e851308f21e8c3ce87930f5213840638ed71daa072c34b840128ee46549d792491d8e053c2d485b31d9d13862338d40899b363c166840f1266215420690b907ca45c4a2c8c84859b366c6b7939118dd0a7632381cd00a2209c1668d5100a2209c69c80650c8e126c23380c71da2072c3ca87a510c651dc8ca8ef50b3616a477584ad09f20a7224dcc99186201c464b429d88ce18c420780c7124e3bc47649187220e140c2828485053a31444ba8d2888cf34c49398c54859b191c0e58051104e363c0329477232a0b34233878d0f4a4ebc7688fef1f46166c1518f671fd10b361668c850772366c318849b23410b368ca84010c82061416684e10a4a188c2248551149e01ec04087bf2756161c50b838703323f14a70886288cf51dc028882700ca191c6c78467077a0b34270855108161efc46e89010ca216dc2928623099913861f183e5191a30bc9f98c8a899b15a42b68f6d28260e1c11e44679b0a3214233849b87c60f9464a4467812a0ee4a2c91a111b618c4438948f1ab90b361de82cd196618c420791a112520f8c47e8c2f274a322a166c3bd07ca45c48d088dd0c622404069cc730ca101c6318898c80a3019432382e30a2e5464925864310761004a3b80d3093615d40c291950c52119c23c8a5311ee217c7d181a51c8601c40788051099a00e41668801094d0146526805111422814955449b80ca0b8c32383632aa20db47f485090bb5034e032924b0c8e546441d84010a2e0b8c24d80d288cf190c233859f0b5218149d787110eed126e31491950c8606149cb849b099a129c44c852525d21122266c59b092a490a24dc6430b3e16a430284958dd24eba069d4770c860194171864706c60db428485db257d01467688fef1d363f6c7d18a5300a201cc27f82a301a623c220bc9b7149910560fe803d007229321b6c387047d0d8ea5483628437093c10d4065813220bc03241df8c824c5c3ff8a8a833f44cc52740658132067c16989fd03be02640cf86470c824c5c3ff877510d6077c04c882b00ca067c1b6839d0ab63584327892721362c5c1f882d3083e2a9a1cec1510bf9077e1ce81df06da02640cf86470c3e149416983cd083e26440e280e9149e4ff425c829f24a2175c340927704222cfa1cec099033e077c323836d1056190429283cd1322071407486230c56293c8bf8e8929ae19ea0efc36d0132067c0ef861f030e1494169824f079a293c25c830595aa511452b41df8132067c03286470a2e0db40dd957f03be16dc3288929083e061c1e680e9060a1734415824f05a6517c0dd818707e20f3440c89c90292228c2cc8cdb23761c0c042841716f62d820efc51703be107c0c383cd01d20c16266867b1146155a0efc187079a03a4172882b03760fc440c87731d5e336c3a794b103be2d3c583830516850db604c819f05a627f40328099105620f20cfc099105e067a0d8d0a10361086684d8219162d0b861708b1686d31b6c2d542e1966e03345b64219966e3e4c5b64217969a561c58a41b19c16252a0cfc19f0362026432380df083e16541b4419f8362067c1708098833f06c410b8099033e105420f8f7505ba0f3432093cd12d620e410c86ff044e0db44f4419f8362085c04c864705ba107c11b823f03de1be416e83cd033d085e0d88099042e0b8616e838307de34ca13ad20116f9085e04c8415191e16447ba81b105ba191c32093cd12d620e410c8703234620d20cfcd1d0cf6468c0cf41b184ea037c04c82dd079a06c413a8647073a085c170871706db28f43bb42e1842a085c16e83cd07060fbc0f781ed05c243f41b689e107660cbc17991970389105e43284ec873b026416e83cd03620e0c13a8647046e08fc0f7839d0df2190498b87ff033e46dc1b7439d81320f3403286470a3643a4762836f236e0a4c5058a4a836309d406f81b086c7261c38141b1892a06c43238991013210547ba851705ba0f34320882b12d64f34006800f04320d8c0f78227082e09dc47c4363813220ac32082750c8e07144c88415191e0b741e68241073a1bfc1b187b50936490472c41b1892a323c04c82dd047e1be411b81eb03de09d40d88647038a126e323899101320f3420a922100ca190441584e10cf61fd424d93b5107913868c9819e8937536461141b1813210543238275038a026416e8c8f046e125423482e1047e126c1e681ef0df207ac91081ed0c8e145c13a8641036216bc4f2825309c2465a0d8c64108d20b741e68beb0361125632385170b22191c04c8c8f1322208c20a8f7505ba0f34320882b12d64c7400682190fea32f41138495073932f6007841505ba0f342768cbd03de535ca2391e89047105416e882290cb3db44064591991e026416e823f046e07bc87492910cf512561b1876884eb026416e83cd07e640bc13a83832492164213ac6470132190c8178c8f07e606bc13a81bb092a145c924908c84eb0b744328274a05f) (q (ReplayFast.packedGroup 6 0x520a465c2d5049e0fe41ec8185256e0a3c050821b07660b1406b8a2e900302e421744c18a8a0e3c26045b3823216ca27ec1bb162d12ee3eb8a2087bf0f7c5828b0915662be21efd0e506222d12166c051172507d61f68ac680a327f44c282cd00a226341fe81f509fa209c1ee86290ab601940c28d0d18ca35bc1f190e30772557431888d50b6e200454b91a1220e149428485e10bc617945278ce505ce232c12183b3132e052422482f922be12ec33c83de932f265c8ca44fd859a27f40fa855b00ca36146868c6521c62374480930f1add07d64c6898500a245ec0fa805109fa191c53bc9b3107528f61f38ab093fb13f41668d36931b191c27e81ca930b13f4a8c4917a28204b227ec91703760b344178d8100ca13f46b7863118ca4c143ca89fc922f0b3460882cd105e3604319891689fb2d8c27e8984922f0194632959d221117f65e0887d19c910ae1bc8c00859b01442fe82cd131a245c2158a3d14a607d48bd4a538772182452984cb1a4a29ac6cb4a5387722db45358b4e947b10ac48b80510bfa01944c68609147a27a40fac1af07ba18a41fe81870ffe1c5c4fc877305820b0c643917911be261c0fa4a3d80ca18248bd89e9989a31bc1bd911c931b0b343048917105626345ac80951a7e18c49b6892911fa44fc3948d4e931b20ac51e491788560b342fe864727f510ae03282cd0c8e0734415834186822e44215863126da24a444290a1190a155e53286f5164910ae5918c710e5e31b20fac1f504750d062ab8631131a27a45f142cd8c12014441389b30682019421583b900e24e441668a6b1a4d01c65c0807116d910ae032860918de32142158c4c868320bc5298b59012a0d0448b4a53905e28f2525c51d1199290e1bd8b4e940b3a2450284bc947b019462d497586f62eaa478c75b0e2d1dbe16c876f282d21962eb8a4c8bfb191c0e588650bfa20ac4788095068230b2478c0650bfa2f9a432cb170bfb191c0e586330c1225d43278927213646b44968953125223f403288f10bfa0254394898d26221e043ad87171056344a2fec06512ea23c431986090c9e249c8838a3d105618cc304864f124e426c8d68865189e17f40628c46947b1c5c3ad8a3d18dd23c641786090c66193c493910711e21c5c415875b147a31b44c68d98947b03146fa49758c8e072c3198975131a20ac5c04a3b841e08f250ac3f723c1111e22384a494130dec6024a0584ae0b1a500ccfd22c2310a478c927213623c24f4ca771909278e1bf822290471d8406c442d9526007a0eac5c7085a523a028c1d51956208c0ea8051105626f63058d849347268cadf494ba6fa2f02411c05103aa208c4a586470a2e278c4f481bb1ade26144de8a5113fb20ac5e149bd80ca26f24f4c05103aa208c4a586470a2e278c0dd806513d213f4632897914a22efa27ec4fd0f2a2d924f4cd6d16c631849be8bba93c7037c6058b11018e108476849bd9056319a4c2c82b16d1208e0ea83ed194e215c0668b6283ab208c4c289bd03aa025466383418c120d020eac9bd130a0194411805103aa2ce24dec98500ca30ea4c2c60900a2208c4a5898510ae26f493989e3037630b24f1c0511046252c4c289bd24e636d465d8be2937b26140328c850c12215c4de81bb17cd271e2e18c74937b2e443978c82930b01944ba8b8103ab26343198b17037607524bac065164d25c66639161187525ae3288929110a4cfc4988b08929720bc02841d5964e2e040ea8b0691f330ac8b08be491e346b469248a1ab0e344a44ccd9922c231b2437c9c71da120e641c84bc83f71f6409581fa90d71c943948be890cb1c943948c4e909b4a542d548479c8a059c7e3483d8cfa211a41cc7150765208e41580509003171c6aa4083939a020a2fac5ff0be917a602985e88b33166451d4325864a52823dac3d31e491e56318959c87df0fbc521472d8d562822344c5bb13790d6e1ad94d28cd301945c942b9849e0ae2315c3f71429088e16982228bfb18cc55e45f98e16278a2fac5f50d1117a63698aee8b6716f44264595890a47622c8c2d91309161e1fe89708adb121c2fc455b86f63432281c3e507ce2fca27ec0651641138630683bb1af51186ad1877680a301449254341931a458439685e909f902662e18bd080a30144655805108c213846b786311b0a182c1de8a0080a30264270846100a20d046198cb527222cba1a0c6090c62193c4938933220e21541a08503131a156a281cc3d192a0ee4a4040518132138423085031b3615b432885c300a22dac9c88c688adb24cc42a91708a07182431885030c9e0ef41dc89271266441c42a83412106313a2adce61185d155e6378d9b03aa2f2a281c3e50c1219a227cc3e528b1138669f8d3708c21384028c39d00a1138669c86312a06192c493910706820142266c09529710d06321931722f61d6c1a04461aa320f74321818700ca014498b839d22f64a841309205248e1184526449b822e3342233c3b923910d0605c8df4853b171ca47860910de21c447e892d23ad01461a0805100ca02e414e8b5316aa2c7c5968b470c1218c44c683e90c9e2d6c493882711722f245ab434180a2019424d80df28ee02e41a088271a72119c207892d10e203ac69b809518b50d0695092050172191c17185171d363e8c4b78f43099a13841a0886d124e03b40b4865089c3) (ReplayFast.packedGroup 6 0x6446a742a183ae191c33485bd104e0f6c304862f0c9624ac43f8645030e0e1c50b90130baa0a843ad831b01d2085c8c4919314990c6e304831a85430f6c30486690b7a18bc325892b10fe24b443886450802061c9d790190fca0a84074821729b2293478d8f4d010a37e2150c6090cd216f4317864b124e231488394771f4e064464e8cd51a4a0a848ee41d7904e0f6c3228401030e075c3ad8347049e03a43ba877322f20bcc5ea832f25561aec3e9868f05290d1e3048669063716f4317864b124e441c0c88d3d21ee32720ebc6690b7a209c304862f0c96249c8838d4f2852064664f8b5d1a7d04d603a81b106ce01444ec951907b221cc334813503220f644398c9f0c1219a42de862f0c9624ac43f8927220e34fc68280c70286075c16f81eb1a5a130438083750481064630485bd0c5e192c49388c5220e34fc64f90f70eb64ebc3f28d0519ae050c1a34135aa322f1ca8c8d5107b221cc30486690b7a18bc3258927220e34fc64f90f7018e1d6c0eb93af133604d40ad8d2c826b19a431786090b7a192c49391071a7e0f644398c9f21ee1d6c9d7899b018e075c68487a90f461d6c9d78669193e34fc3b28763018e0cd41ec85bd0c5e192c49490a10802061c5448cd70d120f0c6a2880f26ca1f0409a87c510ba24dc8888941245606448ca91fd1d950646a4692af23da4d9c1a781ef288e267a03ac82b06ce06ec1e6836700ea06c4323805110e6145c30486690b7a18bc325892b10fe24b443889290aa623f444289270c8a10040c883df0c1216f4317838d0c950646169824f030e024c99c86f514c206446fc8cfd04460dd49d9831b2a9e1c6407881db09910e365ef8be3125242849ef8ba482270f34089407586ce06ec0d8882f0aae01d45cc86090cd216f4317864b124e441c3aa40758cd21e641c785bd0c5e12cc304838d24d2148c290838b0c9624a444286f500ea331a089c1eb06fe499203ac6090b7a18bc325892911fa024c05b93110d42221499c81130dea12cc4968871124e441c4998b5d21ee031c57487630eca03bc03a867300ce21223ccc6090cd216f4317864b125222144939107267621f43aacb5d17bd16061e681eb06fe469a2abcbcb0cd218bc30485bd0c9624a444286f51b350d9e0d88647039620ac1b3882f0eaa182402883150b7a18bc32589292142191c28b855711f221ac4f645578c1216f4317864b12524284459892721362b1c9928393071222641368ab086cf20ac2ab83df06cd15fe3df809e86cf014441786090cd216f4317864b124e441c32385170f320d9c60c8c2b16ba2fd21b3c6090cd216f4317864b124e441c4028c1706ce2d745f943678966037c3178609147e2fc46e488c91a1249a421085810afe21bc75f8ef706ce05623ccc6090b7a18bc325892721364d445638e09264a0e2451f95a91969155e3cc882f0aae30b430486690b7a18bc3258929214230a49ef8bfc8aaf0b4c922882f0c1219a42de862f0c96249c84d8e09028a4c9405c91bb085e0214692855711411e6641786690c1216f4317864b124e441c84d8799182e2fcc5ae8c288f334d4470480c51965155e30485bd0c5e192c49490a111fa4f7cad48725071244fc5638bf6836306c45ac44fd826e16048ca80b91a1106c60d884fd105606ec54b85bd0c5e20bc304864d12524284442896b15ea155c59444fd83622a5c41586090b7a18bc326892921422c2c41786090b7a18bc326892921422b1c1c488bf10222e02138c3f505ae2a9a10bc109024e04840bb8137146d06c60d8821704e22d62260c3d310e61914200817702122aeca5487990f1a4e2c8a493ae84e3014413881bb0c122ddc2de862f0c9a249c84d84c107be2c32260c1f5162d09c613883df870a088a138c82b00a220bc922842107a60e140f5897323f245b43a792b320f64eba10bcb59036209c454b83df105606ec2de8609105e085c304862f0b7a193449490a109822c3c9ef8b18898316f43178609158e561c1c495a916a10f7e54b85bd0c5e0b4c1e6882f1056182432683df125109c602884c115fa2dda0d8c64709fa0bb40d889e3115e29a40c281c683632d6427e8a97105e06c404f87bf037620ac30485bd0c5e193449490a1163e2c5445d8b18813f0fec1e982ed030a0ecc128944706fe526c5408a9b013e017c8ba41b189fa2a5c41583d306fe20bc30485bd0c5e193449490a105da2c7c579938d036209c419587bf1702234c772880a83630dfc58386090b7a18bc326892907a606c45c04af3aa3e2bca58fc62f0c122b1c0fa8389167256a459a487d973656a45cb44fd8c12014458f887d16b210bc5bb80b90c5e16f432689272136382427e44c180a213045bb4afd8c1206ec57e4b1f90fa2d6430481bb00a22ddc57ecb1715f307d459b487d8c1201445bb862f0b7a1934494888509822bf443e8b3a898320ac304862f0b7a193449490a1110a130457c8b4514ca20bc5a044c1a6422c1a0c8c17d0a3e52640c881170981285612a8a1496230df4aae44c78c46068c263857095df16f46bd4ad585da0e040f583291946218255ecc79134e0ae2559c185115e2f1c5f94ab1ab5231c254bc05116ed2a2e0f58eb6945f52745834a21812a1ca43c2932b04d527f69c6898d84aa2616176838128fe26b49af493198b624c46a848cb919645e439f894d0d26)))) (q (q (ReplayFast.packedGroup 6 0x1894315838109c2161c7f8426987c60ee420288d702fa09a2347c4b706c919ce2df8d6284d3045417382688b0f0ffc3ea85868ce3191439a874709c2277c46f881524c1199e17589fe8c2b13c4279844d0c1312e400f45fd8bfa1cd43a38cf513ca1f3c4e845fd8c4a3fc49c98d570faa1dd40044269918222140c9818f06120c342f1826504be09a22f8c74713a5161e3e7852111be45d482c821d0cf906ae0d5909b11aa51622add2390c4a1dcc3ba881911be0d9429391f3103e205c2b883af0695155e91c83ff0c4a416494082c9075a0ec41098a2506ca149c8f988170ae2206c1a54521903241644cf44fd910a235ca2c44e18e6a1d1c4cf437387660afc1b944cb86fa433c00c44c78ce20dca20ac3dd0c52461420a44c1a17a394a25ac9e513a1093625a875d0e3a093438444bb8c6a4a6a22fc3c91a3d0dde1f2837705ce262423340978c2a1ca404b933f0cce44fa20bc99f10490e3ea10858686cf40d482e84891ce10d7eab0899d1cb50cc6370912b05910c1e25786db094d0a9e0c283d901d109c61e98a8a83d30d7c50941258c96330c493407183b604940388051083616f40f48d3706f655720f4cd010ab609c20edc82b00e236143238051011a01c409281db1a1a182c03a893310aa398469b41db83d206ec0388d8500e22f040ed864700a20234a988075125242847c287bf1f121c6444286bf02124ccc042937b21110a7604281090e321efc9bd41db83b601445c9807110560d9a138d55d1a01076e038841703b606ec0f4c0511726049403885bd182234344de958683b70494038805103b620ac1c741db942e35e42de862f1a1a34dc1f184e1178107563538306824b076c32281d5030a0fec038805103d2117c1ea82ed271a106c1388827268e24cc42a8d37053a522453487f104aa4aac3a986b70662049408f80b6853b32ac5e3829c84e30a9c0ea81db08be28cc6ba805103d2106c03a893310aa0f549c68071131a09c21b3c5bd06ce34da22fc07103d2014420d82a70b7a0d9a153c1e9054d10be3058d70882f014420d8d370b7a18bc6c28ce515da2752138cd8522e232aa0f4c1db037607520edd24b105601c4608882f00e207540f49347124e426c9a483ed1c1202e449490a103b5099e1c1827083b736146c08cab2b7e10bc63241d580e201440ed81d51782105c7018929110a117c843949d02120cd41c0826688bf20ac69b44179056106a0eac1db00e2014441581d5177a2e745d785bd1621075630681d51af1076ea8c953100e2014418a807512520e3c5e0833503b50e3ea98805100e2075418a438d826e1f948634367962233921a3c421225d0a9e0388d36853b13e463242679a1a12ec6b941db8796361422f8d0c83ab01d449488850bf906c64db81a281970b541fc83d9030e093c46540b7935a28da03ac62f1e6501c60d880750c120144038829d104e2e4c06580b714a627a205bc075036201c414e882700a22e4c06583dd268e24cc42a82a7016e0754206837d03b6132c4fe8c4283b727f45a141d59876132c59b40b7a68e24cc42a892911fa22cc493862f0c12320c6cb8b7d077212cc04a840b081a02dc0ea8393072a0e5c1be8267119a147c0ed42a789f231bc6418ab5164d032e9a3893310aa16f40658827054e0d1c201840d142e0b440fb4347a1725572153c2a72106344455a8b4e854f420c69240cb904e0d1c2de81a501960a9a1a3c3dd0683061407482f315790a9eaae8ab306fa3222065c335268e24cc42a892d12a6249c88388b90c5e18241f2801906820d1c2598af10ec24214065850108ba0f948d0838b0f020a9c34b820a868f2f1c6764341978e33ea18dc381148101c603a860900a20c6c18a862f0b7a19344948933214221548b083b9290213e46938cc700e20254265840d25fe36d41ba80b905b2197218dc31b036201d4201860900a2191cab88341062a18bc326893310aa0d9c1a3883a86cf32147308c4c868f0d1c304862f0c9a24a48508927220e1de43048971190a289c63787711ae23a2c395871f25b602e406a8df51a1226143668a010ece1f0446743478c1218bc326893310aa45c464243418c1231ec317864d124e426cab28be6863701d4201864710760a7430481e90b7a01d4317864d126621540d883d900a221cc18d90df00a2182403a81b103d20a7418d83d910e618242de862f0c9a249c84d956512662154495887f1252428447e910707b232cc66384b3100a3a2c3df8ab319122c041be801919720e5443d851d09fa42d4263431b8b7a18bc326893310aa0c6c8b890831a4d0c6e1f28019178e0a868b88cfc853b4af403a41e980a20c520ebc3d3271906c6abd807580ea0d9c02881d7083653b40f4882703624ebc3ad8d4f18b61ca44e241b18362191c1b3807503ae014420d94ed03d2209c28b8a451a9e316c328892d12a624a447e8609012a1ca42648785227e0a7421a86eb095234aa0f4c62f1261075e1b381bb105620bc03a8340832337a43bb86e30be104d6539878080eb191c02881b100ea04d44138367030e145ca8c8629054206449d7875b03d20d1a0c8c13503620d9c03a864700a2209c28b951905420c6c0eb862907b610040c393d120f6064412780e928624f4c3dc89928637001400180a7082d064630481b10cd218bc2de864b124e01d409a8827220e) (q (ReplayFast.packedGroup 6 0x221407c861f0c0a14742c48137232a545c08740f98b7a191c2ea8ff90b7a03e4641876118dd03e6317930517be268c3b0887c810f1f9440c80870c8e03e45c9907b27a218bc2de87510ca2249c883810b190631bc06388c90ec22b2c2824325896251ca085c5bd0c5e4c145ef89a317c503e632281870c8e0c3c29284b713ca1f646ac92770b3614647a18fc502ce390a043c7f701f2271c3288927125a22e4883887118de18c4063876115b20aa42838fcd0aa2021c19b95b481f30c943b08c7313461944484887c810f2f4c3fb8325138e1944493892d1172441c4388b9118de18c406388cb11922b6415485050a0e019c035808703a217b4ada91e311de210c08580f8864b0c9463985c314a22f42192c651134624a4442930b10fa2334097c3e90cd5036641581bb030e4ebc417841f08421d6c0c8812f16fa036459390af170106460c8871307dd04be9d787050eb651dc0978b93114251dc3228401030e187c11f8237252252a422087770ca61c4c251832513e122862de862f0c8e17542a88fa51f8e0cec4669309189904bea3b93af05d610042ba9249025e4ebc3228401030e0c3c4e484b9096e053c00f877703e252a411c47f799061fdc6cc8a5117c11fde6418bdf140629446c4412f847e08dc94886ff03e21f6c09789f109462552398cb7f160a4d845b840d996122c1406c8af48aa32f4c31785bd0aa2050c46693091142313a2a8c62f0b7a01d44938911246615445e2930918d115460638cc28643034c32381cd06421cc42a8883a8e631cc45ac47eb81721db2398c647039a34fc19082e3107618a41ea86450802061c0638731083616f497f8085149a4eac08f85d51fd23b4c28b95050a6218145ca8a7b0fd51cc632381cd1a7e031c1908645030e14244678651124e22e46828c5b1a9e0fa45e443218c8e07343988d3f06424434038432196b216f42ba83d50c8a10040c38647018e0c841768a33070217546e880710c4e2e543028a33030e0f5492392ff010a068c08f89b70a6201f43fb88631da50c862de8651125a21c419093ab010a52e2190c32100e119ae1228631018e48a433588bd0bc221ae4808aea8e63061c3228647039a209c04688cf0a120144334886b1a7e2d64190c0c7104e351c318864d125621fc496887128ee189c61c83d511922b6404281a311f20c841ba823f0e0234b2190c8f9021210040c38177026e465448c92ad06424ee49fb823b0cee1cc427a870125612466a1f8fc491f310040c387a90f3e1e9427993f7064a4ab411e486b987219140c393ab10d60c3c05187d9096e286a467c05107aa16dca81812920ea17d418744fb89f616e2466cbad1a4a2ea44118b889197031c7c78aea9193031c97f48bf960a2c24adf8af49177397c98548a19be6312240fc44d0896286a3a0cced0ec233ea27ccced09f233ca35dc62f15b914261c089f289f318c46f9439384a2463a150ce6b065d034e0698c8901a62cdc06982a10e820f5c20181870c8e30ec1dc8cb30c624c1c5cc862900e2191441382e309f232e487f8607129255748cf892906ea42e41c988b305da27cc9c686670d7617549fb92ab0c0a1b44298811f1e2913e620185091466106c85c842f8b7a5572150c0d3034a331c659930f125224cc4428553214221541508669085e2e644058ab3192510be8508e8b0f7e10bc38c88850c16421c81f8109010a4dea150ccc71d161efc21787190c16061c61d8971261632ac2068b990c4e0dd485c83d51466491c4f98fbf21fe32e49fb83150212065c28f881e81a70a8406984f89133190c1ee81871b8a0c3c91c8a4889f32d0c6768ab5104e33ea150c0d309f224cc42a82a089f3034c676930f19f911b6305860d174d034e069846d0e8255ec44c8b272afa13e244ccf470a12498a069c0d308da1d06abd855180e2061c3a68f39015a4ff43e787d508021ed41918327178e191454a94772979034e038846d2af615443a084f911ba240406986071b162ad44138da28e8331bc55a88271905034e20780d28aa30f5c3eb92cb27561d0438c8085230631bc55a8c8288db11b4abd855100ca0c541ea8b810c1601c403a880b270e24a45a78b730aa62b522a8d4f107ca2e045b6860b0c6201c42a8919f0f7e3d1caa8927724c521f6638930b179921be642930b17c511b6abd846d0cd20f948d28d9b156a01c48868db488db0f94323846d011a46941f2884914664eac0428d9b2186031c39d446d87ca100c0c3864700a2190c236860b22e2154446e87bf1202103c069886b8a4a504ca3393aa88db0f942368849990a366c6d383b90c62181c8d0446d80a230e44ee86430806061c323852528264eac83a80a313421a2c1879467096e1f443ec832f08da1fec98e481f95c213d240dc5c70ca1202e1bd862f07c60ef43058aee8f831ff43fb86850f811c16382867521dd1f4e30b95828f8b1c64a1d47c189e245dc22588fa83bb077446b47998eca39ba1d0c3a123951d9e33b924c8ecb42641b347639ce254a42408e668ebb00fc22a46738ce636a23aac0fb23bd0046a7c80111dfa05a470c4749a9522f52395d2590fbd1c7e001812c8e3b50cc48c47098e921f4c95546f5817226b48ca46bb87ae5182198c331227517f62928a4e8b0f2064aac88de8aaf1f5c2fe919507ae4ebc9f182c9151e14fc2ab832c89c3) (ReplayFast.packedGroup 6 0x49642ea94f5039a4aac54d8719032e017c9f19355047e07c63ad86eb0ca224b44a9877d16f906463ea87cf0cfa237ca0b412b9872073208dc421023606441e580430aea0bec04683fd030e0e14166920f134e04ac0f8833303f610cc19487d1035a237c3dc93ae859b191c0c880430aea1754a7a83850447211c7a241ad875a0bc446f82c6832306bc08dd195070a0bec04682d70376088c1e580430aea0ff40c38647023649649df8051035a02bc3f8819110561d44a3985ff059a4ebc164853f0dce452419642cd90322ccc46f411b85ae046c1078819059106b6021857529ea191c2ea82fb011a0e1416b81bb044618bc92c93bf015e20ac5e9864d1252221485093550359084e1fe81870fe219f4196409984261be411f4051875a22da021c043105e0142021c2cd1726014402184a10131141e321859921b21b94a6444e38a4a061c30f8a4f096e207a250c2fb011a06bc16b83851c860c4c0b38f42835b1cc445f8b272b7e15745ba409980a20f2c17d808d0c8e02640d6861f0a4a0ff47438187149e12e43b6812b062e113488592f10fb21f4446f93ae8133014402185510cd20bec04683fd1d0e05241e581bb0c86107c21080990b7252a438186af0d5618b4a5984f081330bec04680991fd20ff474381870b364ebc2dc84a10dfe1e1c46f84f105e24f4c2f5831984aa1db2021c0510cd20bec04686470086035406b8519063210762e69075062e160218cc64705f6023428c847901aa0f2c0dd8643097e02641c282d725ee0c64283849f093216b429689a703e2107218cc4a30a0d06b629283fd1d0e05240a78643030e173418c9277062e35643f887d1065e1b7c97c404380a215441e581bb0c8619a417d808d07fa061c20f84210b3a010c187831709721db2021c64705f6023428c83fd0c86061c5e980990ca224a444290a10bda127ca5486ff09c606b49aa876d117e07c402181090d7e064c1e28b2889c7138c27284d3149e4e4c4e145ed85f602342dcc3fd030e090411f938503e21db412a931527a61dcc4e0459d8c8e146417d808d07fa3a1c02883cb030e128c2cd93af0ee608fc9c282bf27a627022c0c123003d15fe79d8fa702ce38e2283c0d701aa0ff40c38506883b39147eb8f77005210722a8c82b00a102667a389c718e64c1c04c4507847e090415e81f114e9116691f820c86ff018419b41ad84aa463a028c2fb011a191c20d8051035a073218bc525245906b61fe89dd1872269c541876c813f3c0c715408d835a023406980870b7a027c1f693012691027e417809f062e0dfc038938724890dfe30580751252428461495bf17cd0c5e04f80710c8e0c5c9c381c4862f20ac2de831710564eac0428b191192306204fc82f00e20f2c22c860b00ea24a42a990a10a0e1544176837f11a62f9c5c193fd013e04243df8547183915462ba86470baa05643058075124e244460e85bd0c5e4a0c86385b908425712283d5bf185111664158c2c8473191ca7a85d51e8906b65c981ad04710fbe6428db5212e366a0d6c08d01a6021c41781ac863341d418c9276835b01940288647038a264432083f507da18cc1e581ad0a4a0c3c9d58129096e4fdc26b946727a644643ec85b713ca0cbc328867b0dc2249c9b18458835b20ac0d6860b10ae29fc5b641ad80ca0fb431983ef035a426c49389491b4a363484b8c76862f2c645f488bb170908e604680d3010e20bc922806504722f9a189c4211f8908e632083f51056061403280510796141c29293ab02520c3ca3384b7172a1f643e889e5065e0c4c18b84210cf61b5c37182388a0f542c616850713463052283c823185113e67ba884c87df03340618b6e87d3182c3038da4853b16f414e40d381a6322214ec29d2649034e04380d301190a7688f8aea81a720bc038924510562fcc6628cc70c665674305864f1876249c4948669270e4ff484d8553197204240a285470afe324a046d24b010f021c64480d307de021c0ed864710560fa404681bb09f2141c3058075125222148508b9926661afc7c4829d1f09141e4158cc689f32cdc323808d0b7a18bc663860b09f201d4ac8930912522b0c61a44f9972e268c5c343ef905e034a1f4c1bb00ca2e6459b8c3b260e32ca069c08701a6327a192c6810b39042e3dd82f8810f021c5a183e9010e034c1f785070b0219a44158551125242844428cfd0cd216f4038862f0c16191c5d28ced0e824ccc7c484f90216021438c83248aa301d4701860b174d0fa604380d307d22c7459d882b168a20bc5a0879516790fa62a880872a3220ac2c083e88ae302142208a2287d3310c1f48571174e208c5cf45818aa24e6a2b8d30719d915460dd8507810e034c66b43ef8376335a1f4cceb174629446204337948a48dc9d7432188ba41a489b875b0bda19b49d742a197be2f2c5c8882317c509463b089c4821f17fc087419183e654ca089ce5f10dd021e190882f083e108404381bb07961914200818700e20cdc17692fb0cce044c2c08191288e09449d7899f0ffa1f64150942b24ea1bea19bd4771ffd043e30f8ab90ae1042e07c890515d503e6063850481b32c2457a8aff10462c12043c0711056036420f8421010e20bc5938b7d16da208c5c04087903220bc3f28645105606ec1e58401030e021c176850907de2e545c9862f0b7a194449389291222))) (q (ReplayFast.packedGroup 6 0x163e1f583e71a0903e631880f88b0f187c30a434187b20d022c0c61128911596a7a871c8aaf16dc3b244b58cf212d22a8c68110791386a8d8c80811b0bec046410b820a042a1c9c0a50725128616185b48867136c2b244258c463d4a211c3ad0f7107560c48ca8806300c40ea43e988be1c640428efa87970f2c5c043d7816a28421e5d3071b350d7e74e8ff685f30be45124333884a532a196cced208e362a195cbfb17ee1e545ff43299496117a15ac2b528a90c9e84d8cc71f26366a178d1651bc90bbe7a18fe90af63f6a16dcf5f20c615ec8294017878e005a166c60317290b066a7959d1aa10ad684e802a852b0bb49af4239818a329a111cc17185a2f9c3ca8c28842701646d841f1831628520d6c2d914bd04a632289e68087010c32381cb02520bec1ef808c825306b44178128835b191c02181ca825304a40384027804e079a094c1f10c8e010c0e2812927560bec04681cb1322084c5c985bd05f602340f886470086072c4c881c5275604a41e583f1083e108410980a31872088c0d685190bb2404c793816d1cdd088e00f91f1241e19740ac41ad842208fc04c86ff035a28943e890f28427187c2928641149e519c25b87d90fa2279446f867a83f7110c25541f18086191c95a82fb011a191c4c880430396107c1e5882b038a30e4111821329ea542c31989c72a363d1c2db8c73018a07ec45182952b3a08e43199187294e07c214ac3e913d6349211cc16902e60d1a0fdcc390c4e20ac1e583ff150608e410881fb151e26dca25867a84730b243b98819045e14ac46f811b26e908be32085af0b56293c09b845b09624cda111c3ff05da1974923820f0c560c6c12a800b2895084e10980430c8e072c20f804302b2191c2ea8fc7052a08e2109c6470086072c20f822f0426228c111429582ce3912109c22f0c82191c02181c51872072c20f882b07960bec04683ff15060a5417d808d05921dcc40c8641252208fc11b86ff023614ac25a85ab064e1264109422f8c82191c02181c50c4e072c20f899105f602342ed822f056a084416190fb2322163c52742b5856a1bfc9ba42b587960ffc0d687f107662794130867a845f19043238043038a30e40e5841f10560f2c17d808d07fe2a0c1178295842207ec4db8a8f28964642117c6470086072c20f82fb011a0b243b986470bb608fc11b86ff0946046c25a832704273f14721816d1e2507ee15f821114e107de274829483e3181c68c41b78e4a44fa0c8d56106be267438d89988257093c84f87330b21041e2f98efa8087010c03841019eb6160c824404382020bec04682d9020e040417d808d008615d4323882f039a30e49d5812b134e4bb4907410782020bec04683fd0c8e07dc06a80d7020e0b6c15881910399041e17d808d03ee03540f8898505f602340fb83fd01ae03540f88c390c8e06ec53882bd0202061c1ea8a8f0fe21dc44d381af136e041c297851d139e06dc021857529ea1754211877903f60dd44138b03066e1f9440186c12952084c3d584eb0d223d6c7d6904920ba39bc819859522d5084e2ba94f50c8e1754317850d09be1944ab089271266244442a85890426317c3d08d068427050c67f41fb98722a3c4db83d5153643b433e86f7047d07de0f882fb011a040416c82fb011a010c2ba8101025746545418c390c4e0f541fe8187036626b4028812b0ee20b2402f89b7003e068c0818605013a1eac803822d065104ae5418c390c4e0f543c982c900be26dc095801e83e34e6c0804191987229c2095c1a30206432208dc6f90dfe0cba080c0710c8e010c2ba82fb011a0ff40c3811b10760f5c0c8810101aa035c158812b14e90406323883b07ae0ff40e68101045208bc11a81f10fae48e42c3941325020eb468d41f18c8e07348ca837f0c8a18941eb83fd030e1754a7a81f107660acc9d781f71fe2439c10941f78c4a0c8c0fb86d0820313848ca93bf24b20f5c08087d72472161c9d68a9b075a5012080d19509c219141fe86470baa53d40fd810103e107ee8ca837f0c8a18941eb83fd030e1fc415a83b305664ebc0fd8ff106563a7c1188213a3de18141a584d11e1107ee31286d10cfa52a40fb8327047907de52684d709a63c220f8c625075a0bc417782cf096e1dd42f888de8323191c08d82fb011a06440f881af241e073461c89a683e30bec04686470236010c2ba819101ae035441d84e10c8a18941eb83fd030e1754a7a81af039a30e40fb89cf136e28dc5478a75020e0b0428e852f275e200c3f294a903e20cb47f841f18aea53d432385d522ae0b320c8c2fb011a191c08d883b09c218941eb80430aea0ff40c3919500a249649df87f103223fc43a381f10b0e155a0f8c647023620ec31282fb011a061c1fe83d7008615d4270919500a21fc40c88ff10e3207ec2ea94f504260ccc0cb91630dda4d5402f93e303e208ea199c6251fe22934196c4e51fd1084e323811b039907ee17d808d0c8e046c41d84e10c8a0f5c021857507fa061c0fd919501aa035c0e689b7187207dc4e78a9b146e2a3c53a87d722ae1f543e78213020e0b042ea94f5146a52a428e87e5059b4cb469286510c5e42c449341fb835e010c2ba82fb011a191c08d883b09c20f5c1fe818700a21fc40c8832d2826010c2ba82fb011a191c08d883b09c20ff402883d7030e1fc40c8832d277e) (q (ReplayFast.packedGroup 6 0x46c23584aa8227061c3ff8717041e044c4fc877304760bd408d422f82a245ec05c8c6a8447021405480a30fd603aa094c3bf0ca224b44a98929118210040c3815122f61ffc38b8373251202e43ad82e506ea4bfc3c082650615044e1ff87ff06e61c5a069c2fb011a08bc1e185e7016e034c11c860b005e191c133812914ee044c68b8a6b1b15044e038826705f60f0c2f3823906fa191430581850c8e149418784b9022616dc2e692f1232a035c11187bf101e3c5c4bd886b1a21099e17d83c30bce08e40c28267197245c446e8901261e362a133c37d0c8a0f0c0388525073a0c3c0ed84b90812044c46e85b729ed08e6322860b00e2189c0c2802f1a8a14941ce830f16b234fc50b84b9261e138c494892b214221fc40787bf24ee442c2b48d2d021216dc7fd40d3816e08bc2f383c30c16023417d802f083601d44938929125a24ac499910712224284438895310fe2154408880f0e321efc069837d0819034e0178071083616f432286471a8a034c09487e51a7e08e410b8121024e285c4d38ae2847300bc20d862f0c4e061432393fd021e316c30282c10a3a2aac2c2845d1a59034e0178c9f16b2106c2de862f0c8a01c431381850c8e34fc0698d2d088207d46a789251556065c087422f805e191c6a883b706fa08bc616823904ce331c0948a770fca349c6cd806507c6548c31888d511ba441c48088491026468432881370bc216dc4cb4267805e35441db837d07ca102446e8901045e30b411c8065190a366c424840f073a178c2f283771a4d08e60178d51085e36b2117c02f1aa20df41db86470c661d7c51e93351b5a349c46a8a77064d088e29284e31451044e0c38641061e138cac581132231076e1f29500822704243df842681a7031c19040b7805e492a046d519005f023405b882b07be044c0dd808d005e02dc03283150c5e0f34169846d0c9e24a40698cfc8227010c415802f016e019418a85bd0ca224a485089272136076c046824f05a633f43058113272a1c64408838926922ff2089c2d3079a034e1888ba4816f20ac0898043005e20bc11181bb016e034c621879526fa2e7a089c82b005e08e41178043105e044c6214239805e20bc0218cfa845f010c67e4113854a0caa069c04319d62e8c9838c40816f010c5d38c45260e33ba017c82b005d026e2de8651124e244431783790286177c04d402f805e076c0dd808d0c8a061c17d83f501a60f34334824f01d214f42de865112524284089860b0786179c407881117a21efc38c8aa50156029405b810b122e519a05bc2f3016d044e0dd83ee81a7076c069882f02260c5411785c717be174c3188bca845f2f8c1e58c84822718bc29e8bdf022656745c841138b7a044a069c82b005e088c0698668844720bc5938b8116fa1e545b6402f905600bc334853d011a076c12782d3079a088c117860b078601d449490a110221c649ca85c1053a2f2a117c02f0cd230b42de853d0c5e02340ed83f517c64ff405681091b2a4dbc06c8d26844719a42de853d162e05045c0860b2b0e09bc5838801169d00be4178239005e088c305808d0c660a9432789272136099a017c505062a0fac9228c2d0c6608bc69388c71d2a04fc3f28895005e19ec42885e10692366a117c1db0c4e06143ff8d9b018a16e42db85c3045e14946d345b98c66023432885eb124d141611c808d0c5e16f4328892721361414ace8be704cf3a541338c4c8a0b16f432889272136141461642d785ae0e0c1078fc50cbe3f1a282c62f011a3a541338d2687d708e458b8633170256745934239a48a20bc5be85b9062a30a4320818503b620bc31985ed0c16179c3278d971b46249c0628239061e441c1f584b10a0a23c469245ed905e36d22dcc5bd0ca220bc614862f011a249c2dc85eba136099a2e9d59d0b8e2e422e0cc2d06222e0a150d429041e007206cc24f079a2a946e39134811b20ac0ed882f011a021c0dd85c101b219a418a85c705422e622e3c5e726422214446892912fa206c2e389210cae271c66f8c5c8b8f368c66f8d6681b3023404380d90b82179c30581db037620bc29e8075124e24b4883887112a619140c38bdf17322f445e5861f024a07d42208bb68b8302340dd808717c6183499088851252103c6cd43ef8a7a2f8a0fac761297203e43c0808509621c64a28860481b32e04046882f010e034c33481bb16fa07d406c8af683eb4c844468b2712fa56fa069c53d03762c1a046c1f501a6023467e860b1686215c5fe40bf80ce02fc6f641f587de019418a862f03b620bc32385c70c160f0c34485eb03ea01d405685d3124e441c70387190b8230745f98edd182e51cc3b08ac88b83182c2e0829d196517ae0328315162e182c57c45c780ca0c542de8b810ca2249c84d8c2d1bae331a1f7c82f07de174c2f585c70f2a0a9460b45eb905e16262c48b168ba7182c5be8cc518520fb411c8d9687df20bc61683ef198d171e5f385c1187507d6305853d03e916e6493909b028a34920d4c55f0ba5049603785c71195026e0a185bd0c5e192c0928927125602f404d40f3818a03ac07981a88b132cdc5be8b27212e2db21a4c0c527b1026e462891110fe0d242c4858b02f2148c035809a8b6b0b54875459d8e8e1cd44f2449b8936045408c8bb0824b18bc09241f5970607d45cc45958e1e3aaa2c8c8190b5d) (ReplayFast.packedGroup 6 0xe7ca2d43db87b61cdc65b40b7816e0cba1d8c3b10a85155e69f8761193d07562928155247644940ea856b0cee1152194c617100a05f446a832911ad075e0f5951d03ad154e292852d0265151e97291951f06018448e93ae8a830f9c88d429587020a5229ec12503760c320b8c67524d5027e29e809f02e605c470b453d9c4e3d3c0b78efe857720ec9d7818707f60f74069841504c246540a682bb056645e41d988df100e261c51d42bba32a20ec1ee93af0ee61dd40c383fb1f0e0ecc12a82bf135a08ec4c388df016e17547f493550152145a130c41507ba4ebc0c383fb04c20aec161917911be261c11d451d87f245ec9248cb08a0b085c1be834909f7034c172402f805e4f82277c02f0ce5126e0178a0e88db00bc4fa446b805e307a217c02f27ad10ae0178d82884f00bc5f7440f805e36ca204c02f17b90fd60178d7c87df00bc2e443eb805e32421efc02f19910f360178d0a879700bc68143bf805e348a1dac02f1a290e960178d42874300bc6cf4397805e36821cac02f181d0e260178bf886ef00bc6a64373805e338a1b3c02f19e10d960178cd2869300bc67b4333805e33e2196c02f18950cae0178c7e864f00bc5d94321805e2e82188c02f179d0c360178bda861700bc68742f5805e34ea172c02f16f10b560178cae858300bc64d428f805e3302145c02f1b5d0a160178c1283db00bc6c940c9805e309a058c02f1ac5026ea8687a6807750a401d82d111fe0b4c107809b057202c406a89ad10320e8204dc1ed013502c601d942905a223fc16983d9079a070a04dc2d5052101c639f94aa807700ec1fb83d9049e06148bc82d128520ae446f834123e207bc97786ab26cd00ee12e82b9285201c41e683d305160a14168820f047608dc147803b06ea0ed404280b1013637ac4ed409ba7b6026a058c085017202c439d8b0881630ed43ad8bdf217e2f0201dcbb5107647dc01b803b074a3a2410780b1066a18f43b988df133e032430c93ea8193126c3e3875905823c347988e231e163cd435086d3050d02c68fb803700761bfc064851501620b9408a8f211a590b966678b3b19aa13dc666428fa85201c414282d1041e1e3411d40b199b226bc697409b9d2e026a038c2b900ee0b4412782e500e20a3c01c80b080e31cfc6e3807085cb0b44a1482b9041e093c88a940f23ee1a0c0f682d5922a1aac11d42d3849e528c86e42c182621f1c3ac8f22854b16b46ea85ae853b46c4793426f8ff651ba133c44120ea30dc892425fa29e3842128c39f2519090e1f3840b11aa235c84d90a128aa0cb46cd423980f602ca117c02f18ae300c6a6421d903a1ffca01421b8f32155caa68366842f00bc6a5420b805e30fa101cde708cd074e3208590825f0f644e681e3051904a66318c2c824b00bc6124113876e0cca088c02f1a4103e6307958281a700bc10140b786ca4982046c37d2849021e06a8a8280eb41d4a5d927680ab0fdc1ec8185049e45e49fe80ad05a62a9406c914d043a01542a0914101ee0e0c40c928880e3093c1fb91790d260b5412783f722f216d410e821b129a0a3a032c85d04e5010e44283c12aea074c088402f8086044c0468065016e021c01780f90c160ef4038841b136633b45358cca80e301c407c860b0226023403280b7010e1dc43228b03101601d4665893313fe1ff442a8685081a4e4c1ba80d313bd03e60468065104e33f2069c6fd05b2083c11f408d80860232051c3d303d64dbc76c94b081372d146739457174d0236094808d00ca33ec017809b00e229f420a83dd02260194323812f01a62ff467686310146106c44c8cf30c0e252488e8927142e441c07c40a380ca33b4318864507ba00bc62193470b7a249c494892d12665574488855310e2254c42a8a1728b204940518395072e205c67987bf0c0e12ec2a394b702c613ec8c3412f80ca2d0a094c02f13b1044e017806519ad03e60a8822f0226176a069c1a5016d026e0328087016d01960178647039a00bc069806500e2026c1be80b7113210bc20d40bf896e2792032c09b06fa0edc03880d307ba061431282fb005e019405b8401017e55742db85c329ea271c20688d511ae236c6399107118221c4318911d045e088c2f185e51a2e0e1c52682e707c60424a66830910ee1efc121825f2556067c2688ea8817f2dcc5b68607223901961be864700ca1594aae409b80e2034c41383dd030a0bec0178b591a9e02fc05b8645113234fca76841b0d761944493892d1256441c488887112a621fc07c8c9f0146341450b8143042e29342ad8085275e4bfc3f2809b09fe162a051cdc515c6028c06a80d710c902fe0178b5900e2034c4138d4f0472316c1df82fb0c8e540c6a28651023224a4496892b1182254c43f81cb017e327c0948d05142e0b9c215830d02861efc6a492ab0b3a1922094c645005e01c406988271a9e1944496895307ba049495587bf0b6604a46a441258e321d1c39a87810eb6277a05fc02f01a62d644138d4f0472316ca818651125a35144a989271172181c05f8d3f018e1d841288125055204bc3c18723041508e6017807101a6191c3348f390f7e08e42d98d4483eb15842a78a7b255503e6310864729721d840fa808501f2110452684b109dd028e04280a30dea03aa11cc8270e9a3ce405693fd28e61f342b38561096e12e496883650bae))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec6a2410f905e073409580430a1a20bc3228b0327a21de41b7880909f6488c1c3814f0a0a0c54043810f0006111455692590bfe28a4156410f8256010c286882f0c8a2c0c9e8877906de202427d9223070e053c3b885050662465408782130f4a4202087c12b008620bc3bc836f101214140a7864509f60e1c58193d12446021c19891950c4e007c08180fb22ce043c2ea82568663021c18a80d7035e269c15684410a5228a2156c5d50936403c812857b1ea1095e28687010821053e3228a45160505260a18110825720b4095882f09f60e1a095c14f029202e41fe818704ae06fc50b812b106606f42e982ad12ea2ed2156c06f055a354462d80912706422c4dc42ad86f6430c3a18c4c84af0b9406981b982220de41a4414f829e0b647e2414f8f46143c16c882f05ca034c23c81cd12ba08fc120912b09810526417814907fa061c16c814f0a0a285c2e9812b0371053e0a7882d05c9053e0a482d907fa061c0a783870256034c0dcc63f0a1e06f40dc93bf24b202bc9cb414f85b2053c2878fc4829f052416c876f030e19143b8919514be2c0c16481cd0746095c9e8853f1f8a189c4dd84d30345052616c83fd1d0e05240a7864308f20cc421b82ad037a06ec0438505003e3f143d1879d16064e4c4f2844f1ca50ab61fe8e87026e20b43bc81a505ca0dbc27d81cd0a7a04441a4806f06f20ab221bc3fd1d0e04dc3bc81a506ea10dc1c381bf05ca0dbc29e834900de0ab221bc3fd1d0e053c23c833109f610dc116878d059110de28786630b151046256858b00850fa63d7803087af061c302807f03710f26254880d008506460c88042873720241aec77906dd0c7e21b804283630f540d841958c3e185c1e488852142117c0ca8f890bfe1f1218bd40f28990b2e0c3863d0b960c3c0a4814f062e182215fc381150d092e226868a83070c5441b841a81631ca43c04043849602c441688291ace35a45af80431aaa1cbc0c1424b9812356c31c8b5f018a092c69682bf29ce35a215fc8290161092e41880b080870d746b38b5f0162356c41488311ad234b440283bd057e3294063876122e225e41f2890b2146235446b88db18ba2f6438c88b910e2254c0de87bf05560aa407580ed210a2edc1cd824b010a019c364846724ae04244a3937b0086337215fcb5f06ba359c05888311a5a20a46b48665030e186c33181bd176e185c9be94b518ba337412792fb1a0e56dc1f185ef159e55ac6e588d707d2357a017c02f0b860c8212ac7131e9508a69cb82e4844b1154ad58452830706f45db40b383060d54059864100be51dc27c810302a902ce0c184070c8208b41ff8229044a02cc0c381af04aa0b2c25684af0b52209415f8773212a0c7c4e0844307ae4e5c06981bd01690f5e07882e5164e06f41eb42cb845a060c26b8411080e02cc12a81af04520bec236882d09c20b2c15f92011acd0b2e1ff8819059513860c3864107fe209415f92ad290d135e23c912b0b1510461148fe8863f12d418f93d284ab060c0598149035e061c203805f04520ffc11695c308221ad410d84af09ae4ab412a801f006e4e5c5af44d787fe570c20886b5095e086c35987190ade3fa42708829037a2d7c9cb80851ad2223c5db4411830e0ffc320826f13ca0cbc5168789096a1ecc2a88ad68167101c1aa805f03060e14116923b224a055408183ff2862062400a81cb0c82070c8be898f0c0a021405984d7043612bc5af8d071ab6435c6044407883e0d541c34183a22608b4256818306aa04dc0588159105208a40ff9477037a06fc68383751ad22d7c5db8d2d077a2a841f18407068a317446b8abf19b90d7641680b085d30ffc8544183845a162a09ec9350d7210442b184b708a9043609e82e9021a148c0c14313883e0c4a0ebc7bf0212075a094c05d246d004e1ae849b10621f1c009812919fa0ef41218b428027126c0de8ba50262004a1aec82d0935004e67987c7293a22344be888511ae220c84d8117077633f467d917114ca248429d948119123394621871919960b441fb82b9041e4ea43108ac52aca2ff406a80d700260d72310d26f134e33b40949455168515de30981b70aee55a2142c2d5084e031c14246159d9a06bc79e460d86564e8c1fa460781a60d221b7c36f081d0bd604083b285830bd406382c086df209c14542d58186031416a405980b2486a0efc15103be45ea1aec9ad195a007a15ec1cd0842061c8de841f08320dbc9d782bd244a181a15ec2bd06b90dbe161881906dd182e0698a6106c9181e1f88819058d180e8b0832a87870f0c408861307e9131e1fb84c6871f0ff41ec8c79071e25322f9c2df217917c61c385da8bd717ac4e545ed8d9e1a7a2f5c68d007e429a2f3c23d04820abc8fe45e5847609041ab91fe8bc731944a58d848bbf1bdc6d545db8eb204c44728ad11e3d174e5218b58874b0dec1be83de86ef0d941bb83a518360f2a17fc3d905fd07760ee83728b93176c27090248b8f25bc9cb45c3822e0d9a193c74712ed04761b28327074a04741bb45c18776119e7349580848b48e43e68a3883bb0f9412281dd08cd16f69b0888d12fa0f249018d368b733d3472a8169202516ce3a585b28b6b4a7c175878b0dc223ec27945b3888648c22cec9e5114916464cf836a8b171d8ca94848d0906412a2c2c9fb2021105e1fd84168a87) (ReplayFast.packedGroup 6 0x3cdc0d481691eed009671781a91eee05bc0b98f051ede00940268028804b38bc0d98f7300da3dc40128f7903523ddc2ba85791f021b6414b8f7f2532239c4ad831702b2200c3d687cb05f61cac0dd94dc809b06cc7b980251ef208b47b586d51c5e01340d48f7700da3dc4244846311de23cc880913d25320fbc7bf853306462fb2014c1a91eee38bc0d98f73004a3de41168f6b0daa01340368f71005212246e980b31d1e05542618f7b0d560ab418e91630aea118c47b885f1b810c760d98f73004a3de41168f6b0daa38bc02681a91eee01b47b88489066a0c5c1ac84631f0223bc4799101227a247c94c83ef0fde3dfc29987ad25750ab671786d501f601340728ec1035e03dc8928575066a45a423141559ba638bc0598e8f01f60d440aa82ad035e0c721a8c1b31ee600947bc822d1ed61b54717804d00da3dc401481a91eee122419a831706b2118c7c088ef11e6440448f92c50bd90ab60d48f771c5e01b47b884890366129c2918b66836706a47bb8e2f00da3dc424480251ef2126407840b381f600dc4ca801f00f24ab41a888ec80db00947bc8e2f03523ddc03680251ef2127c078406d89064bf47b94025836602cc0368355127e2514070802505590d560d980b31c5e06a47bb848d00da1bc434b8f7b09ba03c2059ce2f03523ddc24686eb0d8e1b247b98f6b092202cc12040259c5e06a47bb848d0882009401184db1e090ab61b881b300da38bc0d48f77091a0ab47b584411c5e06a47bb816f02e63c147b780fb22e602cc28584fa855b38bc0d48f77091a1104025816f22de09cc6e08f0505320cd407d875522e6065c069850b0b8d06ce03684bf1c5e06a47bb848d1ee211cc014869b236a43d42f6406d9c5e06a47bb848d0dd601b47b884ab0052018423991b50ada10f44a0893f1efe3c1488080e10b4e14cc0d98f6b009609cc1568335224a49d40d78e8f063b039476041b39c5e06a47bb81b300c2374c1aa91e70646458c7ba92510c860ff493f81310b3e0c740cd84e088e71bac0d48e2f1eee123425586c508ee3e02036ce2f03523ddc036847502de3c12036ce2f03523ddc7bf869900da06ce0b98f6e80db01b47b980611c5e06a47bb848d092202cc7b5804b0d921bc449f894301c244f4139816f066a3c1401f9163224a15d41f78533035e46c493a9397037a0b92036ce2f03523ddc2468dd3009a1b1c0b781731e0a3dbc378893f128a03848e1837108e601b42318f810aea0c5c451853f277e05647608f6b0366013c8b78f7d018e42b46e082210046136e93a8e8e88df0fbc48d8438862f06a47bb85790af60c5c7c044078c760c3a18bc3591e6d06a632681a91f02136c33180d3047609042768357070d06a63268f79035203c4717849d1ee2125c7b9804d00521b1c18b8dc110b6216488091c30b4e41f42314317835203c4717849d1ee200a43268f790d36125c7b98317097e56c42f643178cc638bc069864d08de3b040728e8f062e3c140b681611ede3cdc203823a88f31a6c36391011282238423c4317832e0c5a237c1a901e238bc3268f79093a3dc424b8f73009a1b1c2378f370b06118c47a89452b4911be32682410cc606bc23744db81e2198417241a98c9a3de471784851ee619443268f791c5e03c42458f71090a3dcc6e9862f099e136c2c981611e0a19840d4462f8c9a3de4717848b1ee24a2c317457383b20d0c2b9465191d23cda326ce2f01e2128c326806f05c9193e00192b08c9b1984078462f82c23c121a8c3512559161644f85852016160c81345858af616120c1c62f0305192e5ba855d161119269ca81c28c8f176420846338b2e3512317c62f1d7641da318c6191d2515ae31d856b127518be2bd85791ed111e623c86ee8c1711e4379443988f210e22f6c47923890fbe23c83ee88c711e4231406d88f24792021c06d0085122624480428917122c0214487890e010a034c069008516fe2df8042890b121402144838906010a240c481008511fe23f804288fb11f4021447b88f6010a246c48d008503ce31c80f289430b442504257a272095a2c8d4570c15141e1fd859081b30fc406c44238a0e2b4a028c3a700a106de30981b6875f0ebc211404f809e17b22a3c4990a8d01c616f8070896b1a1c25a426f8c8209ba316c82909f5189612890cc89970edc26541e1839e0782250c3ff094118860018a6c80a33e1c028426986f609a2304c07f14091716357875c8b87003c38f456b8c3218ec2a48525214e1b942b5913b000604f22dcc37d1bdd16a69298525243916964b291708b2f1714021458b9a9e162c6da83bd147a18e46cb458b90520a2a2a8cac10af615e47a445299dc203947534183a0b6415c7ac85b10afa060a291c50b05c913e67a08ac10afa3f9a270c8390c09135e332841080df01bc02144c1a0d2010a256d3d5070d12a63de87f9237217ec25c90ca88db011c06742758f5609d222fc59f0b4a0d2a144c4370b71027e04f845e82c70a243a9409f82c6027a170cedd05c1119e08b8d4488bf027c78e816502d2386a22ed1cd02e6059c7a24437886e05cc2cb444da2a211340b2816f1c5111367938f0102d2387210dc21b095e010a0b5c12b1a91058e0b1816b02ce387a21bce6f02d638a2198c4cf061d0ab6014869b0916430212bd11325ce0b12109c45d0085053ea4780428257)) (q (ReplayFast.packedGroup 6 0x40dc8338faf006a22a444d80e1009643647398ef3254e013c40c804880970d5435580450d5e1bfc164404586aa024c35886af0d5a1bf437f804b253e206414c8045070a071c18b806d11360cec3698206808b1bf4025929f05322064358835501e2024c35786ad0dfe19d434a957922764bf416d8b3f0aea0114168857f040a229c455889d123e07940f382091152015c81d4209a0363d3480e86d30f5e0d0c3f94205840a0824369901d06723d7a025c6b106aa03c404986af0d5a1bfc33a869500964364abc913b25fa0b6c2ba827306020c0c0278ee31dea260475f43039f4e3ecc71c8fb11e7612247d687e31f6a1b2c19e895e809f013c73a9019254e122483587e320c10c067d49039009e3b9a139c8a7113a079c1c788a7113a46fc12e81e703ca015c80d8fa71caa40647718f4d09121c1c15185e920261f8c80e405786060c047588f29032e558a025c6b101261abc35686ff0096229c44e83168097024c35786ff038e0e141b280571cce413c02592a70d9e09cc03692cf066a0e6c7ab405786ca015c49e911123d60cd403693d10b3638a423f8f548737166c9e8438fab264012198c3311fa9071e0e38e38862f03c416d831711520e16802900908fe39521bbc39f10810dc61bb837086ff30146938d05260634421bcc37b1a2d0dde1bb8e6508f639b21bbc483091240c21b8d04320ae11fc740436da3e243ec27a436b8da615ca1b3c05708c90d961b290331cba120c815436586ca122423f904886cb399c23d8e6e866f3a242a742c9859240da0e3cfa908fe3eaa049c2350d5e1bfc1aa8fd50126378c7f48e4306623e2c7a181611e26196419b86af046a1bfc1aa80931fd23f543568e4306623e2c7a181611e261aac33a84f10fc6065cabc913b0b8650ac1c2868d1392071a1aac6ff0dfa49ea0d9c1b31fb90d4691e88a4866f1abc33b867501263fa4721847f1fb655e489d95ad0b250cc6721847f1fb50b26826847f1ce5011e0238dc084431d74110800d8cea0b24006913a8647183c2144321843613c4881870d1315019633786d300ca25a218ec47722260daa18bd0511cee11fc81d4311a2862294412430b8616410424690448617122c244906c85eb0bd430242db81e255cc01a8e5c859319dc22584bc855b165c5b9429f88ce2ed2122d39304890a5e08a860684d316fc0378178832729bc29e4131822a0444415821707c626fc134811307ea244c195411d805e0474172860702220c341d083c10c22064c44288d7290220ac10b411d823a06e420f8130823b04741d28297072e0c441da836707c6354a14bc29707be37c4190429787220efc8e9840885271a1c14f944682631d64017813109363c7a132c37f14560cda11dc7c10f1108be28585d10882086a116c9a10385075612783d327a6028a0d9ce4508fe3f5a0d6c48308f638fa0d4c61f10f1057e038851282bb0a3c1fa81ed099a0caa00cc019080a0ef419940cb86160f349d2832c81434b6c05c850505ca0e6c117840d11b621c430640718a2220bc038850d0a0a0b94413822f081e103446b90a10c060fd2038c82f0a2213ec28887790352057405080cb06de20240b7824f07b201c404282e5034206b415388730172476c212873b06ed028603881a907b2057438086450802068405092ed29c209dca6e815e814305740d08071035202841ec82df1b8e1c048ca80dd00b647b411d827706a612b20d4c511039901c628881cd07b201c40ae82df0e021e4c3ce81a90526094c50c947706d906a61fe928f049e0b7c1ec838f256d06863c993ae82df0e941e5837906c9057e16f824082bb14440e541558cca086a080c2db020215f42bc8f5681c702b40e140cd9a7e031460340b39dde3bc42408eea80db40f4829847f1cf100a6036957900da038c059802525fa00a400886db2b66055436d913b0006550c71f86a9006a44ac71b92fd1c4a39246db800d039e19dc3568e4d0a720574066815f1c9e48f40d0942a82bf14e41a186d30f5e27bc4b0910112b224dc3e4843e82bb392441a8e0f04ca31d20aac6db2276000caa192fd02a9033626984bc805301b407180cd25fa00a40aac48902d23cfa066d12b25fa4b946db80cd0b4605540ae854725ca36dc36d913b001a44ac0af923d0c32144a0afce13215a0b24170415d8a4a562418786ad0f6212dc2ef90e882ab0cc44d540cd9c6e389470994cf1c9e15241a181ed024a044406684c7051d038e03692fd26b102ce03686db02bd024e72184891fa901b6026806d090611ec71f92d51c1e02cc3cd8a0701c61374497872d26ca393c2bc851b08ae35e45eb809316ed02ce0368483009a11ec71f92d5004a3924148848308f638fc96a8e0f04ca1abc3c78e4b0d9a02cc8748c830e06393c36e85791c6e079402b889b01c2470c9b4820881671e3c725832b25aa383c357850f08aa31bc1788005000613fc0de80db1c2501b60268025039e378472084891fa61abc96a8e9900da1b6439690e90f1e08b41488fe114b23f8c0f28fa10d460cac383889b0d9e0a1c287883f066a3e342e2845505e21eb44018619000606f431e81d50ad501b62448fd30d5e00947f380b30f36281c0718533007e3c44381867f00da0fa47f240b389123f4c96a829114b21994195406d89ba4b22026ce4309063f6a014c6db0f460572012ce2f004a) (q (ReplayFast.packedGroup 6 0x6aa073c6eb0435035e022888081430e5400c83cc810f109c00c83ea80af0f942dc402f849e32fc1624019803220bc00c82e503760c3427d804f0706021c017817b06560064415840f00320b940dd830d09f6015c145804f010e0e0c0178f0f0e5e14ec1fa871927521f7c131812c805f0064172802f105606ec186839d00ae0a3c1458607009e0c54207872f0a760adc1fa8719120e187c0f68635018e1d8426092df0ae2287a043c4210031015e00c81bb057a108420f865c8033073400c834100ae021c3b880a0810f073400c820f068200bc1728a3307f2085c282883b081a105446d8871010e02dc06b83dd01cd035e05c80d70f2d039e9d7820f07f2061c8ca82cf06b207a4068c9870bcd02de06a90f8810f00bc0e682e51076015c00c8341073a2e4c40c87750ee60aec05b82650a2e16dc2df8987088d015e02b883b00320734322802f07ba19c4122881680af00640e68087005e188c3b882d925b64f8c56f85d7075a0e8c0d181af1c1a268200cc02f039a015c2828019232a05340a380d11342039c11d858681cf4654017839d00e21ea40d085d909de0d647e340d18032465402b828f0a0a0b940af80d106b207b40638ee281a300bc02b815f073a09947b180d10b6e1042068d3af00ae3d8c431802f039a057c1ce826500320b943118187272e3fa41e486e90a96038200cc019042d023e197844b0791006601781cd00ae14141728a33104e0a3c1f2801911b621c405c80d1011e2a8c3ad93af01ce097414783e501e20062073c0b9005e0b941ce87c104ca0214073806f0e024202047c08f0e3200bc0e682e500ae141405c80d1073a0cac13281af07b20b7c1728b9305de1cec7e285d902b60214312408f805e073417280570a0a28cc413828f017203441f2801911ae4284047815d025e0d220aec35d00ad04be1e1832b05be1d147f6408f805e0b943bc8a331546080c3ad8085012a4ebc3e081dd0855015e02b9195028e053409b86450cce00bc1ce8265039a0b945c981870a0a20ec10b840d11b221fc134808f1b8a26844d68a4d231e12e412c94730a9e046ca03408f85ca015c28286450cce023c10b840d01e3236c438815c811f073401782e510760f742829195028e05341ce826507f20cd40c3825d26ca078c4e6919713ee07eca57836102360fd428b834d1f8a40247d38ea9202a081c0789111011e4a1a02bc02f073a09940e68b930c4619140c3948d03ea06bc282883b0e12082c0978057255606d404993590022267c28b85551ad506d61ec802f0c460e743228187036a15642a693fd1d120ec428b93af06a63f1202bc02f0c8a06bc1ce8b93030e26d439b874d00ae4ebc0498337149904be10592a1291a191433383f9025e08243a49366841700bc1fc839d0c8a07ec3338265030e081c1048283136a1cdc3a68a4d275e046c28b8e890a9e1042104c3f9005e0e7432283d9035e07ec3338623030e4aac8fd82090ac215642a693fd1d120ec428b93af06a61da2104c209015a065c28b844c841329341ed856702364f72103c27d04f608c49558a4d0ace158425541f5805e0734171821701721914333839d04ca0b945c98a3307f2061c282883b082a06bc20688db10e207ec0758085149a08240fa82068413024c17787fd0bca145c19394ad0235081e01782e5081a236c43881af07ba4a84a4680b9073a09945c9864507f2061c0758fc51fb63d0c0428583149a3fcc92e854f069e4aac03f870d059a12f20fdc2650c8a0d8c28c864682f7024412e88c281a301c4037937e80f30c346a98606805f081c03c8341040a13ec01782e51076034440c826122f6159415d40d189f60d24102802f05160b9441d8505040e0f7403c8217081a23649d787170aca061c10784fb0682082c46b88b311b6254c19580d10742175432289ff10fe04640bd83f500de4164290811b148a07ea068c26d15ca288203cc645040a0a2c27d8207005e01e412e80d10a0a3f44104875b275e1c5c20b89b50aca175434a898703de0cd4139901f1f2a39ec1ab8fb70d9e0a1a139c3350ef61b0c8108f971cfa0d5c1438fb8841301e40688205051613ec1038fd1005e141412e8645066a09cc10493af0e2e105c2b285d50d2a261c0f7902320de3e641ab8fbb130639fa139c13512ae2154115c40d042d0826102807901a213ec1038fd108250346102802f107501e6102802f107613ec10383f9030e0f741158a4d01a20ecc03c820881a3081c0178505040a13ec20a82e305e60342115c02f040e141410284fb082a0f7417183f9030e49fc104914107660346068822b08c24eba115c7ff069e159486940d18c52061c06892ab0e161c349d7871723de0382104c59504b5081e0e6802f83760c3427d802f040e20ac20742079012126ca174205905e072c41784fb040e209c24d8759041229dc3ff851d10c608ac10b8205074108ae199839702323c62104c827081e13ec1a4882f08361a241d042078ef20dbc40484fb105e05bc1c3849b0eb21724038901a840b0e441a441e58b762dca0e3c2f509c1058e3cf8fc481c3191430240938aa213e2036c3cb0582050c77181af1e99015e35b8162806700cc4a09101113a49c4305404f852e0c32025c61b0a6d01161aa86af0dfe0114895822b06610116358835501e2024c35786ab0d5a1bfc33a8045202e) (ReplayFast.packedGroup 6 0xe40e580990032016400c80d30072002c02f840d0c0e024c02a8099070e10bc1db88d727fa0b8c20a8025051e51dc7878ddd1bb218547cf82fd05350156049860701a600e402f828b001600245c98143010e0f940508055039601e4218801927fa0cb2050c13701a600e402f81cb001600e48ca81cd01722934042873a81270a2c069803900be103446d887111ae4284442800b00122e4c0498137028602842c89569061a015452681cb010a4f2202ac0550191024e1fa8039012600640e5409381a600e402f8607051e00e441d828b081a2354126803911ae22142c8830d00122e4c08688db12a621c40058a4d010a1cec07780bb00d604444eb83450fce0a8c10087210f01014600c800b00124ff416882a702be3d0c451805080bf05bc1be80190711002e01c81cb01a60d2400580190221002e00580d3007200640b7810900122e4c145805f0072085a02fc2e70286465420683e31026235c46d88d90fca1fa4460895310fe4ebc134817502ee1d6c094806b0b6e024c904878304ba0edc26583090d4e24e48a986f08017002400c80fb287249649df800b026e034c01c816f009e04245c98197014e05d40bb805f042d029e0698039003205bc43f88d90455026601c883a80bf034c0b7838702220d24294857913ad013e0e6803981a600e402780091726108420f81c5003206e4787872b02923cf202ac019077d00e601c818c8013015409280090376181c17d804f07e6017c9248421003251dc0dc81bb083e3c3c096803d046d017e00480190c0e0bec0dc805f02be0c4a02fc009084200640dd81930c0e0bec08e81b9009e190c0c3830f083e106425c805f0656093c182405f85f605ea004c28b1076141427d86411322072c0e6840100320f741c3805f1132026410b826f14fa103420a88db10e2254c1118a4d014e002410e83b3275e49443ad81348013100415882b31d0e4ebc0688008814f293425f84fb1ede3f1428c84331f823594475884b25b23f2c40a8a7b0ed5026641d84fb00320e1ca3b8099082a0b8c11b40998802492400c9477113213ec9fe8f39015a1d347e891730fc244c49688777047a4ebc3fa811a80bf07340e580190802264427d815f00be49247e282e30132395403780a711460a243b485cd0265029e7438ce121e1026695080a721e1017e0af862907ba0064200864109f609bc7e282d100be0014003809901c2071c80084bc81330b4420a83dd0a56473c17c82af130e08f202fc3dd0802190402f852d239e269c18c405f8c520f7420080e1038e303411c8a4c80b30c34098860680ab06940e281cb007300e4088805922b607b201cc039083e016438b875b00aa0a3c061805f19d207fc15488bd10a603b202fc3ed018604dc9a581a680ab1c5c20f8421079e06144b389e111be01541b08045047d01563ff9288807320ac18a80d30842016402f80390372015404c403980be20ac20f80d30842016406d80390371036e18a8099828238944b682d51c2500e61e781bb041e07ec11f8237250a087c01c81f5013d017e20f84211c7a01662108099037603940ac841f00be027c0cb805901b5039602f838301ca07a402cc05f13e2066c02c845c81cb0e0c02f80db01ca01640cd89f081cb0e0c02f81e880ab015401d405980be02641e781bb040601640d140db868e017c0e080990376059c2358169070610847e3405f8382026441583150376017c0a0812480bf06ec04c80e503ba036c0e08383084213ec0f782072436017c0fd4207838202641e781f58346188c2ea41ef83ba070406d8099079e06ec0c281972b7213ec1c1821f0b6e01bc0f781f502da0b5c14241f587063c4c25184ed047e07f4107876706c107be766816d1d71039621081dd03820e0c0dd80db01a60d1c0b68efd032e07ec746820f01ca2a720eec1bb03820264069815908d606e41a340db883e0b740e080990baa14cc03781bb01b6127424b84a3048208fc0f781dd03ea0a847e48fc11f86169c23c80ad01be1eda0fac46b02b23cf20eec1c109f605b40b381b9079e0b740f7862303760a8410a81dd01be04849b289f702bd07760c281a31dfa09dc1b040db85ba036c0b38fc481b70b7404c80db02da3d0c7898121032e03dc9cb40db85ba3f1204cc1c109f602640fa80db038220ac24d87590842107c76d80e51d42065c0ee40db8132036c0fac5cd00dd036e0e080d310561d6424d81bb03ea49fc5f680da83eb107c21081dd9f9e05b478c40d980ba43ea04cc1c101a610840ee81f503760e0c04c80d91c6607ee11b823f007a4a1206cc383084227c204cc1f503ba01bc0e0842101a6026441581bb0076037a04cc383037607ec05680df013203620fdc627079e06ec1c181fb24de068c4d080a900b64a948f641fb870607ec01e90bd250a538c8f6836c83f70e0c719823683bb07d40e08421083e0774101819724de07ec0a989a102bd080e9aa81730f6d07ee20f809e83eb070406983cf037606140fa94db114645fc06f83f1083e1904913807d01b601742d68553013d07d6210841f03ea07a49aa41f5883e10840b987b703d3065c4f841dd84523fa40cb919882bf057c28b418d831a14f205fd191017e48f20dac06f269906ae28f85bb14f1068659387d3160d05762468e42829b0114874413d843604f4097cdff1c0212346dd40f187ce)))) (q (q (ReplayFast.packedGroup 6 0x204739404380fa04ec246806f00d2010c82f8063022207248958fb9014206e409a8f2b000a000c0b089b1018645547b041b984423e42050c1110aea123482f81c9014e133c302923d0b3e01247b0836b02c21ebc795929320e5018e0318fb90d9203d45318ad322863d8426f8ef920e23acc1518073014106ce23892350cea193a09dc6eb0616020481b40cb8196015209cd0c51a7d033e3d7836a8143028409c813b08b102860e88845108622b4434820d027e033a012c025014100be895802e82c71b5c02a402582c6120c01241639c821204723412f8cfe19d49d78417224902867fa8e45090a3f7201cc0a11fb23fd42448e46801b003401c9144801b06cc5318525022203940978605001a11543ae800302c506ce7c6845108a619d498c8410833f16fc109904882f7067c0bd41ad817602620d3c2b51905068e40c85fa833f067c81a847b2095067e0bd8481090e40aa0cec1f3008a08f20b1c0e502c604bc0028d86833735bc6cd8d970e5e2f2a0c5c0a70316436a0ccc11100aa05341b441938dae10420c8c45b024d057e292815e831b01540a68d90830704442b1417ba066412423e905c8013225c004404b809600220bbc321001105be117800882cf060c00441638c6200220afd22f0011056e203800882ab0b2c0044149a20600220a1d21f001104d61128008826717ac00441318b660022096c549001104a686a8008824f115c00441258d1a0022090d0a70011047691880088233443c00441118c760022087c5cb001104362e880088217173c00440e58c32002206ec82d0011036e31f800881ab06f400440d390620022068c1bf0011032e28780088193142c00440c38cb6002205dc655001102a630e8008814f186c00440a181423f5c2458e44814312342438e3e813f0ba4004409987fe035a049c0090c361b5c50586530eed021e004882d010d023e94b809e810f0024043820f07b206f40c283ff01d2042c1ad80932b0a02641d780a12246198c04740a1801218f48c94099801218f48c9919081270024049818507b203a41ff863d1052021c10882d1041e093c8a091db03c60b4c8c84093801206141ec80e90c7a021c10784a127fa476c8c84087801201b402c838700fa0f6412781bd0c3a0614168808727fa027c0ac83ff033e1824162408780f200240368059070e021c049870105a2011463c83d9037a4a5c86e800900b206f430e807f00fa4a5c03683d9049e06141ff80e905264504928874f0266110443c409380da01641c382d1049e4a441ff82c6811f002431d861d030a2abc06c8604810f0b4411f40818cc20022036c06d00ff20a4004407d8cc6002203dc4ab032101e6332800880e305540044035806a4aa2036c185049e0fdc1ec9179007650a449188de80cf0024331805f89ae002202dc8d1001101660e0800980120b9202ac0450e0501460d98051035a3f4a028c1b3035a1224720404f87223072026ce431fd2123402695791fd500e600191aa80330e4c3b64009803220bc00440198396141400c80d3070e00e402784ef0bb201bc72b404f839a0024282801901a60e1c01c8071009e01444318fc480a30064a6c93d100a20a9c02a4051a9b210040c380510e0201c416f815b04f20902028d47724b21c040fe823c809f00240388205039a188c282877900320dbc069838700721004322841b030e465405c804f01aa01dc1eb807f00fa0a3c08591af076601b41ec832b081a2a8c46b875b116623f49d78a6701961f944eb8372809f00240698019070e0144322804f16060372027c009039a1c0403882050c46141400c80d3070e00e483d804f00b20f6416f815b0346139c120405981a6002400c8039070e014406e805580324f4483d80710ef20dbc4049399021e1d5a028c70100e2017402d91ed047a17cc1e4404f80e210040c38121024e06648ed89a702c60ecc0ad825a807314140698019070e00243bc836f1012081429286430072173420081cd0c46013c8ca89c907ae291c212805d0bad013e0c385250c86188c302840100e206bc22480811f8a218c212819929c100e60c38009040a1494321850501a600641c381cd0c4618140378039033a065c2fa8599009e228c98e87fb0fea014425b84d30bbe023a028c15f1ca9013e03d8401232a1db497880a9092900e620081870012081429286430a0a034c00c8387039a188c3028039024e013c878876d0972057a027c1cd007206640048205024e048420081870a4a190c0698019070e188c30288a30846269c98e94d70ff61fd41d981c70e2a3ba49fb4039830e002410285250c8614140698019070e0734311860500de068c1ec80391146108c98e87f5009e47fc71e87a50f5208f485e83c8809f00243bc836f1012034c1c38505040a0b647e287a302be133c268824129ca41fa01cc0d300320e1c282800921e21ea471e4025891a3f7a004c039121a00e410b8039001220ea005c79126fd0026012860701a600e402f8055009e103446d895311ae22cc02c81190032034c01c838707ba0a2c0058009172604441d0814313ae0d1402887e503fe0cac9d78a210ab60fd202cc01901a600e41c3804f0016103446b8009172604341db88d910fe37347878dcf05a2105478381110656050c17383e313ae05d443b87e70fd2019c124824703c1015601c81ca804b) (q (ReplayFast.packedGroup 6 0x4642fc81a305d6054451885d30be1029605580a5003e1a2ca2940f781ba04c494f80ab014a269c3b640e18176006403e80c901c2062c07b822d275e086468e81310e9602ac025868b18410866064814984ca04ea07bc0bb242601f406480ad0262105c10c8183054e2b9c25740e1803203242ff900302921d2c05680e08033110c11b80f70032038603493af0459006611b801909aa029c070822c81ef089411b801909aa100c05380f701c2070a07bc4430476237c127807d1042206400c873900fe18043d987bb0a5628c40748b7715a20a0412b823901ee059a11dc0dd00fa206400c84d50e72029c3bb82eb0dc208e48a580df0b6214c407042378176037400c87390886061406a93fd069645cc034821914621ddc06f86e10471086605d8417013e060e112840301aa03662e9840d04322352034cd1d23dd006605d8443044a100c00c9213082e01a458b83e7045a02b49fe85d3021245cc03b88251a3a2ddc0f294ea80ef07ac2a1404b803e27dc03b804a80bb01fc02e40698176110c00c9213082e01fc1128403030e03549d791df0ba634748f7910509d24dec2f84019888a110c03e80c9014e206400c86870cfe1c449c98169038a029400f8069045a0384a3e853080bb089455b805c80d3089403f84430192071455b8169014a1114053818316ee099458b805d85c2150200cc0dd1042111406482370dc21ddc00c823b01b201748f880688477037411b844510421b843bb824f13ee11a41688256803309944d38018846f037405d807d104211140648239046e269c3bb94a9082108e603e8821088a03244fb80bb01ba1044a548777049e0b448c04237844a100c06f912d049e1922108c441019249dc108868f02b508c65b7821715fd08860568220845f03745be8b6b16de2d24591860f07a1078658d8b3103c22bda116d2e1044908aeaeb937a822b223c7c4853b010a25f408a8855168645c41388b36845303745be8727155225ec06a888b145d083603c819e810702ec06e87ff02a6042c05380c900fe1c5c93e81c315260524034820d010648320a9c10b02a6514a0a5c14b0459007608587ff003a4bb4a2991f0803b02ec08580a700fe1c5ca6d80df058608a446f801d171612a2114c0c9088604c40bb422581a62d620ecc07b03b210ea10bc10d042d088e06e8588844309c4043421f81762a7a10ec3791a8906c60d88b16840308040ac40338d5200ca10bc0c912fd07c61fb81f0816b149405a4057876e015a0eac3ff03a9084e06486208423042c6ce417b894a05ea0d6c0dd0359039607285fc81c3061c07040b787fa02da106c0c91559082e0868d7e84130394993420781ba365a0afc10f02bd02a605482fe840b0a0c03f9218840703942b44201821a099a0fec0a70b6907ee072832883e3083c1ea831b07020bb40f8947f219507d606a8b1683e700ec59341b18362301a0f7c37d19f907b669f93f318b5069e5e58acd173105d60d38d968017002c0ba41e99c2a399c27f8e7483cf11042eb913b064a499a0d8cc2d27223042088c0a90361036e5f181171b4d02d606d818b049501267ce81712631003628a800c805308dc0148048806f02d4ab18111006e258c292818b0839078e67982bf18e9078627e855c83bb147c2dd854482d705ac9618d4881e3050407840afab5e349201bc0372ada02ba0ecc1dd03b212042428dbc83bb38146df84831bf907666fd848d1b710746888925b06cd0736220817683974cd41f39426839302ec4ff41c781be038c9cb41c5815a05a20e0c0bb2a4d06fe04381c2837b01e409d41bb81760d2a0dcc40d21662aa20c1c11108d210b20b4c0a7065e3b64aca4165a7fa070a0b0ceaf0385057622f80f4826b04d47f5413b894e0d92013c69d004d04d60ae8fe8826701e47e24123976a35443e3942e819f1b6c02a40cb8d0e51aa006c21b001a1042018c1990061030e9418a9881430df45d2404985220122034c0a709e5018e08882a480930d7c593403d81f600f400f404385c600e2018c10f00e1008e07281231ff9004e1be8012800b001403c8023090601f482f4005800a01e4826402380f239ca002c00500f201f4739848920bd001600280310086018c034912b1f7a072405088e90fc63d9402481d9114e227406181110b1a043c0b084e901123cbc75a8f9b0926008c34a867503ce44ec17d8bec818702844748f650366157c0b08f2e814344ac7de80a7039241b483284cf0142012406180f5172615f47b240c38da6072408886050b3e3d941a181d91156247c0b089ef1e5e4a4c83c406980c6001402181c92af2451497e80032a86043c0ad84cf20be05a47ae40638062411436d8005019640da002c0310392001482290370f461452002ca63022206e409a8005000644ec4d8867508a2158c09940438062398c74186af0db6010c98c845480871abc0e49579228a000c958815b099e39ca018c1c90086398c0318e7d1ce600c474292931c42030c05384cf0142012403481110c0a167c0b28e2c81871ae452e8455000a000c53189b1030500c673981c9006201242d180a10dca22940dc913b000604d2050c0a7099e0d42018c0631cfa39cc0e487af0062029c267912b1c7601a42ba81110c0a167c0678e2c80d32e4c07a857d1c5900c60e48f6d1c6a269429980311c42298c08881b880c7) (ReplayFast.packedGroup 6 0x14abc81bc805f0374016c5250061009606e80bb004900a605d80dd0802009606b821a8047008c0c381850459008e112800700f201f420180030012008c1ff8222804702ec06e807d000601e41128403000e01fc004822d01ae003c1888410801f02ec2258525061e062c27484b708224eac2ce8ead03cd002606e80bb014e112c20080d700be04d413282e30a4a02d40e980be800b037405d807b00860ffc188400381ba001c0018b2700fa00240c68b7d001e01ec20884dd00fe00143938b80801f01fc06e800f000e2c9c5be8b810e4e0124002400f81ba000c03e8009031a01c2001c0bb01ba001c03e82250806000c007831107fe06cc021400f844a100c03e800700be000e05d80dd2af2000a004c0bb01ba001c03e82250806002407a800f0007008c001809901ba0b8c028400381ba02ec05386af2a8641540d68a8d00060b8c016843b0099008e06e868100a9003e00480f500cd002606e80bb044a100c03e80070012029c007814d0b420764208400f81ba01f4007816300bd003e05d80dd044a001c03e8403232201fc171802500a2015404490550dba05c4014400981ba02ec053847700c24bf42cf913b123a09bc41282e3075604d430284cf0071001e06e80bb00fa00240078023019e00bc003847701ea167c412839f07520eac038808902ba07da003c0dd006a008c00780090366003c004802f00fa0894201803d000e000c01f844f0152018c034805c807b03740078009005e01f401180cf16fa3e741568079242100be06e80090046003c410891d000600f4958929f05a200ba01ec0dd006b008c03e8009019e01c2011c0bb01ba003c004807f00fa0894201802300ce05340b180d701364ebc1d3886115a20dc4aa1803f0152070a011c00f001201f403c84110176037406b8233046a0e7c1d4828d06ee4154272813a801f02ec06e800900fa003c01185a92af2035c1cf83a9006a08cc11a828d06ee1394275813a806b037405d80090046003c0b193af038201f42d4957916ee01f411284030ba605642c2402381760894201807d0012003c00a805f04ca0c441fd83ff01b1005605d812724a63ab489d891d025e4ebc0b2400f8176002403e800f0f62005401187fb1db201e45dc813c8047002400a88a500cd005606e814c801f01e406e800900fa053440e88192426003c225859d0821003e05d8125062205ea004c0bb00fa089420180c9001e110400a80210012207425794a92292200c29382028013003c220807d0192089420180230012080c2b781a90e96149c2fc93af252d008e007844100fa032425780bb00fa008c41283e107564ebc8c892130192003c2208015006a1efc112840300422ddc03f80a70dd60c1c19785272a5e46e410584b1021200f405685d309e21c6406e822516fa103446a88d711b6426c8508953161a471c3bf876116dd00f603e822504622adc31a840b11aa00f484d8113028a2c3a01ecafb03f62d42011c0dd00fa03240078441002a208410d8093049e0b4412b805a8043008401140358d5a12ba011c0bb07f611040649213104a27fc20b87fd095e3b64356800880431104064807f0032070c132805a8033037405693ab0352021c19280cb0eed005605d800f044a100c2929075031600543ff839d02a6175c0e140158176003c064927720ea1494220807d044a100c00a81c3252e08049d584f12b7a16ba00ac0bb01ba0894201800f0192174c93b907514b601f46ef830f0a4a062c220853300fe097425f8b7d034a100400a80191032068c07b8ead14ae02940aa918b007a1f7401082eb0532008c72880351c61008e0118ea51dbe01cc2368867008d008e01a84391d863a44471807325ba11b200cc525275e347410486ad242d0056292802301f63abc50e81d32b7a485a007c2250806006400a800f0e2e02ac02e881d00fe174c0e19249286217c202ed3af0385003e05d8015242601740988417001e02ae00c818927fa0f640c180fd01d1003e112807d002a01740988403001e03240b481c31d7a4eba007c019001e01f40648681222e104405d80190a5e1a04007818901560d2c05d801524260174098841716ee032403e8225080607942e980e1046a404a070c0bb044a100c00a92130262105c2e9807f05220944113823303d643ac0c185da8157445c03e80c9094d017605d8019001e0624064807d00ba1a04297911709d204ea02ec0bb002a484c00c818900fa032402e84e9023612ba02ec0ad16ee00549098019020a038405583ff0802017458b40ab8176005400c818904fe52a405540e181920cbc76c8443200502ae064807d095e403413a40158032003c03e80c900fe08942018819104202ac00a80ad02c22ddc91b81010176003c91b81890192029c081932309d2046c0bd4015817601fc00c807d1032208405580c9044a100c09887db02d2237ca5486e1291a129407081070b562ddc00a8ad102ce03ec0f293fd11ca3cb200ac00f002a0444071875526f5038e8ca81c281c302ec0c4807f00fa029c26a834b152603fc081810516ee059c13c87ed15a102ae06e82eb05ee50c43ac401981ba01f411284030192006407080ab01c613c409891c10bf20bac51881be81c702ac112840301c502ae03e80190192052406e807d019203540c380e11042206400c807f044a100c07b80a509e2))) (q (ReplayFast.packedGroup 6 0x37c15481c50396014c03281d10dc23bb200ec18508060dd41be813919da1ffc38b81f1248e03a40798254803300ac1f38403000a106c00d8103020a03ac021806f02e6430c05680c9021600740694005800a18dc01583e7003600d4ab280f121362354205838b077a366c6428221067e331a002c01b006a305c03c8005004e01f401993870882021c00c8bf301be026a019c575005630b41de801b00f200149fe802700fa02b40988185007e307461c811f0b7600cc97d82ed0702094c4e682150a0d00ce06181591eb5009e03e80118b7e01bc7374005806a00ac00d8575185a305c5f380cb17e601f4393840300663fa47f685bb01ae03b460e8027000a200c0084033806a00ac2ba8c2d17ce01f43938403004e030c0ac8a09005a3d747a681b9070e2a1460e80dd2755009e01a802b185a305c1de8be701962fcc03e8727041e009c04f8033007e0e040ce85f68067027c3fe81c9041e0ffc60b8575003600ac201800509b20b3c973805b033d0016022844b02de0012013c03500561d6c40c87810c56255c0468bfc803700ac01380330036343435e80931add015e03f8be2803700ac01983e7006a006c013807f218603ac6cd4033805600d40138c0518220f8c00d807a804f00ac01a840300660bb40138c1100ae2e0c03f8c2d0362006c5f382a70a05015e01a80ab00f5009e01583e700ae009c01a801b00fe321401d8cc71522366a02bc02b00fe36140828d6e806700ac058803319ca0edca9a88d5213603646b74033805602c41f38033006a030400d807f19fa2f8c0438cc700ae366a058c033182201ec0158035003602ac2818087170500ce015803318222f9c053807b80fe30b2019c02b0066319407a8d6e806700ac1f380350036009c03f8c84804f00d401583b928b21ca403d88d711b622cc47e887112a609ac06784c900d202c43c281cf0732092434d848b0d861bc44a080332202227449b85a7004e1f0c26540dd81ba0812001c1a70005041698180028017002c001400d81ba0032081d479000504062f18002815f037405740ff81ba066207ec0dd0336000a07dc14f000503de1bf800280df01bc00140f5856a000a079c0dd253d03be06e81fc81db03740b840eb82ae000a074c0dd05d5038e589800281c31cec00140d9a8aa000a06bc0dd15ad034ea0a8002819f09b400140cd89ee000a065c9790005031e2478002818b287c00140c1a7de000a05fcadb000502f6a2b800281774dfc00140ab8e5e000a054c73d0005029e9c88002814b423c001409da6fa000a04dd2150005022e0458002813303b400140918122000a04ac0bd0005024e0628002811f03040014089818e000a03dc095000501ce06e8d2480e30374662406b81ba36d2034c0ef0005019e075800280c301ac001405f81ba368a02ec0dd1a9d016606e8cfa80ab0374641405181ba2f7a027d0910005012606e8d80806b000c06e802b1852081ca2a909b11aa05d40248bdf077600d2024c0dd0806162c692807f00da36d48b88cc48057034c0e180dd005601646a7402b9b8601640158c06805b000c03785bf00f239ba015c00302fe370c02c80491a6e34fc31c8a910966327c03f8d51100a00ac3098725010e01b41bf802d18fa021444893ab11fa428443d8d45098a14d46ed40498092370c02c804f000634fc31c902d0442327a027c00301ba370c02c8d3f015a01bc06481310442037c64f81c7242a0bac0fe807d032605a2024c0031b86016462d80cd1a7e18e484b8c9f00fe354439383c712a21d6c04f804900fa01e43f2804f08361ffc1bf8c7d21ae231c448808519ae42849d588110c1e3512027c0030c72050499280f3112602144278177218e11046a2404d8006366c5e5937d18dd0126001863900de06d494e858f10da1c5c84d93251725011e0018bb51aa24df462d40438006321415a8c2c807f000c1218bfd009e30b201ec0030c2e52d450f808505e2343467283e30bde372c5ec88d70e321efc01cc885045500de1f18c4d0806076c0ea8a16806b000c06e90bb185100c60018be31bee349a016c0dd000634fc6a78c07036e49e463e402b800607b4001939118de4c0c5f3402381ba17bc01d8d248007034c5ac807f01ba2e041de8b7d00062d9cab4897d10aa008ca409171162e2d3c59b802b03e5008e06e8b7d00062d9c5c087250046223c08a908880470354583401191be027a003c31f00f201f4819400380fe2e040118003002211041128007164e08a45b9402381ba000c008844116fa08940038b2700fe53c458b953511ae4284011872715522dca011c07f1701004603e8003019201fc00381770022008c83a8197006d008e0018011019201f409d846900fe001c0bb82250806008c0a1802d0ffe17ec0a8814a805b03740038b2700fe2df401680310e4e2d42016c225000e01fc20185d3081a235484d822f07c650b40fa802c804702ec03e8003044a100c6ef80c900fe001c0bb8085002204ec234821b164e029c38c809d0d561e1c8c18a930e2e02fc0114031844a01fc20185d316a206e45a5402d81ba0894003807f29e22df420588d7110a06840038b2700fe192a011c9a116560782008c003019201f4003807f02ee4c34ab1813b04ca065c0308023150a0042011c225080601f40474003844a100c03e80070006008c06e802d000b) (q (ReplayFast.packedGroup 6 0x221c4878883083603545da8533022e160400087bf1e72354429d87190015002604080c900110006002800301a20034443890f000e106c06a8bb51a8a160414f861102d61a9428f812b111222d4438800f1a7e2a2462d8091078a029407d80690172022404a808f00c2327c2f6821f11c623ac09b8001109622c40c088a9216d003600280d1000603545da8013053e1afc0064013800a0344001800f1a6e001c06a8bb5002301f400482170019003e00280d101aa000c5da8d3f001e0172003c00501a2000c06a8bb500ba00446a280070b7a0032003c00501a2000c0088d4501aa0a7c003810b00ba2ed4064807f1aa2011c0919361285e14ec20088890f7e1c644a984b50082028c2ab92490f06012c37590aa8023001c00280d101aa000c5da81870022337c1088d508023001406880031a7e017406a8bb51a6e003e066800d80fe3542003c00f000e149403e80ff0019001e00280d50006034407180791a6e01bc6a2863304be001a007c0050006034402e80d500f2004414f863300fa003c793401180de061c292815b00fa00bc0dd80ff016a068c506400fa856003c3aa91df0a5a018a007c13b228a086a005c617100a05f408b84bb0962005c0ee4009805a106a001c00501aa000c1038bcb00120134637809114aa18b467640098006001406a8bcb0776002c20588d7110a52746c5800900fe01e40088d9a8017000c00280d51796061c1f283e31966344403f88af1b3653546764009800a000c06a807f01f9000e002800900060eec068807f00d6002c00988d7120e17bcac0800f00e601c402c8023057250a41c880b90eb6017c10b839d0982106a009c009000601fc0358885017a4d84024805f00f2004603e8194801f17bc15f8072801701fc0358617000a034402a94b5014e02a405f804f00b2012438c8375015e01c49c9862b041e06744cf400980fe01e400280d1001e01f4001800b0012004c20d826500b60042009c533097e0eec00280d1030e15d41ce815b218612e420684e311ae00a40af958b110a042452d818f20264014045846e801310040688187042e01f403c802500220024225841b1a3a0052007c0050016000c0688079001e027430b94b5002633cc63a81e31a2e08741f18e611d46372cab588d70f7e1c6404280388027003c30b8805077605f400280d1030e5274481811711062214a17853b11ae004c38c840b006e142420d84bb035612c400bc4350285003e00280d501a2036c6d3949d1206184444181ef218617044888509198e106c31582950c6a0e32005c0050006035403f800b001e361430b94b519ca005c042801919560f9404485c117b2075c01e40198c2e52d41388ce4802f0f4c44780c50e3202246bb8caa801f01fc005800501aa033406380310076331a005c00501aa0bc40808577012e3212001c00501aa01440058bc10006103446b90a12ad2015a001c00501aa002c5e0805101420dec5d5862d17c6029c001803b1721002e00280d500ae003c05c800501aa02245cc805101a2061c005872717220ae40ea82d1070e285c099400b800a035400780b901122e6410f83fd001601bc064801706ea02840b9816d06f62eac0ef82ed063a01f4109805b0539005e064800501aa014420681b911b62f444a9810d0882039c3c2400b800a035400780b901122e6410f813701a2005c20681b911ae236c46c8bd1214221c443f91c700d2002c0bc87bf010a04242db81210252106c132820c802f001406a800f017202245cc821f07fa03441ba80a106f62eac0ef82ed063a18ac20d807d041a032440c81e8801f001406a805100fe2f8c0078b910e4e032c4a88b990eb6005c03c807d000a03545c88be300a201bc00c832301c22f4404281cc803305cc21b81af1ddd005e00280d500a2026405d887506ea02841bd895717561e141768295041e1bac6e88147016e429400f400f800a0354028807f17c6003c1688b9922e20f943b0801911aa236c38c88b910e2005c155806707a607ac9e2400f800a0354028807f08022f8c0688187001e1c6439c874b00322e64127945f145a2e940508391017604cc5e8806f070e04341ce802080330f943b089a8801f001406a8051002e003c5cc91710ec223542d288b90dd60aa40ff93d4801f10040c3824f2726517c0074017800a03545d280a10722038405d8bd1010a01bc220811c801f4e040fc8a2c800b00ac20181c300fe006c01580350806001420d8019185a003c5f380ad002e1c5c036807d00f21d6c1708bf301be3b442d280ef0dd6020c05940178032003c5f383d900364ff4056802b185a0ef460b8403000a106c0c28035180a28241f18e6111aa235c45c88c12142005c01f8c1d15521c645c680770f6a0b845f983b30ec2527a00bc01b00564e1c5fe808705ce01d4170806f0175003e01a8019182e30b40158403000a106c0c2801b0e4e005c6028a091cc20c8c46b88db183a42844a9810f01ca471c3c287bf0dd649dc09284cf001d005e39387ff0e2e1d6c3c08017129e17842ee860f220e14040c88c1c803300ac2018005083600d41f380191b360074637915901f204dc09f8d8b01ee1ffc096401d805600646cd83bd0806001420d801b07b2007401380f70d7a08841704027805654d446a88b90806106c00d83350ffe1c5c03680790eb603a41708cb301e6) (ReplayFast.packedGroup 1 0xa03540688003176a001c0078d37000200446a24001800a03440018d3f000e003c69b8009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38570 : (runProg 6 (evenMask 217) (s38570,get4 s38570 0) p38570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38570 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3045,(R Z7685 u24 24),(R u1 Z18 1)⟩,⟨Z953,(R (R Z4244 u60 60) u124 124),Z953,Z953⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5252,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2324 109),(R Z6606 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3439,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1136,Z4535,Z1136,Z1136⟩,⟨Z1826,Z5501,Z1826,Z1826⟩,⟨(R u113 Z2512 113),(R Z6866 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3677,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z4761 u72 72),Z1321,Z1321⟩,⟨(R Z1998 u40 40),Z5654,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u84 Z2673 84),(R Z7180 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3946,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1441 84),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2204,(R (R Z5811 u60 60) u124 124),Z2204,Z2204⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7510 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u127 Z3246 127) 128),Z7713,Z35⟩,⟨Z988,Z4350,Z988,Z988⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5299,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2361 109),(R Z6759 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z281,Z3495,Z281,Z281⟩,⟨Z1166,Z4604,Z1166,Z1166⟩,⟨Z1858,Z5540,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6979 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z492,Z3735,Z492,Z492⟩,⟨Z1347,(R Z4804 u72 72),Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2746,(R Z7249 u40 40),Z2746,Z2746⟩⟩,⟨⟨Z715,(R Z4031 u72 72),Z715,Z715⟩,⟨(R u93 Z1485 93),Z5122,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z5845,Z2231,Z2231⟩,⟨Z2882,(R Z7569 u24 24),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,Z7749,(R u65 Z71 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4404,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1749,Z5439,Z1749,Z1749⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6820 u24 24) u68 68),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z307,Z3564,Z307,Z307⟩,⟨Z1190,Z4660,Z1190,Z1190⟩,⟨Z1931,(R (R Z5578 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2575,(R Z7083 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z519 12),Z3794,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1377,(R Z4834 u72 72),Z1377,Z1377⟩,⟨Z2156,(R Z5730 u103 103),Z2156,Z2156⟩,⟨Z2774,(R Z7334 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u80 Z819 80),Z4156,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1506 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2253,(R Z6010 u68 68),Z2253,Z2253⟩,⟨Z2953,(R Z7633 u24 24),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3370,(R Z7799 u40 40),(R u65 Z129 65)⟩,⟨Z1102,Z4470,Z1102,Z1102⟩,⟨Z1788,(R Z5473 u103 103),Z1788,Z1788⟩,⟨(R u80 Z2479 80),(R Z6842 u68 68),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3620,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1245 84),Z4704,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1964,Z5619,Z1964,Z1964⟩,⟨(R u113 Z2613 113),Z7119,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3852,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1403,(R Z4866 u72 72),Z1403,Z1403⟩,⟨Z2178,(R (R Z5776 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2797,Z7378,Z2797,Z2797⟩⟩,⟨⟨Z900,Z4198,Z900,Z900⟩,⟨Z1553,Z5188,Z1553,Z1553⟩,⟨(R u45 Z2299 45),(R Z6458 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),(R Z7655 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R Z7697 u40 40),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),Z4314,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5274 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6681,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z250,Z3455,Z250,Z250⟩,⟨Z1140,(R (R Z4541 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1833,(R (R Z5518 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z6893 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3684,Z459,Z459⟩,⟨Z1328,(R Z4766 u72 72),Z1328,Z1328⟩,⟨Z2003,Z5674,Z2003,Z2003⟩,⟨Z2705,(R Z7207 u40 40),Z2705,Z2705⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3984 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5090,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,(R Z5819 u103 103),Z2212,Z2212⟩,⟨(R u128 Z2868 128),(R Z7539 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u127 Z3293 127) 128),Z7725,(R u1 Z39 1)⟩,⟨(R u84 Z1020 84),(R (R Z4358 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2365 109),(R (R Z6771 u40 40) u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z291,Z3501,Z291,Z291⟩,⟨(R Z1171 u24 24),(R (R Z4611 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1867 u68 68),Z5553,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2532 49),(R Z6984 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1354,(R Z4811 u72 72),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5708,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2750,(R Z7269 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5130 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,(R (R Z5854 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u128 Z2886 128),(R Z7589 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,(R Z7769 u40 40),(R u1 Z90 1)⟩,⟨(R u29 Z1051 29),Z4414,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6824 u24 24) u68 68),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z316,Z3578,Z316,Z316⟩,⟨Z1197,Z4666,Z1197,Z1197⟩,⟨(R Z1947 u40 40),Z5593,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2579 49),(R Z7099 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,Z3801,Z551,Z551⟩,⟨Z1384,(R (R Z4841 u72 72) u103 103),Z1384,Z1384⟩,⟨Z2161,(R (R Z5740 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2778,(R Z7341 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4171,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1510 29),(R Z5167 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2263 u60 60),(R Z6137 u40 40),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2967 u60 60),(R Z7637 u24 24),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3384,(R Z7810 u40 40),(R u12 Z150 12)⟩,⟨(R Z1117 u24 24),Z4496,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,(R Z5481 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2492 49),(R Z6849 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3639,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1260 29),Z4713,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1968,(R Z5626 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z7133,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z574 12),Z3857,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1407,(R Z4874 u72 72),Z1407,Z1407⟩,⟨Z2183,(R (R Z5786 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u127 Z2815 127),Z7395,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z908,Z4210,Z908,Z908⟩,⟨(R u29 Z1564 29),Z5220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2303 45),(R Z6474 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3019,(R (R Z7660 u24 24) u40 40),Z3019,Z3019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3182 u64 64),Z7703,(R u65 Z26 65)⟩,⟨(R u84 Z968 84),Z4328,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1638 80),(R (R Z5282 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2336 45),(R (R Z6723 u40 40) u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z261,Z3462,Z261,Z261⟩,⟨Z1144,Z4546,Z1144,Z1144⟩,⟨Z1845,Z5527,Z1845,Z1845⟩,⟨(R u113 Z2520 113),Z6948,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,⟨Z1336,(R Z4775 u72 72),Z1336,Z1336⟩,⟨Z2073,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2073,Z2073⟩,⟨(R u113 Z2719 113),(R Z7229 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z3998 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2219,Z2219⟩,⟨Z2873,(R Z7543 u40 40),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u127 Z3300 127) 128),Z7738,(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),Z4364,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2384 45),(R Z6795 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3527,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1177,(R Z4630 u103 103),Z1177,Z1177⟩,⟨Z1871,(R Z5562 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2552 113),(R Z7013 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3763,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1358,(R Z4819 u72 72),Z1358,Z1358⟩,⟨Z2133,(R Z5717 u103 103),Z2133,Z2133⟩,⟨Z2763,Z7284,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z756 80),(R Z4044 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨(R u113 Z2921 113),(R Z7608 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R Z7773 u40 40),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6829 u68 68),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z323,Z3594,Z323,Z323⟩,⟨(R u84 Z1228 84),(R (R Z4683 u60 60) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1953,Z5601,Z1953,Z1953⟩,⟨(R u49 Z2589 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z3827,Z557,Z557⟩,⟨Z1392,(R Z4847 u72 72),Z1392,Z1392⟩,⟨Z2170,(R (R Z5750 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2782,Z7350,Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4179 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2279,(R Z6246 u24 24),Z2279,Z2279⟩,⟨Z2982,(R Z7641 u24 24),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3395,Z7823,(R Z164 u20 20)⟩,⟨Z1122,(R (R Z4504 u60 60) u124 124),Z1122,Z1122⟩,⟨(R Z1813 u103 103),(R Z5486 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2497 49),(R (R Z6857 u40 40) u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z406,Z3645,Z406,Z406⟩,⟨(R u93 Z1287 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5633,Z1973,Z1973⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7146 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z3873,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1411,(R Z4885 u72 72),Z1411,Z1411⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨(R u127 Z2822 127),(R Z7502 u24 24),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4224 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5231,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),Z6514,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R Z7664 u24 24) u40 40),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R u127 Z3242 127) 128),(R Z7708 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z972 84),(R Z4338 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5290 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2356 109),(R (R Z6752 u24 24) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z268,Z3467,Z268,Z268⟩,⟨Z1148,(R (R Z4579 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1850,(R Z5534 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R Z6973 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3724,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1343,(R Z4782 u72 72),Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),Z5691,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2734,(R Z7235 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z709 80),(R Z4016 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1477 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,(R Z5833 u103 103),Z2224,Z2224⟩,⟨(R u128 Z2877 128),Z7548,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3310 128),(R Z7744 u40 40),(R u65 Z67 65)⟩,⟨(R u84 Z1037 84),(R Z4392 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u45 Z2397 45),(R (R Z6810 u40 40) u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z300,Z3536,Z300,Z300⟩,⟨Z1181,(R Z4642 u103 103),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R (R Z5569 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),(R Z7041 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3769,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1368,(R Z4824 u72 72),Z1368,Z1368⟩,⟨Z2150,Z5723,Z2150,Z2150⟩,⟨Z2770,(R Z7312 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z776,Z4138,Z776,Z776⟩,⟨(R u29 Z1502 29),Z5155,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2243,(R Z5994 u68 68),Z2243,Z2243⟩,⟨(R u113 Z2934 113),Z7613,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z7789,(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4452,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1763,Z5460,Z1763,Z1763⟩,⟨(R u80 Z2474 80),(R Z6833 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3616,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z4699 u60 60) u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1960,Z5606,Z1960,Z1960⟩,⟨(R u113 Z2603 113),(R Z7114 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3843,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1396,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1396,Z1396⟩,⟨Z2174,(R Z5762 u103 103),Z2174,Z2174⟩,⟨Z2786,Z7367,Z2786,Z2786⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4184,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5183,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6449 u24 24),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2992,(R Z7646 u24 24),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3403,Z7834,(R u65 Z226 65)⟩,⟨Z1128,(R Z4523 u103 103),Z1128,Z1128⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R (R Z6861 u40 40) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z429,Z3652,Z429,Z429⟩,⟨Z1304,(R Z4755 u72 72),Z1304,Z1304⟩,⟨Z1989,Z5645,Z1989,Z1989⟩,⟨(R u84 Z2664 84),Z7153,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3877,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1416 12),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2197,(R (R Z5804 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2840,(R Z7506 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z927,Z4238,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5242,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),(R Z6570 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R Z7669 u24 24),Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3049 u124 124),Z7688,(R u65 Z19 65)⟩,⟨Z954,Z4246,Z954,Z954⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R u109 Z2326 109),(R Z6610 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3451,Z244,Z244⟩,⟨Z1137,Z4536,Z1137,Z1137⟩,⟨Z1827,(R (R Z5503 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2513 113),(R Z6869 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3679,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R Z4763 u72 72),Z1322,Z1322⟩,⟨(R Z1999 u40 40),Z5658,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2675 u124 124),Z7181,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z3978 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1444 84),(R (R Z5070 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2209,Z5812,Z2209,Z2209⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7514 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3254 127),Z7714,(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),Z4352,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1659,(R (R Z5300 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2362 109),(R Z6761 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z282,Z3496,Z282,Z282⟩,⟨Z1167,Z4607,Z1167,Z1167⟩,⟨Z1861,Z5546,Z1861,Z1861⟩,⟨(R u49 Z2529 49),(R Z6980 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z495,Z3737,Z495,Z495⟩,⟨Z1349,(R (R Z4805 u72 72) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2096 45),Z5700,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2747,Z7254,Z2747,Z2747⟩⟩,⟨⟨Z722,(R Z4032 u72 72),Z722,Z722⟩,⟨(R u93 Z1486 93),Z5123,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,(R (R Z5847 u60 60) u124 124),Z2232,Z2232⟩,⟨(R u128 Z2883 128),(R (R Z7570 u24 24) u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3320,Z7751,(R Z87 u68 68)⟩,⟨Z1042,(R (R Z4410 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1750,(R (R Z5440 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2421 109),(R (R (R Z6821 u24 24) u40 40) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z308,Z3566,Z308,Z308⟩,⟨Z1193,(R (R Z4662 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1943,Z5579,Z1943,Z1943⟩,⟨(R u49 Z2576 49),Z7084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3797,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1380,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1380,Z1380⟩,⟨Z2157,Z5733,Z2157,Z2157⟩,⟨Z2775,(R (R Z7335 u24 24) u40 40),Z2775,Z2775⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4159 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),Z5163,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2255 12),(R Z6054 u24 24),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2956,(R Z7634 u24 24),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R Z7801 u40 40),(R u65 Z130 65)⟩,⟨Z1112,Z4471,Z1112,Z1112⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6843 u68 68),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3632,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1251 u72 72),(R (R Z4710 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1965,Z5620,Z1965,Z1965⟩,⟨(R u113 Z2614 113),(R Z7120 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3854,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1404,(R (R Z4868 u72 72) u103 103),Z1404,Z1404⟩,⟨Z2179,(R (R Z5780 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2803,Z7380,Z2803,Z2803⟩⟩,⟨⟨Z901,Z4200,Z901,Z901⟩,⟨(R u29 Z1554 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2300 45),(R (R Z6462 u24 24) u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u124 124),(R Z7656 u24 24),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),Z7698,(R u65 Z23 65)⟩,⟨(R Z960 u20 20),Z4318,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5277 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),Z6682,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z258,Z3456,Z258,Z258⟩,⟨Z1141,(R (R Z4542 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1834,Z5523,Z1834,Z1834⟩,⟨(R u113 Z2517 113),(R Z6905 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3688,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1329,(R Z4769 u72 72),Z1329,Z1329⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨(R u113 Z2708 113),Z7212,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3992 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2214,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2214,Z2214⟩,⟨Z2870,(R Z7540 u40 40),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u127 Z3294 127) 128),(R Z7733 u40 40),(R u1 Z40 1)⟩,⟨(R u84 Z1022 84),(R (R Z4359 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,(R Z6772 u68 68),Z2381,Z2381⟩⟩,⟨⟨Z292,Z3503,Z292,Z292⟩,⟨(R Z1172 u24 24),(R (R Z4612 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1868 u68 68),(R (R Z5556 u60 60) u124 124),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2549 113),Z6985,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z505,Z3760,Z505,Z505⟩,⟨Z1355,(R Z4814 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z5709 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2751,Z7273,Z2751,Z2751⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4040 u60 60) u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,(R (R Z5857 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2889,(R Z7597 u40 40),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,(R Z7770 u40 40),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),Z4422,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6825 u24 24) u68 68),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z319,Z3589,Z319,Z319⟩,⟨Z1198,Z4668,Z1198,Z1198⟩,⟨(R Z1948 u40 40),(R (R Z5595 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2586 49),Z7101,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z554,Z3821,Z554,Z554⟩,⟨Z1385,(R Z4842 u72 72),Z1385,Z1385⟩,⟨Z2164,(R (R Z5744 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2779,Z7344,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4175,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2269,(R Z6186 u24 24),Z2269,Z2269⟩,⟨(R Z2970 u60 60),(R Z7638 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3385,(R Z7813 u40 40),(R u12 Z152 12)⟩,⟨(R Z1118 u24 24),Z4498,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1801,(R Z5482 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2493 49),(R Z6850 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3641,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1266 29),Z4716,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,(R Z5628 u103 103),Z1969,Z1969⟩,⟨Z2628,(R Z7137 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z575 12),Z3861,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1408,(R (R Z4876 u72 72) u103 103),Z1408,Z1408⟩,⟨Z2184,(R Z5790 u103 103),Z2184,Z2184⟩,⟨Z2817,(R Z7489 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u84 Z920 84),Z4219,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2304 45),(R Z6478 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7661 u24 24) u40 40),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3183,(R Z7705 u40 40),(R u65 Z27 65)⟩,⟨(R u84 Z969 84),Z4332,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1640 80),(R Z5287 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2337 45),(R (R Z6736 u24 24) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z262,Z3463,Z262,Z262⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨Z1846,(R (R Z5529 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2521 113),(R Z6951 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3718,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1337,(R (R Z4776 u72 72) u103 103),Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5685 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7230 u24 24) u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4006 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z5109,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2220,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2220,Z2220⟩,⟨(R u128 Z2874 128),(R Z7544 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3304 128),(R Z7741 u40 40),(R u1 Z44 1)⟩,⟨(R u84 Z1030 84),Z4376,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6798 u40 40) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3528,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1178,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1178,Z1178⟩,⟨(R u45 Z1873 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2553 113),Z7017,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3764,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1359,(R Z4820 u72 72),Z1359,Z1359⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2764,Z7285,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z757 80),Z4123,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5143,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2240,(R (R Z5866 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u113 Z2927 113),(R Z7609 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R Z7774 u40 40),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4444,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6830 u68 68),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z326,Z3613,Z326,Z326⟩,⟨Z1229,(R (R Z4684 u60 60) u124 124),Z1229,Z1229⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R u49 Z2590 49),(R Z7111 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,Z3829,Z558,Z558⟩,⟨Z1393,(R Z4850 u72 72),Z1393,Z1393⟩,⟨Z2171,Z5756,Z2171,Z2171⟩,⟨Z2783,Z7351,Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4180 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5176,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2290 u76 76),(R Z6354 u24 24),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2989,(R Z7643 u24 24),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3397,Z7824,(R u1 Z195 1)⟩,⟨Z1124,Z4506,Z1124,Z1124⟩,⟨(R Z1814 u103 103),Z5488,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),(R (R Z6858 u40 40) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R Z4751 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z5635 u60 60) u124 124),Z1974,Z1974⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7147 u40 40),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z585 12),Z3874,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1412,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1412,Z1412⟩,⟨Z2188,(R (R Z5799 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u127 Z2828 127),(R Z7503 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u84 Z924 84),Z4227,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),(R Z6538 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3025 u63 63),(R (R Z7665 u24 24) u40 40),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u127 Z3243 127) 128),(R Z7709 u40 40),(R u65 Z31 65)⟩,⟨Z979,(R Z4340 u103 103),Z979,Z979⟩,⟨(R u80 Z1649 80),Z5292,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2357 109),(R Z6753 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z269,Z3488,Z269,Z269⟩,⟨Z1160,(R (R Z4580 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1852,Z5537,Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R (R Z6974 u24 24) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z476,Z3726,Z476,Z476⟩,⟨Z1344,(R Z4799 u72 72),Z1344,Z1344⟩,⟨(R Z2082 u72 72),Z5693,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2736,(R Z7240 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4018 u72 72) u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1480 29),Z5113,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2225,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨Z2878,Z7552,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R Z3316 u124 124) 128),(R Z7745 u40 40),(R u65 Z68 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4394,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1735,(R (R Z5428 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u109 Z2409 109),(R Z6813 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z303,Z3540,Z303,Z303⟩,⟨Z1184,(R Z4643 u103 103),Z1184,Z1184⟩,⟨(R u109 Z1917 109),Z5572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),(R Z7045 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3773,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1369,(R Z4827 u72 72),Z1369,Z1369⟩,⟨Z2151,(R Z5727 u103 103),Z2151,Z2151⟩,⟨Z2771,(R Z7324 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z806 80),Z4146,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1503 29),(R Z5157 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2246 12),(R (R Z5998 u40 40) u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),Z7614,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z7794,(R u65 Z126 65)⟩,⟨Z1091,(R (R Z4458 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1765,(R (R Z5461 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u80 Z2476 80),(R Z6839 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3617,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1236,(R (R Z4700 u60 60) u124 124),Z1236,Z1236⟩,⟨Z1961,Z5612,Z1961,Z1961⟩,⟨(R u113 Z2604 113),(R Z7115 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3847,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1400,(R Z4857 u72 72),Z1400,Z1400⟩,⟨Z2175,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2175,Z2175⟩,⟨Z2787,(R Z7370 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4194,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6450 u24 24),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),(R (R Z7652 u24 24) u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3405,Z7835,(R u65 Z227 65)⟩,⟨Z1133,Z4527,Z1133,Z1133⟩,⟨Z1820,(R (R Z5496 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z6863 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3660,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z4756 u72 72),Z1307,Z1307⟩,⟨Z1990,(R (R Z5647 u60 60) u124 124),Z1990,Z1990⟩,⟨Z2666,Z7165,Z2666,Z2666⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3878,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1419 12),(R Z4896 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2198,Z5807,Z2198,Z2198⟩,⟨Z2841,(R Z7507 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z929,Z4240,Z929,Z929⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5243,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3042 127),(R Z7671 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3115 29) 45),(R Z7689 u40 40),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),Z4247,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5255 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6630,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z247,Z3452,Z247,Z247⟩,⟨Z1138,Z4538,Z1138,Z1138⟩,⟨Z1828,(R (R Z5506 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2514 113),(R Z6875 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R Z4764 u72 72),Z1323,Z1323⟩,⟨(R Z2001 u40 40),(R (R Z5660 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2681,(R Z7203 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3982 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),Z5071,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2210,(R (R Z5814 u60 60) u124 124),Z2210,Z2210⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7523 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3263 u125 125) 127),Z7715,(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z4356,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z6767 u24 24) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨(R Z1169 u24 24),Z4608,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R (R Z5548 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u49 Z2530 49),Z6982,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3756,Z502,Z502⟩,⟨Z1350,(R Z4809 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2110 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2748,(R Z7257 u40 40),Z2748,Z2748⟩⟩,⟨⟨Z724,(R Z4035 u72 72),Z724,Z724⟩,⟨(R u93 Z1487 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2233,Z5848,Z2233,Z2233⟩,⟨(R u128 Z2884 128),(R Z7571 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z7754,Z88⟩,⟨(R u29 Z1044 29),(R (R Z4411 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6822 u24 24) u68 68),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z309,Z3572,Z309,Z309⟩,⟨Z1195,(R (R Z4663 u60 60) u124 124),Z1195,Z1195⟩,⟨(R Z1945 u40 40),(R (R Z5581 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2577 49),(R Z7087 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3799,Z531,Z531⟩,⟨Z1381,(R Z4836 u72 72),Z1381,Z1381⟩,⟨Z2158,(R (R Z5735 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2776,(R Z7336 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4160 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5165 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2257 12),(R Z6070 u40 40),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2964,(R (R Z7635 u24 24) u40 40),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3373,(R Z7803 u40 40),(R Z139 u68 68)⟩,⟨Z1114,(R Z4482 u103 103),Z1114,Z1114⟩,⟨Z1791,(R (R Z5478 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6845 u68 68),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z354,Z3633,Z354,Z354⟩,⟨Z1254,(R (R Z4711 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1966,(R (R Z5622 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z7121,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3855,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1405,(R Z4872 u72 72),Z1405,Z1405⟩,⟨Z2180,Z5781,Z2180,Z2180⟩,⟨Z2806,Z7383,Z2806,Z2806⟩⟩,⟨⟨(R Z906 u20 20),Z4206,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5218,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2301 45),(R Z6466 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z7657 u24 24),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),Z7699,(R u65 Z24 65)⟩,⟨Z962,Z4322,Z962,Z962⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5279,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z6683,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z259,Z3458,Z259,Z259⟩,⟨Z1142,(R (R Z4543 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1838,(R Z5524 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2518 113),(R Z6920 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3708,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1330,(R Z4770 u72 72),Z1330,Z1330⟩,⟨Z2068,(R (R Z5677 u60 60) u124 124),Z2068,Z2068⟩,⟨(R u113 Z2713 113),Z7224,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z671,(R Z3994 u72 72),Z671,Z671⟩,⟨(R u29 Z1471 29),Z5096,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,(R Z5821 u103 103),Z2217,Z2217⟩,⟨(R u128 Z2871 128),(R Z7541 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u127 Z3298 127) 128),Z7734,(R u1 Z41 1)⟩,⟨(R u84 Z1024 84),(R (R Z4360 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R Z6774 u68 68),Z2382,Z2382⟩⟩,⟨⟨Z293,Z3505,Z293,Z293⟩,⟨(R Z1173 u24 24),Z4616,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1869 u68 68),(R Z5560 u103 103),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2550 113),(R Z7009 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3761,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1356,(R Z4815 u72 72),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2754,Z7275,Z2754,Z2754⟩⟩,⟨⟨(R Z748 u16 16),(R Z4042 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5136,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2237,(R (R Z5860 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2893,(R Z7605 u40 40),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3331,(R Z7771 u40 40),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z4426,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1756,(R (R Z5451 u60 60) u124 124),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6826 u24 24) u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3591,Z320,Z320⟩,⟨Z1199,Z4678,Z1199,Z1199⟩,⟨(R Z1950 u40 40),Z5599,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2587 49),(R Z7107 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,⟨Z1389,(R Z4845 u72 72),Z1389,Z1389⟩,⟨Z2165,Z5745,Z2165,Z2165⟩,⟨Z2780,(R Z7345 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4176,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5170 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2270,Z6189,Z2270,Z2270⟩,⟨Z2978,(R Z7639 u24 24),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3392,Z7818,(R u12 Z156 12)⟩,⟨(R Z1119 u24 24),(R (R Z4502 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1811,(R Z5484 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2494 49),(R Z6853 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3642,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1281 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1971,Z1971⟩,⟨(R Z2649 u60 60),Z7143,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z3866,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1409,(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),Z1409,Z1409⟩,⟨Z2185,(R Z5792 u103 103),Z2185,Z2185⟩,⟨(R u127 Z2818 127),(R Z7493 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u84 Z921 84),Z4220,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2306 45),(R Z6482 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7662 u24 24) u40 40),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3195 128),(R Z7706 u40 40),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),Z4334,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5288 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2338 45),(R (R Z6740 u40 40) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3464,Z263,Z263⟩,⟨Z1146,Z4576,Z1146,Z1146⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨Z2522,(R Z6959 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R u12 Z471 12),Z3719,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1341,(R Z4780 u72 72),Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),Z5688,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2726 113),(R Z7231 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4012 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),Z5110,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2222,(R Z5830 u103 103),Z2222,Z2222⟩,⟨(R u128 Z2875 128),Z7546,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3305 128),(R Z7742 u40 40),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),Z4378,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R u45 Z2393 45),(R Z6801 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3531,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1179,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1179,Z1179⟩,⟨(R u45 Z1879 45),(R Z5564 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2554 113),Z7022,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3765,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1360,(R Z4822 u72 72),Z1360,Z1360⟩,⟨Z2144,Z5721,Z2144,Z2144⟩,⟨Z2768,Z7290,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z758 80),Z4132,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,(R (R Z5145 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2241,(R (R Z5869 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u113 Z2928 113),(R Z7610 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,Z7776,(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4446,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,(R Z5456 u103 103),Z1761,Z1761⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6831 u40 40) u68 68),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z340,Z3614,Z340,Z340⟩,⟨Z1231,Z4688,Z1231,Z1231⟩,⟨Z1956,Z5604,Z1956,Z1956⟩,⟨(R u49 Z2591 49),(R Z7112 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3830,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1394,(R (R Z4851 u72 72) u103 103),Z1394,Z1394⟩,⟨Z2172,(R (R Z5758 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2784,(R Z7354 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4182,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5179,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6370 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2990,(R (R Z7644 u24 24) u40 40),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z218,Z3399,Z7825,Z218⟩,⟨Z1125,Z4520,Z1125,Z1125⟩,⟨Z1815,(R (R Z5491 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R (R Z6859 u40 40) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3649,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1293 93),(R Z4753 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z5640 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2660,(R Z7148 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3875,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1413,(R Z4887 u72 72),Z1413,Z1413⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R u127 Z2831 127),(R (R Z7504 u24 24) u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u84 Z925 84),Z4234,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5233,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2315 109),Z6541,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3037 127),(R Z7667 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u127 Z3244 127) 128),(R Z7710 u40 40),(R u65 Z32 65)⟩,⟨Z980,Z4344,Z980,Z980⟩,⟨(R u128 Z1650 128),(R (R Z5295 u60 60) u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2359 109),(R (R Z6756 u40 40) u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z270,Z3489,Z270,Z270⟩,⟨Z1161,Z4584,Z1161,Z1161⟩,⟨Z1855,Z5538,Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R Z6975 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3729,Z478,Z478⟩,⟨Z1345,(R Z4800 u72 72),Z1345,Z1345⟩,⟨Z2083,(R (R Z5695 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2737,Z7241,Z2737,Z2737⟩⟩,⟨⟨(R u80 Z711 80),(R Z4024 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1483 29),Z5118,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2229,(R (R Z5840 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u128 Z2880 128),Z7559,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R Z7746 u40 40),(R u65 Z69 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4400,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1736,Z5429,Z1736,Z1736⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6818 u24 24) u68 68),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z304,Z3542,Z304,Z304⟩,⟨Z1186,(R Z4644 u103 103),Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z5573,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7056 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3774,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1370,(R (R Z4830 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2152,(R Z5728 u103 103),Z2152,Z2152⟩,⟨Z2772,(R Z7332 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z807 80),Z4148,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1504 29),Z5159,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2249 12),(R Z6002 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2942 u125 125),Z7618,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R Z7797 u40 40),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z4459 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1770,(R (R Z5470 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6840 u40 40) u68 68),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3618,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1238 84),Z4702,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1962,(R (R Z5614 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2605 113),(R Z7116 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3848,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1401,(R Z4863 u72 72),Z1401,Z1401⟩,⟨Z2176,(R Z5766 u103 103),Z2176,Z2176⟩,⟨Z2791,(R Z7372 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4195,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5185,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2297 45),(R Z6451 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2994 u124 124),(R Z7653 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3433,Z7844,(R u65 Z232 65)⟩,⟨Z1134,Z4531,Z1134,Z1134⟩,⟨Z1821,Z5499,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z6864 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R Z4757 u72 72),Z1315,Z1315⟩,⟨Z1995,(R (R Z5650 u60 60) u124 124),Z1995,Z1995⟩,⟨(R u84 Z2667 84),(R Z7176 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3879,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1425 12),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2199,(R (R Z5808 u60 60) u124 124),Z2199,Z2199⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7508 u24 24),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z934,(R (R Z4242 u60 60) u124 124),Z934,Z934⟩,⟨(R u93 Z1593 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3043 127),(R Z7679 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3125 29) 45),Z7691,(R u65 Z21 65)⟩,⟨(R Z958 u20 20),Z4248,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5265 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2330 45),Z6634,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z249,Z3454,Z249,Z249⟩,⟨Z1139,Z4540,Z1139,Z1139⟩,⟨Z1832,Z5515,Z1832,Z1832⟩,⟨(R u113 Z2515 113),(R Z6876 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3682,Z455,Z455⟩,⟨Z1327,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1327,Z1327⟩,⟨(R Z2002 u40 40),(R (R Z5669 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2682 49),Z7204,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3983 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5088,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2211,(R Z5817 u103 103),Z2211,Z2211⟩,⟨Z2867,(R Z7531 u40 40),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u127 Z3292 127) 128),Z7716,(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R (R Z4357 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6768 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3500,Z290,Z290⟩,⟨(R Z1170 u24 24),(R (R Z4610 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1866 u68 68),Z5552,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2531 49),Z6983,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨Z1353,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2749,(R Z7265 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5125,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2234,(R (R Z5850 u60 60) u124 124),Z2234,Z2234⟩,⟨Z2885,(R Z7580 u40 40),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z7761,(R u1 Z89 1)⟩,⟨(R u29 Z1050 29),(R (R Z4412 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1752,(R Z5446 u103 103),Z1752,Z1752⟩,⟨Z2435,(R (R Z6823 u24 24) u68 68),Z2435,Z2435⟩⟩,⟨⟨Z310,Z3575,Z310,Z310⟩,⟨Z1196,(R (R Z4664 u60 60) u124 124),Z1196,Z1196⟩,⟨(R Z1946 u40 40),(R (R Z5584 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2578 49),(R Z7095 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,Z3800,Z550,Z550⟩,⟨Z1383,(R Z4838 u72 72),Z1383,Z1383⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨Z2777,(R Z7338 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4162,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5166 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2260 12),(R Z6122 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2965,(R Z7636 u24 24),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3382,(R Z7809 u40 40),(R u12 Z146 12)⟩,⟨(R Z1116 u24 24),Z4494,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R (R Z6848 u40 40) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3637,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z4712 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5623,Z1967,Z1967⟩,⟨(R u113 Z2616 113),(R Z7129 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z573 12),Z3856,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1406,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1406,Z1406⟩,⟨Z2182,(R (R Z5783 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2809 u63 63),Z7390,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z907 u20 20),Z4207,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),(R Z6470 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3015,(R Z7658 u24 24),Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3181 u64 64),Z7702,(R u65 Z25 65)⟩,⟨(R u84 Z967 84),Z4326,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z6719 u24 24) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z260,Z3460,Z260,Z260⟩,⟨Z1143,(R (R Z4544 u60 60) u124 124),Z1143,Z1143⟩,⟨(R Z1840 u40 40),Z5525,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2519 113),(R Z6947 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3710,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1335,(R Z4771 u72 72),Z1335,Z1335⟩,⟨Z2070,(R Z5682 u103 103),Z2070,Z2070⟩,⟨(R u113 Z2714 113),(R Z7227 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z3996 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),Z5097,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2218,(R Z5824 u103 103),Z2218,Z2218⟩,⟨Z2872,(R Z7542 u40 40),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u127 Z3299 127) 128),Z7735,(R u1 Z42 1)⟩,⟨(R u84 Z1026 84),Z4362,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5419,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z6794 u24 24) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3506,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1175,(R Z4624 u103 103),Z1175,Z1175⟩,⟨(R Z1870 u68 68),(R Z5561 u103 103),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2551 113),(R Z7011 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3762,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1357,(R (R Z4818 u72 72) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z5715,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2762,Z7278,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z755 80),(R Z4043 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1494 93),Z5139,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2238,(R (R Z5863 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u49 Z2895 49),(R Z7607 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R Z7772 u40 40),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4436,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1757,Z5452,Z1757,Z1757⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6827 u24 24) u68 68),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z321,Z3593,Z321,Z321⟩,⟨Z1200,(R (R Z4682 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1951,(R Z5600 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2588 49),(R Z7109 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z3826,Z556,Z556⟩,⟨Z1390,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1390,Z1390⟩,⟨Z2166,(R (R Z5747 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2781,Z7346,Z2781,Z2781⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4178 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5173,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,Z6191,Z2273,Z2273⟩,⟨Z2979,(R Z7640 u24 24),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3393,Z7819,(R u12 Z159 12)⟩,⟨(R Z1121 u24 24),(R (R Z4503 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1812 u103 103),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2496 49),(R (R Z6856 u40 40) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3644,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R Z5630 u103 103),Z1972,Z1972⟩,⟨(R Z2651 u20 20),(R Z7145 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z580 12),Z3868,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1410,(R (R Z4881 u72 72) u103 103),Z1410,Z1410⟩,⟨Z2186,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2186,Z2186⟩,⟨Z2820,(R Z7501 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u84 Z922 84),(R Z4222 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5230,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2312 45),(R Z6486 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),(R (R Z7663 u24 24) u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3209 u125 125),(R Z7707 u40 40),(R u65 Z29 65)⟩,⟨(R u84 Z971 84),Z4336,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1646 80),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2339 45),(R Z6748 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z267,Z3465,Z267,Z267⟩,⟨Z1147,(R (R Z4578 u60 60) u124 124),Z1147,Z1147⟩,⟨Z1849,Z5533,Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z6971 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3722,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1342,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1342,Z1342⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5690 u60 60) u124 124),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2731 u125 125),(R Z7233 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4015 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),Z5111,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2223,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2223,Z2223⟩,⟨Z2876,Z7547,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3306 128),(R Z7743 u40 40),(R u65 Z66 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4390 u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R (R Z6806 u24 24) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3534,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1180,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z5566,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z7029,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨Z1362,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1362,Z1362⟩,⟨Z2145,(R (R Z5722 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2769,(R Z7308 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z759 80),Z4134,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,(R (R Z5982 u24 24) u68 68),Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,Z7779,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4451,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z5459,Z1762,Z1762⟩,⟨(R u128 Z2473 128),(R Z6832 u68 68),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z343,Z3615,Z343,Z343⟩,⟨(R u84 Z1232 84),(R (R Z4698 u60 60) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1957,(R (R Z5605 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2602 113),(R Z7113 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3832,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1395,(R Z4855 u72 72),Z1395,Z1395⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨Z2785,(R Z7362 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4183,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6402 u24 24),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2991,(R Z7645 u24 24),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3401,Z7830,(R u65 Z221 65)⟩,⟨Z1127,(R Z4522 u103 103),Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5492,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z6860 u40 40) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3651,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1299 93),(R Z4754 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R (R Z5644 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u84 Z2661 84),(R Z7150 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3876,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1414,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1414,Z1414⟩,⟨Z2191,Z5803,Z2191,Z2191⟩,⟨(R Z2836 u103 103),(R Z7505 u24 24),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z926,Z4236,Z926,Z926⟩,⟨(R u93 Z1590 93),(R Z5239 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),Z6543,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3038 127),(R Z7668 u24 24),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u128 (R u127 Z3245 127) 128),Z7712,(R u65 Z34 65)⟩,⟨Z981,Z4346,Z981,Z981⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5298,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2360 109),(R Z6757 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z272,Z3493,Z272,Z272⟩,⟨Z1165,Z4596,Z1165,Z1165⟩,⟨Z1856,(R (R Z5539 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R Z6977 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z491,Z3733,Z491,Z491⟩,⟨Z1346,(R Z4802 u72 72),Z1346,Z1346⟩,⟨(R u45 Z2084 45),Z5698,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2742,Z7245,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z712 80),(R Z4030 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1484 93),(R Z5119 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,(R (R Z5844 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u128 Z2881 128),(R Z7567 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,Z7748,(R u65 Z70 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4402,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1737,Z5438,Z1737,Z1737⟩,⟨(R u109 Z2412 109),(R (R Z6819 u24 24) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z306,Z3543,Z306,Z306⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨Z1924,(R (R Z5574 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2574,(R Z7060 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z518 12),Z3793,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1374,(R Z4831 u72 72),Z1374,Z1374⟩,⟨Z2154,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2154,Z2154⟩,⟨Z2773,(R Z7333 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z813 80),Z4155,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1505 29),Z5161,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2251 12),(R Z6006 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,Z7625,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R Z7798 u40 40),(R u65 Z128 65)⟩,⟨Z1101,(R (R Z4460 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1784,Z5471,Z1784,Z1784⟩,⟨(R u128 Z2478 128),(R Z6841 u68 68),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3619,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1240 84),Z4703,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R u113 Z2612 113),Z7118,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,Z3850,Z564,Z564⟩,⟨Z1402,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1402,Z1402⟩,⟨Z2177,(R (R Z5771 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2793,(R Z7375 u40 40),Z2793,Z2793⟩⟩,⟨⟨Z883,Z4196,Z883,Z883⟩,⟨Z1552,(R (R Z5187 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u45 Z2298 45),(R Z6454 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u124 124),(R Z7654 u24 24),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3434,Z7846,(R u65 Z233 65)⟩,⟨Z1135,Z4534,Z1135,Z1135⟩,⟨Z1822,(R (R Z5500 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6865 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3675,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R (R Z4760 u72 72) u103 103),Z1316,Z1316⟩,⟨Z1996,Z5653,Z1996,Z1996⟩,⟨(R u84 Z2670 84),Z7177,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3881,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z4899 u72 72),Z1440,Z1440⟩,⟨Z2203,Z5809,Z2203,Z2203⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7509 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4243 u60 60) u124 124),Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5245,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2322 109),(R Z6602 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3044 127),(R Z7680 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38570 ok38570)
