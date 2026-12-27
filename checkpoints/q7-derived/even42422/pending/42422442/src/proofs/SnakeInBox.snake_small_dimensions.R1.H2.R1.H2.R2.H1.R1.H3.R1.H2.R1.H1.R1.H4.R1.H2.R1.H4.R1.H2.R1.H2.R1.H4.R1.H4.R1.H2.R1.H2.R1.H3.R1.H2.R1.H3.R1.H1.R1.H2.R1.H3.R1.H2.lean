import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s30617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819741998096760862) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 9297933724652820332584) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 9371864833728054919240) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 8560181037701221892104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 1135017065582231619) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 9297978762848117375020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809366) (lf 138552827412566) (lf 122060220809366) (lf 122060220809366)) (node (lf 140754200461544) (lf 1153030365788028942) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 29139004465171) (lf 7822239228152575868956) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 918829986730311726) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523620447) (lf 137998239203342) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 140748628885542) (lf 3277077) (lf 3277077))) (node (node (lf 10671546511) (lf 7379481342685233922078) (lf 10671546511) (lf 10671546511)) (node (lf 15369674953) (lf 1144014369366474806) (lf 15369674953) (lf 15369674953)) (node (lf 7449927751) (lf 140754334302278) (lf 7449927751) (lf 7449927751)) (lf 3318163))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 9150404808059149271080) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 138551887888456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 1152999579327774732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049483) (lf 139646433083459) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 7822338316140471222316) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248285167688) (lf 698140414741495816) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 114852565098911132447113276) (lf 7674584207470803320854) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117110136348821) (lf 109961632350236) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 136351119769646) (lf 2056383) (lf 2056383)) (node (lf 6510338129) (lf 1130537656821645332) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 129750291808312) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 7527091324072197799966) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1144014369366589494) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757367775272) (lf 1130537662727225452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178861))) (node (node (node (lf 1351813) (lf 12080021539) (lf 1351813) (lf 1351813)) (node (lf 4094009357) (lf 11274928168) (lf 4094009357) (lf 4094009357)) (node (lf 123159329734856) (lf 136353133035596) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664330421) (lf 1153055654421626892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5301854223) (lf 16912449603) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573461) (lf 117659287601196) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 1153061709118554302) (lf 1153049058022850582) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 7822320306140008218676) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 1153055658985029712) (lf 3359035) (lf 3359035))) (node (node (lf 8412526037914533249156) (lf 7822338308443889827870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416009) (lf 13422362688) (lf 5436416009) (lf 5436416009)) (node (lf 7315742763) (lf 5534662808028219293704) (lf 7315742763) (lf 7315742763)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 10939383872) (lf 10134610055) (lf 10134610055)) (node (lf 7449468971) (lf 95669054717996) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 17046683726) (lf 14295916693) (lf 14295916693)) (node (lf 113039213253971786519461942) (lf 8560027918612425900046) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 663567) (lf 9150341751067296202780) (lf 663567) (lf 663567)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 936833944040112140) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 9150341752166807830558) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 9298113875234985246772) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 137999850324006) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1008922871206674496) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 7305649318299359805448) (lf 130307497500845) (lf 130307497500845)) (lf 734173611149213724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900806791725080606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 95668786282536) (lf 3825541129) (lf 3825541129)) (node (lf 15906480269) (lf 1135017065582280776) (lf 15906480269) (lf 15906480269)) (node (lf 7986913395) (lf 936823497203253256) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 13691543628) (lf 5033517067) (lf 5033517067)) (node (lf 4362461225) (lf 954857684640202796) (lf 4362461225) (lf 4362461225)) (node (lf 6510272597) (lf 138553498501216) (lf 6510272597) (lf 6510272597)) (node (lf 140754200461544) (lf 1044913186795225102) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12147925139) (lf 9150404801462079504412) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 963865983540903982) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8707908129171172032550) (lf 3375389) (lf 3375389))) (node (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369674885) (lf 9150485880549023481910) (lf 15369674885) (lf 15369674885)) (node (lf 6912794663) (lf 1130533262801600592) (lf 6912794663) (lf 6912794663)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 94568939257900) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1116985074618204200) (lf 11745468587) (lf 11745468587)) (node (lf 5436465225) (lf 954875276826361932) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320629) (lf 738667308461096972) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479093893) (lf 1117009263874179139) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 9371864818334892130348) (lf 64325255864371) (lf 64325255864371)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 1153011674626949142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256632915856606773254) (lf 112160655638556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 819754093462863924) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 8560226107782356140102) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 86866653610014) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117661167575174) (lf 9298113876334496874550) (lf 117661167575174) (lf 117661167575174)) (node (lf 128108608430249) (lf 1130537662861443182) (lf 128108608430249) (lf 128108608430249)) (lf 3244399))) (node (node (node (lf 2617319431) (lf 100066497396790) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 9298113868637915480104) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 9372062994310682837068) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 7674512145478718750734) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96217938911367) (lf 1144050653250650179) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 137997837058056) (lf 1728667) (lf 1728667)) (node (lf 141304359002361) (lf 140747555651606) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130531060825522212) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 1099005860347019368) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952419553314) (lf 9298077834343338311710) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512009) (lf 112155421147200) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 7305550239107557474312) (lf 15906726059) (lf 15906726059)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 117653516083264) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 810742496161595436) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653364884) (lf 9371909876321398472788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440393833) (lf 747675607227482126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 663561) (lf 94568469331996) (lf 663561) (lf 663561)) (node (lf 104465887019174) (lf 918829986595995694) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101305037) (lf 1130533258238197772) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 8707800041680603316260) (lf 3482023) (lf 3482023))) (node (node (lf 10478164980977407000588) (lf 7379472335485979164702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 9150593965840568942644) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 138004279394360) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 2751782949) (lf 136350046027806) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493458444) (lf 1144030862041055296) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1067481769849749676) (lf 747672308692598792) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 89620667170844)))) (node (node (node (node (lf 1335429) (lf 954852741804097566) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8264952085320225423400) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806791) (lf 9298113886230101524552) (lf 61028331806791) (lf 61028331806791)) (node (lf 1126034063570387122) (lf 9003074032256896827400) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 13624270987) (lf 1144026463994478659) (lf 13624270987) (lf 13624270987)) (node (lf 532525) (lf 1116987273641459756) (lf 532525) (lf 532525)) (node (lf 8120967255) (lf 139654620758136) (lf 8120967255) (lf 8120967255)) (node (lf 2089211) (lf 7674584206371291693076) (lf 2089211) (lf 2089211))) (node (node (lf 10537312389) (lf 918820090991345692) (lf 10537312389) (lf 10537312389)) (node (lf 1564861) (lf 116559910174766) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 140747891392526) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 108859570569272) (lf 3490077) (lf 3490077))) (node (node (lf 1843359) (lf 6715425577628246376478) (lf 1843359) (lf 1843359)) (node (lf 125358554284164) (lf 7896125297933001785398) (lf 125358554284164) (lf 125358554284164)) (node (lf 16040911047) (lf 140751448006736) (lf 16040911047) (lf 16040911047)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 954857684640227372) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 7896107275837910876200) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 1144026463994495052) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 936825693676175372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918820095354028164) (lf 15033720928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1116987273641574444) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 891797947497889800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 936831191234314262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 1116978477548552220) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 900818886352961588) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 1130534358420930582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 1153051260267364422) (lf 3195179) (lf 3195179))) (node (node (lf 95119098552453) (lf 1116979577060065310) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 5239505895649074839560) (lf 136904835670185) (lf 136904835670185)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (node (lf 846771849111306380) (lf 123156577386536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 1135023662652096590) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511255) (lf 7305586271203111387150) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95668115988618) (lf 9150296715071022415900) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098977826827436180) (lf 810743595673223214) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525)) (node (lf 1157564759124410592) (lf 8560036937906308562980) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10134659209) (lf 9372080982320913285148) (lf 10134659209) (lf 10134659209)) (node (lf 1135011022027194524) (lf 112162266251316) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1089999768121016482) (lf 1130537657895387172) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162439) (lf 1099008059370274924) (lf 3162439) (lf 3162439))) (node (node (lf 96218610196615) (lf 10603839518) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 1135019264605519936) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 1152999579059339272) (lf 1941613) (lf 1941613)) (lf 3539325))) (node (node (node (lf 4899282953) (lf 136347495456832) (lf 4899282953) (lf 4899282953)) (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 7986667543) (lf 138552693194836) (lf 7986667543) (lf 7986667543)) (node (lf 66528440295481) (lf 747675611388231694) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 7527055294175667142684) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1116988373153087534) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 698140415144149006) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1153035864822644772) (lf 3178761) (lf 3178761))) (node (node (lf 10537312397) (lf 8264916051025648255006) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 16845291576) (lf 16443547813) (lf 16443547813)) (lf 3178841)) (node (node (lf 3825541159) (lf 9372062969021915398174) (lf 3825541159) (lf 3825541159)) (node (lf 14027432139) (lf 1117015860944044096) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324303) (lf 8707610875103090622472) (lf 69826438324303) (lf 69826438324303)) (lf 85767142006812)))) (node (node (node (node (lf 1204363) (lf 1116979577060089886) (lf 1204363) (lf 1204363)) (node (lf 92919873962120) (lf 819747496393097256) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197523471) (lf 9298122893429356281928) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867061) (lf 140746616127496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020136461) (lf 1335374) (lf 3020136461) (lf 3020136461)) (node (lf 12282405043) (lf 7896107278036934131756) (lf 12282405043) (lf 12282405043)) (node (lf 8120868937) (lf 1130480481410842632) (lf 8120868937) (lf 8120868937)) (node (lf 14020088513050675347548) (lf 1062930883839623188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295408773) (lf 1116978477548437532) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 117659421818926) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 140751447654456) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 98966650126366) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 954863182198456374) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 1130537662458789992) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 95662008434734) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 918826688195428392) (lf 3020251149) (lf 3020251149)) (node (lf 123159329734856) (lf 9371900864724097204300) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205941) (lf 936825696226508812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1153030366324899862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429708439) (lf 9298113862040845713436) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 12080119860) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 140754333909014) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 1044949470678941776) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 109961766567966) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 918844280247222336) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 7674476113383164837896) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228023))) (node (node (node (lf 9597689991) (lf 1144014369366499382) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 139649252048936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241820693) (lf 1144031961552699470) (lf 6241820693) (lf 6241820693)) (node (lf 69826975260727) (lf 6125057700878335901710) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 122893) (lf 756690503600504860) (lf 122893) (lf 122893)) (node (lf 34638441930775) (lf 7379517380278345973806) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 141304291852512) (lf 936838887815708708) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 237595) (lf 756691603112132638) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 1116991671688085556) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 127004935774343) (lf 116558836432926) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 136347495546944) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 8707538817509052563464) (lf 139104127639725) (lf 139104127639725)) (lf 3441023))) (node (node (node (lf 11342520453) (lf 109956397858883) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 7822239236948668891180) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 9372081013107238862932) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 1098956382189060110) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161207443) (lf 7379508363183486566428) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 7896107279136445759534) (lf 66524816023607) (lf 66524816023607)) (node (lf 9298167940976408625308) (lf 747682759824424974) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3326217) (lf 140748495175716) (lf 3326217) (lf 3326217))) (node (node (lf 10551816850382935736334) (lf 9371720695450234617886) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 954863182198341686) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079)) (lf 3359067)) (node (node (lf 57728185999399) (lf 774711500119310376) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980237) (lf 1135043453861691456) (lf 13758980237) (lf 13758980237)) (node (lf 13503516619794991923246) (lf 936823494652919816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 756694358199435294))))) (node (node (node (node (node (lf 155653) (lf 89620801388574) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 9371720700947792756776) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 954873077803106376) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 1153030365385375752) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 2885787659) (lf 1144024264971190339) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 900814488306450476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211594469526) (lf 139652339056726) (lf 118211594469526) (lf 118211594469526)) (node (lf 17181909236) (lf 8560226076996030562318) (lf 17181909236) (lf 17181909236))) (node (node (lf 46732801187861) (lf 7896026204447548293148) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023593) (lf 7822338317239982850094) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338079) (lf 891797947900542990) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 8560181054193896308774) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 7527055295275178770462) (lf 14966579351) (lf 14966579351)) (node (lf 14295834757) (lf 900819986267308086) (lf 14295834757) (lf 14295834757)) (node (lf 7449927719) (lf 1044949473161969744) (lf 7449927719) (lf 7449927719)) (lf 3375457))) (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (node (lf 127554691563656) (lf 9371765736944066543656) (lf 127554691563656) (lf 127554691563656)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 666609714423037964) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112710479093899) (lf 963886874261880899) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 1549304248956272712) (lf 1130485978969063432) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141304224719085) (lf 8560027923010472411158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822230220957683957892) (lf 9150485866255372320796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 6510321745) (lf 137998642364436) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 134148338384952) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 8265096208204882935862) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757233557544) (lf 129752774918252) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244397))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 1116985074618318888) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 138552156323916) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 140746884562956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5301985295) (lf 17046986878) (lf 5301985295) (lf 5301985295)) (node (lf 103915996881045) (lf 9150548925446248644652) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 1153061709118423230) (lf 1062931983351250966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 118208171532435) (lf 9150593952646429409308) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 7896107282434980642868) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 936838892849070116) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 140751447965776) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 8265060166213724373022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 1117002666804314176) (lf 7047028745) (lf 7047028745)) (node (lf 7449960523) (lf 6051171642093026263048) (lf 7449960523) (lf 7449960523)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 5235040320) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 9150368781461153497132) (lf 3154436111) (lf 3154436111)) (node (lf 16443482325) (lf 1135043453861691470) (lf 16443482325) (lf 16443482325)) (node (lf 113038991888536552793096246) (lf 8781388847497343172622) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 106505) (lf 9297915703657241051164) (lf 106505) (lf 106505)) (node (lf 93696104730989123407855638) (lf 9150404811357684154414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1044920335097200652) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 8707755005684329529380) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 9371702681051725103134) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 9371900851529957670964) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 9150548917749667250206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 14227767360) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 7674584199774221926408) (lf 139104127393965) (lf 139104127393965)) (lf 774708756574732316)))) (node (node (node (node (lf 1106053) (lf 918823944785068062) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 9297942731852075089960) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 1144024264971239496) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 1153035862943596552) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 13690830915) (lf 9597722763) (lf 9597722763)) (node (lf 385065) (lf 963864884029161516) (lf 385065) (lf 385065)) (node (lf 5839167561) (lf 139653010145376) (lf 5839167561) (lf 5839167561)) (node (lf 1024123) (lf 1062927585304739854) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 9297978754052024352796) (lf 14295408787) (lf 14295408787)) (node (lf 1007677) (lf 11677581358) (lf 1007677) (lf 1007677)) (node (lf 8523604047) (lf 1062934733740933134) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 1153049059096592422) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140077751713934) (lf 9150368773764572102686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125358554317000) (lf 9371846809433940754486) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040927463) (lf 1130537660848177232) (lf 16040927463) (lf 16040927463)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 94568939372588) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 1134999473396121640) (lf 11611234443) (lf 11611234443)) (node (lf 6510223439) (lf 13690847308) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576213) (lf 7305649320498383061004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552835717) (lf 14362001443) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 954857684640317484) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 1130494775062216712) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 747680005273993238) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777031044682629126) (lf 9150503880653881835548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 7896026217641687826484) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 137998776074262) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 1153035867104346182) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 954849988058808350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457260597382) (lf 117659958689846) (lf 126457260597382) (lf 126457260597382)) (node (lf 136904835899593) (lf 138004682162286) (lf 136904835899593) (lf 136904835899593)) (lf 3260783))) (node (node (node (lf 4764803079) (lf 100066497511478) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9371900844932887904296) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 9372081008709192351820) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 6051207674188580175886) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 783713206178758790) (lf 6641539521041959993372) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 139649520484396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 140747891343368) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 747687701855387684) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118209782145159) (lf 139648446742556) (lf 118209782145159) (lf 118209782145159)) (node (lf 12684992669) (lf 9371846808334429126708) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 1153055660595642472) (lf 3506497) (lf 3506497))) (node (node (lf 88859811084653856798556166) (lf 9371864810638310735902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 954875276826345536) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 524323) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 8264952087519248678956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 7305658328797149446158) (lf 8121147509) (lf 8121147509))) (node (node (lf 1225023080049508360) (lf 9150359765465805717532) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 104465887019158) (lf 95662746632238) (lf 104465887019158) (lf 104465887019158)) (node (lf 16980386013) (lf 137998105493516) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 8781587017975575740452) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 774706002561171486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325175) (lf 136351522422836) (lf 17114325175) (lf 17114325175)) (node (lf 1941733) (lf 138004547862584) (lf 1941733) (lf 1941733)) (lf 3539279)) (node (node (lf 31338833174565) (lf 138549069316126) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124497688531386380) (lf 14362001472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1135037413930401964) (lf 7305658325498614562824) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 85766403784732)))) (node (node (node (node (lf 1138823) (lf 963859941058854942) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523106831) (lf 9371900862525073948744) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1062924286769856520) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 116559171977294) (lf 13624500363) (lf 13624500363)) (node (lf 532521) (lf 1135001672419377196) (lf 532521) (lf 532521)) (node (lf 8120885321) (lf 139654889193596) (lf 8120885321) (lf 8120885321)) (node (lf 2056435) (lf 8560027921910960783380) (lf 2056435) (lf 2056435))) (node (node (lf 12147990677) (lf 85767141982236) (lf 12147990677) (lf 12147990677)) (node (lf 1548467) (lf 9150539919346505515054) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 140754333843470) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 1044949469739221048) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 810734798640676894) (lf 1843357) (lf 1843357)) (node (lf 125358554316932) (lf 112162400469046) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040911015) (lf 140754334384208) (lf 16040911015) (lf 16040911015)) (lf 3228003))) (node (node (node (lf 11074084997) (lf 11543085091) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 109962437656616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502292552) (lf 116561923440716) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104933028053) (lf 1044912086343680012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828891447050372) (lf 15033172035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1135001672419491884) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1044917583901818902) (lf 2089087) (lf 2089087))) (node (node (lf 14429642899) (lf 1144000075715428380) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 98961281515572) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130537656955863062) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 140750776877126) (lf 3309867) (lf 3309867))) (node (node (lf 125905692598437) (lf 1134993975837982750) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 136351656640566) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425608) (lf 6051162634893771505672) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277173))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 9150593959243499175976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1089988771796639890) (lf 1144030862041055310) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511223) (lf 7674521152677973508110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95668115988614) (lf 9297870667660967264284) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 7822230230848925761582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749)) (node (lf 141304291885304) (lf 8707610890496253411364) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1237129) (lf 6346436652957855711262) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 137999716106276) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 140753327013996) (lf 3211591) (lf 3211591))) (node (node (lf 127005338443943) (lf 1116979577060179998) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012041) (lf 1144026463994478656) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 8707529810309797806088) (lf 68726792233005) (lf 68726792233005)) (lf 3359103))) (node (node (node (lf 9740205152082650513412) (lf 138546787147840) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 819749694476828716) (lf 131404458746023) (lf 131404458746023)) (node (lf 47834326425623) (lf 139652204838996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147449) (lf 891790796243009550) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013707411) (lf 7822203199355556839452) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 1135002771931004974) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 94568603549726) (lf 14832345229) (lf 14832345229)) (node (lf 1441187619047702584) (lf 900819985864589366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876133) (lf 17181925432) (lf 1876133) (lf 1876133)) (lf 3211609)) (node (node (lf 2751782921) (lf 6641602578033813061672) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 16643981376) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324271) (lf 747672312853348360) (lf 69826438324271) (lf 69826438324271)) (lf 954852741669879836)))) (node (node (node (node (lf 1335435) (lf 1134993975838007326) (lf 1335435) (lf 1335435)) (node (lf 127554691580068) (lf 7822239234749645635624) (lf 127554691580068) (lf 127554691580068)) (node (lf 100948774286038799349235726) (lf 9371909869724328706120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 6051171644292049518604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5167620109) (lf 639043) (lf 5167620109) (lf 5167620109)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 8120967241) (lf 698136016694919176) (lf 8120967241) (lf 8120967241)) (node (lf 14020088513050675347516) (lf 6125057705276382412822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14295670933) (lf 1134992876326354972) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 9298122879135705120814) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 137998641856532) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 1099005860212703288) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 9150395795362336374814) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 12214452278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 138004279509096) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260777))) (node (node (node (lf 1155205) (lf 95662746656814) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 7822338313941447966760) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027423944) (lf 117661435084876) (lf 14027423944) (lf 14027423944)) (node (lf 136905641074869) (lf 1153035863212032012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080497675) (lf 16644333688) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025196665124454420) (lf 9150539918246993887276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 936831193784647702) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282159239) (lf 9371900838335818137628) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 1116991671687970868) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178809) (lf 1153049061915164752) (lf 3178809) (lf 3178809))) (node (node (lf 125906229502117) (lf 9150485867354883948574) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 109956397858880) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129196200) (lf 8559919828922833928200) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 109955995164736) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 9298275998224501112872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852433429) (lf 15033172046) (lf 7852433429) (lf 7852433429)) (node (lf 69826975162455) (lf 738668407972724750) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5435940877) (lf 7527028272577902870556) (lf 5435940877) (lf 5435940877)) (node (lf 31339772698647) (lf 819750794927980590) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 85221546852364) (lf 6241820749) (lf 6241820749)) (node (lf 141304157634784) (lf 1044925280483213348) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 253979) (lf 7379454321087469649950) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 1135006070466002996) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1130517866820010022) (lf 7852630117) (lf 7852630117)) (lf 3293515)) (node (node (lf 100617059360903) (lf 9150539910550412492830) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 138546787237952) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 1153003977105915912) (lf 130307900154029) (lf 130307900154029)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 963880277192015907) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260774) (lf 7896026213243641315372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976533143) (lf 123159664394326) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 78073244876814) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 8264952078723155656732) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 109962840309806) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 1130494775464869902) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 891803990382542886) (lf 3408145) (lf 3408145))) (node (node (lf 10551960965571011592206) (lf 6641611579735509680158) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295867593) (lf 1008906378532094006) (lf 14295867593) (lf 14295867593)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567)) (lf 3391835)) (node (node (lf 57727112241161) (lf 7895981175048344272936) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 1144050653250650176) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 1044909887320424456) (lf 140203773485231) (lf 140203773485231)) (lf 774708756708950046))))) (node (node (node (node (node (lf 155655) (lf 86865915412510) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 6715398561528040243240) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611405) (lf 963880277192065096) (lf 15906611405) (lf 15906611405)) (node (lf 139654017630382) (lf 8560226073697495678984) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5033271307) (lf 112155421147203) (lf 5033271307) (lf 5033271307)) (node (lf 4362461229) (lf 918828887084367916) (lf 4362461229) (lf 4362461229)) (node (lf 122060220711062) (lf 9372062999808240975958) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712106216) (lf 936826795738136590) (lf 16712106216) (lf 16712106216))) (node (node (lf 10182981059645083369476) (lf 8264961085922410414108) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289750364200) (lf 112161863598126) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8560226090190170095654) (lf 3277079) (lf 3277079))) (node (node (lf 12819095695) (lf 783713201815928862) (lf 12819095695) (lf 12819095695)) (node (lf 15369674957) (lf 7896107283534492270646) (lf 15369674957) (lf 15369674957)) (node (lf 7986798663) (lf 1130531063778312272) (lf 7986798663) (lf 7986798663)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008898681950699560) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 9298276015816687157320) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028083) (lf 6051207673089068548108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112711552835723) (lf 14228414548) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 9150503889449974857772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956256328) (lf 738675560167014408) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141304224653533) (lf 8707601875600417259542) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 9371846795140289593372) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 139649654702126) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 140754333892628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 140753863868472) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 9150404802561591132190) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 116560447045686) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 138004547944556) (lf 136904835915977) (lf 136904835915977)) (lf 3162479))) (node (node (node (lf 1006706695) (lf 12080144436) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 1144006672785195048) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 139651667968076) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 6051198666989325418510) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43433863667727) (lf 17046683715) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 123156845821996) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 1098963530357309448) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 1153052356557783062) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145171) (lf 9371954881531346681884) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 936838890701586468) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9003074085033454960744) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1135017065582231616) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 6124958618387998687240) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 116559171977280) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 810742495222071340) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 1144050653250650190) (lf 14832803989) (lf 14832803989)) (node (lf 113039213253971785714155574) (lf 9002749776382260445198) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 5435924489) (lf 6715389547731715719196) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730988573316399126) (lf 9371765740242601426990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 1130531059214909452) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 891802894092255268) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 6420241643651337650206) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 117659824472116) (lf 8523341855) (lf 8523341855)) (node (lf 1908965) (lf 138001997414456) (lf 1908965) (lf 1908965)) (lf 3539277)) (node (node (lf 8486322024707295297670) (lf 9371909846634584522782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128656552321162) (lf 1117009263874179136) (lf 128656552321162) (lf 128656552321162)) (node (lf 1135037413930598604) (lf 8707601867903835865096) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 774704902311346204)))) (node (node (node (node (lf 1138821) (lf 918821190502998046) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 6715425583125804515368) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898132620) (lf 116561655005256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 1117004865827602499) (lf 13624254603) (lf 13624254603)) (node (lf 532527) (lf 1008900880973955116) (lf 532527) (lf 532527)) (node (lf 8120885333) (lf 9298276029010826690656) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 1098956382323769358) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007679) (lf 1116988373153202222) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 1062940779444273190) (lf 3440925) (lf 3440925))) (node (node (lf 1302685) (lf 9297942726354516951070) (lf 1302685) (lf 1302685)) (node (lf 116561924391044) (lf 918834384776822838) (lf 116561924391044) (lf 116561924391044)) (node (lf 15638257863) (lf 138002668896336) (lf 15638257863) (lf 15638257863)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 94563235029036) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1144006672785080360) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 1117004865827618892) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 7674584201973245181964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 1008900880974069804) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007711) (lf 85221278416904) (lf 1007711) (lf 1007711)) (node (lf 9445872513900345000124) (lf 8560036930209727168534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777044238822162438) (lf 9298077833243826683932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 8264961099116549947444) (lf 2056347) (lf 2056347)) (node (lf 15101305041) (lf 1130512368188047382) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 1153049061244076102) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 963857187447767070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 9150548930943806783542) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899561) (lf 140754334679156) (lf 136904835899561) (lf 136904835899561)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 954863187500105782) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 14227767374) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 6124994650483552600078) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86871016292486) (lf 711654507326717980) (lf 86871016292486) (lf 86871016292486)) (node (lf 1098981675319574692) (lf 9372062976718496792620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 140754333794312) (lf 1663131) (lf 1663131)) (node (lf 141304358969569) (lf 7305658340891777351716) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7896026205551422750854) (lf 9298275991627431346204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 918833285265195060) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 140753058578536) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120682653817520134) (lf 954849988058923038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 13690830912) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8559928836122088685576) (lf 16040943787) (lf 16040943787)) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 1335360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 98967589650476) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667591) (lf 9150593983432754987092) (lf 7986667591) (lf 7986667591)) (node (lf 66528440393785) (lf 7674593210272011567118) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1204243) (lf 9371720694350722990108) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 954858784151830574) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832804045) (lf 140754333827084) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9002947946860493013028) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 7822194193255813709854) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 138550545711156) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 138004682096696) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1117010363385823296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 7674593206973476683784) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 918820090991370268)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 819747495453573160) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 117661166649416) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415253) (lf 1153051256106614792) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 117653516173379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1144008871808335916) (lf 1466419) (lf 1466419)) (node (lf 6510256201) (lf 9372081032898448162936) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 1153035863748902932) (lf 2056427) (lf 2056427))) (node (node (lf 14295474325) (lf 954848888547180572) (lf 14295474325) (lf 14295474325)) (node (lf 1548459) (lf 9298113871936450363438) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1130485979774369812) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 1098992666072973368) (lf 3359007) (lf 3359007))) (node (node (lf 15033680028) (lf 7527082316872943042590) (lf 15033680028) (lf 15033680028)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130533264412213352) (lf 15503777959) (lf 15503777959)) (lf 3260771))) (node (node (node (lf 1122437) (lf 11544059948) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 9150539935839179931724) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028021) (lf 1153030365653811212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918828892453707914) (lf 1135030262339436640) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93089501971846011145191444) (lf 1144008871808450604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 936833943771676680) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 82471291387926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546503) (lf 116558702215196) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 954862082686713908) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 137998776582166) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 8707908152260916215888) (lf 3391797) (lf 3391797))) (node (node (lf 99517145063557) (lf 1144001175226941470) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 138550679928886) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 6124949611188743929864) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162487))) (node (node (node (lf 4764917767) (lf 1135007169977540662) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 136350717116456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 14362001486) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 675618017350172686) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 783713206178758790) (lf 6346436651858344083484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 8264952088618760306734) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124410592) (lf 1153012775078117412) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1220745) (lf 6420223629252828135454) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 954862082686828596) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 140754334023716) (lf 7315726437) (lf 7315726437)) (node (lf 3260743) (lf 140753863884916) (lf 3260743) (lf 3260743))) (node (node (lf 100616656707719) (lf 1134993975838097438) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 116553870327872) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 6124994647185017716744) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3383707))) (node (node (node (lf 11342520455) (lf 139648916504640) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 7379517379178834346028) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 9298276022413756923988) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121131113) (lf 936826793187803150) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1144009971319963694) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 738668406630473742) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 1153049058962374692) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 9150359766565317345310) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 918834384642506806) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 7046766631) (lf 6715389554328785485864) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 16912449600) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 1153012773199069192) (lf 69826438291535) (lf 69826438291535)) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 1144003926154002462) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 7896026211044618059816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364581849158054887438) (lf 123158724870216) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68727329300565) (lf 639588116658765836) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5167751181) (lf 136347495546947) (lf 5167751181) (lf 5167751181)) (node (lf 16308936883) (lf 9150485875051465343020) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449786155080) (lf 1130481580922486792) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 14020088513050675216444) (lf 738672806019235862) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99516339626117) (lf 1144000075715313692) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 123156980039726) (lf 1564843) (lf 1564843)) (node (lf 1144037465621446814) (lf 1130512368053829652) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490079) (lf 127551268519992) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 819741997895434270) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1116992771199713334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 140754334580840) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 112161460944936) (lf 3020201997) (lf 3020201997)) (node (lf 15034097868) (lf 9150548943038434689100) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461525) (lf 1153049057351761932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080497671) (lf 16643981379) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 9298113870836938735660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1062934733338279944) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 1153035863883120662) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429642887) (lf 117658213859356) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1135006070465888308) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 137999715598372) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 1062963869188456528) (lf 3211577) (lf 3211577))) (node (node (lf 125906229436549) (lf 9298059819944828796958) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 954873077803057216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020815994978472) (lf 8707493781512778776584) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3277175))) (node (node (node (lf 11208302727) (lf 112161125400640) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9372062974519473537064) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 16643981390) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826975162423) (lf 7305649321597894688782) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 122889) (lf 7822176177757792567324) (lf 122889) (lf 122889)) (node (lf 65424767508519) (lf 7896026214343152943150) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 891797947766325260) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 140748494667812) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 7822176178857304195102) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 1144013269854961716) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (lf 3375437)) (node (node (lf 127005875364007) (lf 9298113863140357341214) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 139646433083456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 6125057697579801018376) (lf 139104127590605) (lf 139104127590605)) (lf 3506559))) (node (node (node (lf 13490266249) (lf 13422362691) (lf 13490266249) (lf 13490266249)) (node (lf 1071952929991475342) (lf 100067101294636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122060220809414) (lf 9150593984532266614870) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303956283625) (lf 7674737325460087685134) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 9298059828740921819182) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 85221681070094) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 1044926379994841126) (lf 3457297) (lf 3457297))) (node (node (lf 10551960982613777399830) (lf 6715398556030482104350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369609417) (lf 12214337590) (lf 15369609417) (lf 15369609417)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535)) (lf 3473755)) (node (node (lf 3825541157) (lf 94569274638376) (lf 3825541157) (lf 3825541157)) (node (lf 15906513101) (lf 1144052852273938496) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 140746615619592) (lf 140203773452463) (lf 140203773452463)) (lf 810734798842003486))))) (node (node (node (node (node (lf 286739) (lf 900809546275553310) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 783718699374067752) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 13422411848) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 8707800026287440527368) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5033287691) (lf 13690830883) (lf 5033287691) (lf 5033287691)) (node (lf 385069) (lf 94563235004460) (lf 385069) (lf 385069)) (node (lf 999917328870719638) (lf 136354475212896) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181909224) (lf 1153035863346249742) (lf 17181909224) (lf 17181909224))) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 11511308769138242404392) (lf 954858784151945262) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8523604055) (lf 936833944174329870) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 1153035864956862502) (lf 3326231) (lf 3326231))) (node (node (lf 14966579343) (lf 7822203200455068467230) (lf 14966579343) (lf 14966579343)) (node (lf 14295867525) (lf 109963377180726) (lf 14295867525) (lf 14295867525)) (node (lf 7986798631) (lf 1062963871671484496) (lf 7986798631) (lf 7986798631)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 819749701120606252) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 11274813480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465229) (lf 9372062992111659581512) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320661) (lf 1153003977374351372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95118293049477) (lf 14227767363) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 9298077842039919706156) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 1130493675550572552) (lf 778333) (lf 778333)) (node (lf 141304224653501) (lf 738672810179985430) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47832447049751) (lf 7822338307344378200092) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 7379517383576880857140) (lf 2056371) (lf 2056371)) (node (lf 141302345490641) (lf 1130493676490096662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 17180835896) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 918821190502973470) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 9150539923744552026166) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835915945) (lf 140754334613612) (lf 136904835915945) (lf 136904835915945)) (lf 3211631))) (node (node (node (lf 1543577607) (lf 1116991674574110772) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 116559507521576) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 9298276018015710412876) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 666610813934665742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96217938911371) (lf 1135043453861691459) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 136350985551916) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 1130537656016338952) (lf 2056403) (lf 2056403)) (node (lf 1148555359906676926) (lf 1153055655092715542) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100615985488007) (lf 136349911810076) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 9150485879449511854132) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1130517866685792292) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1062977063327989864) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 9150503881753393463326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1144024264971190336) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 639585917635510280) (lf 15906726091) (lf 15906726091)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 116553870237760) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 7379508371979579588652) (lf 7449468943) (lf 7449468943)) (node (lf 16443416725) (lf 117661971955796) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 738668412133474318) (lf 2039929) (lf 2039929))) (node (node (lf 663565) (lf 7822194192156302082076) (lf 663565) (lf 663565)) (node (lf 855784546461073558) (lf 900815587818078254) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 1062934733606715404) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443))) (node (node (lf 10478020865789331144716) (lf 774706001621647390) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 138002668585016) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1135023662652096576) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1153011673687425032) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 819744752848519196)))) (node (node (node (node (lf 1204357) (lf 89620801503262) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7379508369780556333096) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806795) (lf 9150539933640156676168) (lf 61028331806795) (lf 61028331806795)) (node (lf 16309182643) (lf 1153049057083326472) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 1135019264605519939) (lf 11476787339) (lf 11476787339)) (node (lf 368681) (lf 11543248940) (lf 368681) (lf 368681)) (node (lf 6510272585) (lf 138555109113976) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 140747018780686) (lf 2072827) (lf 2072827))) (node (node (lf 117110136283283) (lf 900805692213428252) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 1144009971320078382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 137998239711246) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1044943972181000248) (lf 3473693) (lf 3473693))) (node (node (lf 15100797085) (lf 9371729702649489375262) (lf 15100797085) (lf 15100797085)) (node (lf 125358017413252) (lf 7822338321638029361206) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257831) (lf 140751447654427) (lf 15638257831) (lf 15638257831)) (lf 3162467))) (node (node (node (lf 9463472261) (lf 954857689941966892) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 7527172394363048755240) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1135019264605536332) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 8560027917512914272268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 774704907278172292) (lf 1117010363385823299) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 11543363628) (lf 64325255864357) (lf 64325255864357)) (node (lf 778267) (lf 137997836550152) (lf 778267) (lf 778267)) (node (lf 9445872513899808129212) (lf 891795194289520662) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546515) (lf 10469621788) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 100067638165556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821457) (lf 1130531059885998102) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 1062958371630317638) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 10603724830) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121478) (lf 123157516910646) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108474212521) (lf 17181925494) (lf 128108474212521) (lf 128108474212521)) (lf 3309935))) (node (node (node (lf 2617368583) (lf 963870381587324982) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 9150548923247225389096) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1117009263874179150) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 675618013189423118) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95667109314694) (lf 86871887822876) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098981675319574676) (lf 9372080991117006307372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 698136016963354636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224751841) (lf 7674593222366639472676) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1237141) (lf 9372062967922403770396) (lf 1237141) (lf 1237141)) (node (lf 16980091037) (lf 7822338320538517733428) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1130534359360454692) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071986461606002796) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 1008893184392675358) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 1117004865827602496) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 8707502788712033533960) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557))) (node (node (node (lf 1122313) (lf 548928) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 9297969755648862617644) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839052823) (lf 136353669906516) (lf 5839052823) (lf 5839052823)) (node (lf 8121147497) (lf 8560036925811680657422) (lf 8121147497) (lf 8121147497))) (node (node (lf 1543675923) (lf 783712101364776988) (lf 1543675923) (lf 1543675923)) (node (lf 104465886920854) (lf 11677466670) (lf 104465886920854) (lf 104465886920854)) (node (lf 16980353237) (lf 698139315632504846) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 936838890366042148) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663780156267462668) (lf 7895981169550786134046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 138005084799032) (lf 2007269) (lf 2007269)) (lf 3424597)) (node (node (lf 57727112241189) (lf 9298275992726942973982) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504204) (lf 15033172032) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999)) (lf 89620667285532)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 7379517376979811090472) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556239) (lf 9150548940839411433544) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867093) (lf 1153055654153191432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 639011) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 7822320301741961707564) (lf 3691421747) (lf 3691421747)) (node (lf 8120967253) (lf 698134917183275016) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 8707908119275567382548) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 10469507100) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 9371900848231422787630) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130493676355878932) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 114357128790072) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 810734799580200990) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 9371864823832450269238) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 95668450885678) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 9298059825442386935848) (lf 3020251173) (lf 3020251173)) (node (lf 123159329734856) (lf 9298113888429124780108) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205973) (lf 9002947933666353479692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 918828892453707908) (lf 1144037461594194016) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 7896161321232462676012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 140747555143702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282224791) (lf 9150539909450900865052) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 1008905279020466228) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 140747891458070) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 9003056057440805912656) (lf 3424565) (lf 3424565))) (node (node (lf 125906229469349) (lf 900806792127774750) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 630578718380752904) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211639))) (node (node (node (lf 4765048839) (lf 1144014371850010678) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 138549740404776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704933397) (lf 1117010363385823310) (lf 5704933397) (lf 5704933397)) (node (lf 69826975260759) (lf 1153003977508569102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1006739465) (lf 6641584557038233780252) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 98967723868206) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 141304291885280) (lf 891802890870915108) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10067542152) (lf 6715371534432717832222) (lf 10067542152) (lf 10067542152)) (node (lf 4362592303) (lf 12080234548) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 137999849816102) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 127005875314855) (lf 7896161313535881281566) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 639040) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639757) (lf 7674521149379438624776) (lf 139104127639757) (lf 139104127639757)) (lf 3408255))) (node (node (node (lf 13490004103) (lf 139646432993344) (lf 13490004103) (lf 13490004103)) (node (lf 131404458745999) (lf 7527091331768779194412) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426780905495) (lf 9372062998708729348180) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 1044913185855307790) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 9297942725255005323292) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 900815588220796974) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 738668412469018638) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 1062939679932645412) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 9297933719155262193694) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 100060793143350) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167)) (lf 3342681)) (node (node (lf 31338833174537) (lf 774711499179786280) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906480331) (lf 17046683712) (lf 15906480331) (lf 15906480331)) (node (lf 69826438094895) (lf 891787497708126216) (lf 69826438094895) (lf 69826438094895)) (lf 10469531676)))) (node (node (node (node (lf 729663413244969092) (lf 1144001175226966046) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044928033423917192) (lf 100066832859176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 136352864600136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300533) (lf 7674485122781442850828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 138546787237955) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 918828887218683948) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054145634376) (lf 1130484879457419272) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14020088513050138345532) (lf 7305649325995941199894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117108525670533) (lf 7822320292945868685340) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 9150593962542034059310) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 140753058463800) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 7379517371482252951582) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1135007169977630774) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1130534364192292972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342697))) (node (node (node (lf 1220741) (lf 11677491246) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 9298077839840896450600) (lf 7315234853) (lf 7315234853)) (node (lf 15034097864) (lf 123158993305676) (lf 15034097864) (lf 15034097864)) (node (lf 139104664461493) (lf 1062926485793112076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154370575) (lf 16912769148) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573477) (lf 9371900847131911159852) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 1153061709118554334) (lf 8707908120375079010326) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14429905047) (lf 9150548916650155622428) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1144013269854847028) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 1153052360450097232) (lf 3277113) (lf 3277113))) (node (node (lf 8412490009117514285188) (lf 918821190637289502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 963880277192015936) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939)) (lf 3342711))) (node (node (node (lf 13355786375) (lf 112155286855744) (lf 13355786375) (lf 13355786375)) (node (lf 3154468879) (lf 6715398563727063498796) (lf 3154468879) (lf 3154468879)) (node (lf 16443416787) (lf 16912449614) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 7674584203072756809742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5435940873) (lf 92369446043676) (lf 5435940873) (lf 5435940873)) (node (lf 65424767508503) (lf 8264961095818015064110) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 1130512367516958732) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 92369580261406) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517)) (lf 3391821)) (node (node (lf 127005338427527) (lf 9371900839435329765406) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 963886874261880896) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 738665109437841416) (lf 139104127590573) (lf 139104127590573)) (lf 3539327))) (node (node (node (lf 900812293645844612) (lf 1117002666804314179) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 9150404810258172526636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 136353804124246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461544) (lf 8560181040999756775438) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1220629) (lf 819740898383806492) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 9371846805035894243374) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338127) (lf 78073580421134) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 91267384410150) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613777399822) (lf 783713200876404766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758963845) (lf 1116992771199598646) (lf 13758963845) (lf 13758963845)) (node (lf 7986864231) (lf 138001997807686) (lf 7986864231) (lf 7986864231)) (lf 3539291)) (node (node (lf 2751766537) (lf 9150359772062875484200) (lf 2751766537) (lf 2751766537)) (node (lf 14027432077) (lf 112163608428616) (lf 14027432077) (lf 14027432077)) (node (lf 139654017663206) (lf 7674737322161552801800) (lf 139654017663206) (lf 139654017663206)) (lf 819744752982736926))))))
set_option maxRecDepth 524288 in
private def p30617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430e0718e2d004a3a44860c40920e542fe20383f9099d42f637084cea17709740675073806e03748398e5ea173163c2da50b78096161285ac3c70b6d42ce3a287bea1631f143c8853a83c706840f14ef19dda19f477845b98aca16e2857c7570bf21e043d750ad84123b62855c199009240de2c39036a15317142f450a78b8a1802852c58b0c01421684285e4a1471c2c38b466584620cba330c3c7075514e633285390cc142860cc858705c2073284fc1990b1207322c2c3750b0a11b41ce509d807e055a832c2db0cee0ac48069064a13715f416d867b20ca40ac84850998ea2425e3e190958de201ca849c7810e5942462aa859ea11f167c846d01b0f2d422e012814f1d21422613281caa10f179c842c54b0c89420e06e8e5ea103037481d8e5e890b0f248114483890612f4242507f80d63f0283ec447090141ee0aa8e90a0f341ac836812ca0ef011c096800300e541d601b907382e24102838c2e120c941be1ba839d025641b682c8754a0d7161423b839ca0d3415402586f78f3a01cc177c7810ded0bb6176831b05dd40460cb9010a0cf191414e85eca0cb0664830506383320b740fc81cd20561682816c19903ee072c8168072a0c315f402981cca0bf066407782db039a4176096905b8e5641663d6870485ab01941d542d185aa0c4c1684faf80d63eba537c1390a321202327c11509e211a2324c33906660cd453745ed8c9e150432445eb8bda14fc2f550578c32186c5f350558af6167a829c5730385118623084cea0a3022c057410d8ae6070c0868121003e028c1c9504f86ce0b9a79bc54f003d3c5678a8f371e2a3c4a79bc6791e6d41362b58fa08357065c015824503553c5633d86751e29412e09082cea093022c05950478d221a3c36a5045819e08ac0458258a087139c27483928fb31f6439cc7c10e71410604580b0a07f058c0ae80b0a07b1124308503b8116033281cc1a30456007a81bc2dd039940d62c4839b86ea0e6a791c6750cf63c8a819c7250f671eb43d9503185320cba817c1a10b261542816c6030de140ae3018796a053406c3b650278ea21f0c3785025802a3fa2690cd6f055a34823e6c7cd0edf1f043b75023806a0e42810c58b0b69407e19b8372a03b0dd41cc501b8f861d4250bc2dd142d40660cb81aa8d371a2c34d50178b1616ca809c693202540563008229065d404e30584cea0230ab42ac802d0359403e0cc805305b6072c806c3050e4e1f0c39d500b8c821ab2804c3db09aa0fa205bc1390a32062a05ac0b5001a02da803c6910a2e1b0a802c15b06c203140bf50038c7a18ac2a850018682174c34f43ef8f121e2c3a543eb87d612a41f74fff8d1e13bc31986b09ffb056422d816a8d5f13cc3574ffb807e0e32370c019002a146406646df80121b8436f4ff98b960f927fbc6910d8612f43084ff58a4a1ae47f9c7d30f053fc61b786c69fdf15dc2d04fed8ab206aa7f5c36b0d811ed622f8463099d1cfe28f81948dcb163c0f146dd811e09b406545378e761cfc36e86e50f6a1e6c33185370b3d3fa600c80cc9fcf0a841974fe589da10327f1c63b0d093ce614c82e88a5b14b421e84f503293c5e79c8f130cde3c5a79cc67b0ce63ce27f0c7230e791dd6372877509413a2609f83ae9cef39dc744867b1cf539de339866f1ced1b1e34886c69fbf1eb439f4fdd833e010400f4fdb888e133a37fc2bf058a0cba002c00500021bfa3d2c7c30f493f6639187989faf15cc020838e9fab16441d746ff820a1bfc25047238f8a1c8a7e9c18101a13f461e58fcf8b1a0eaa04ac16301293f363d687749f9702440664fc98b223f1e2ca827a9f7b06c400f47159f7a1c527e2c5ef04fd1f6e20d86e90e351bbe37787148d331a2c34c47698fb61da27e1c5c50bfd079634881e50b261b1a7e0c59507553efe0d081e49f7b1f543c141198216046400f4fbb845209fa3b3c4ff09b2106c37787669f7316541d74fb7834216540f24fb5987e1b2c6214fb38faa1d9a380c7ad0e011e8e3dd87a28ee732242f18ac48dff1dcc37f4fb18d1e1aba7d7c59503c53eb638587848dd31ba43b446ef8dde1e0c29247738f8a1dca7d5c7370f821c327d4c2291efd3e9e2d886868d831a443604fa582be058c0664fa38c320cf434e4fa18b8a179a7cfc7370f821f327cec22904f516f611485e10366094a2ddc5bb0a7a16f27cdc5470a9617fa7ccc53d0a7e17fa7cbc6eb0f9d3e5604b85d11f1d3e4e3e987c69f0b0cec7c24f91834606941974f8f8452095a7c6c29115353e2e1f084ce9f131a3c1a685e30d611d36345874c9f0f016403f800d01993e1634584e50c321a727c1cf7306e53e063a4870b8f961c2a201c345045206bc7bf840304a53dfe0d7834504a11cd63e587349efb02ac0dc82589ef703fc30984689ef30a647bbc229068a0cba7bac15909ca05aa7b9c7c90e911d36272869c8e4315bc1c846058e42180e3e1872681a7180c2a2860481a3034400980d28ddb1bb43a64f718d1a142c35c478f8dba1e3c29d47db8f621f6a7b7c0f1003d3db622384688f931f2c3e44f6b8e8e3da63ea87149ecf1f7438ec78b0e391f4e3ea87d29ecb025c12b4f6386260ba27b0c34504a51c463e987d50e8d1bae37587109ebf026404d8aa49ebb13fc2924f5b82b2136419b816a9eb3056c281835902f93d5e620842518b9) (ReplayFast.packedGroup 6 0x1f2c187475f8f961d7a399c7d50e651de63d687bc8dc71f14371453b8f2a14ea3adc7930a7512c63bf84b08e871df425847338ef212c2398c77b09610f763ad83dc861f1d0c18742278e66089a371c731044d002637180088dcf1b9c00450378d4615a484350358b12015c209839aa0230144878500580ae427a7fac3bb216d3fbe0cf90529f831a4c81e41ab8aba06aa7dbc057206902de0af80b68d5f1a3c3574faf8a1a40127c4c20520211b7603186dc81fb058407e46118d261842119c1a304651afe34886be8d871a4436146c58d221b120f0c1a103c105d60ae81748387067c0e141c1833e07020dfc19f037d173e34a85ce8d5b1a3c35646ab8d1e1aaa354c68f0d510a960d282a48317057c0c546b18d1e1ac23a6c3430e993de61b590069de301ac7db4eef89e63e2276fc05100ae396276cc3ff071d3b3e191831d05d13a8613a80d28e5f05240e780d0873315ec1ba908f0731096e223847c81eb03d40a9825a8a7304bc00f45378db218cc36b425b81ea14e402e8ea104b6015476f859507563a8412d80551dde3b7a12dc0f50a72017429b872f0b2a420a12ac255062a096a3cfc3c907551dde0298199215a416c830470780be11ac1d4453981ea3a8476780530a7215f476c81f91de21c1a397cea10a6e03d429c8ed90cf63de476781990afa07e416d90610e5e1d143bb879f0b3e154c24284551de212827bccf7901ea3ba429b4f798a6e3bbe1e480f49dd716441d54ee980be3f02748c5c50bc9378e2b590c49a8f0d9c7bc40cb8302032a6a2c7450e5d0c1e0fc83068a6f03d40aa85368f7f0f842064751a0561672393c5171fe114de76f85391db20ee474887271d4203bc29b8eee8e4f054c07a46f583f2419229bc37520f111961ba90d881f3404c26780f908a511862328460839b06640e64307833215f486a40f59bc6351c23587511dbe14e41e1820d0b2e351476c82231dde03d48758ecf0092434481b872f0e8a0c1a07aced901ea04fc75043078cf615e429b87770f3e1efc25084a31fde134c18340f58a720f0c106804701ea3b3c0cc857d21a2426c0e68ee90e4e430c84b40f588d61d4476f8539078608340d08faf05ae1bd407a8e908deb011c71686f521591d4629c83c306ea15ec025875107393b9e2ab867520a938b601280729a8f3b9c29c8de307863b6433d8eeb1c5a3a840348d4700d214e477785791f72418c7674e2d9c5a101c7674e2d8a720f0c106909b1dd2038c8608e2c9dd714e46f18ed90cf63b9c1e18e9102ae01a46a38069004a14e410680730df21d143cf8fef1faa3baa778c4711ddd3b9e6f18edf0a72165c1eb83c3041a088c518846d1ddd397e0cc90889a8f01247dc8ece9a8701941d747c38b8e133a203c06b1f7103d601f81a11a8e350c06e80e31cbe38b4031808b20e6007c20383f901ea42f23a8c539077a15ec10687570ea21e043e1879d0de201cc8618ee90aaa1672330c05320bd16e627684688a7316e4773858d0cc20ec429c8eed80be0eaa29cc5391d9e3b642dc866107623b9c6f1804903ee3bc400580691d420b6c777858708e23fd482f8eed1d2215942338390a1070ec41d54ff583ee01242c3866d21d13bc62dc866107623f3c77345399dce16e42c68661076201ac1d543078a720c1c1ad87418a023fd2003c57f000d16e62dc8edf1dce19841dd8de31db23bc42c787411d9d3bc63308ee707620eec6f18ed90cce41ec76780570b1207c4777846d05ba40dc39787450f7e198c3048ef0a0f7159410a85b6a01b07dc3ddc2dd201a40da3d4c7bb0f51417602580ef0f211ede00c80d48f230b8423b905d213d16e676f86611db216e476783bb1bc61d0686e81f10b12015c2378707a0be41ea2dcc6611dce0eec2dc8de28e0b1f543a0830e800f16fc33187b70f7e1f143a287910e0e14ec003812c8deb1c143d686f48cc3198484180651cbe017c06e8de2a1e716b42a85083a1061982870c34505a5420e76f908300ba016c0218ecf0b123b64750837521c1439e23790e6a1e3160420c839aa107378c76c8edf2106019c76781f721a63bba876c54b0c01420e6f18ed91dbe010c750846f21ce420c76750e786ea439a841d0831bc541e623b82df20f1439e0fb858921ce436a841c0632105436e16d909e8cc33b9c3308de321da19846f18ee71dbe0f4c86e8ed921b643be01a807ea1b7015486d50ed8b1a0f341d550eb83423eba874d0370c1242ce33190b30e5d1b960d086e4a1a7015c86950e7a1260e72872c53f0c01438e26284bf08f9438616d846f073a1d5c3c0872d03e2427a86fc32304f1436e1ba81e7042a3b3c0cc858905b6436c0e650dd82a63a8286dc72f0e8a1d6486cc46f073916e62c7821507a616e2381c7c30e0519863308ee6a1af11c433150d585b60732862c03b2189434e2c29093206f066481b50d185ba3bba867c5bf0ba943360b880b0a15b03bc0964661a15a1982864c177207542060c080cc8cc3420476f858d0cc1422e2a4801ea103012c77790811d9e432c750908b0096432403950cb86ea0b84835909f2127424c3ab50c99dde1be43a28759216d420677781a10096351c6a180dd01c6397c716808b21921d443e186f1219600840128e9120e6007c20383f901ea133c0c39080a197012c03950c986ea41ac75090c7830240ea862c409071d)) (q (ReplayFast.packedGroup 6 0x35147538f20825b01643838e3f005e04a404581a1025a3cbc2ca90eb003e07841b38307853e0baa096c05902521c1c71f802f00fe3b0c1ca846f090604b41e98f46825b41b452641298e0e38fc76181e702523bdc09683b1060e3c3410a8f211e8e19ec2ac83c91e5e0154237857b073a392e8469054860f0ec4183873d87923cba183c05303ce022c02c846f0b120e743ac8d451c9504b63838e3f1e42016401781e701163b0c18386670cf619e47a38f51042a158c786805305b6403c3959059025a16ca39dc46f07660e72096c5490b1a007c79780ed08de04b2183c059005e3b0c0948ef703ce022c183873d0e763f7c39186030f363ff47318f47042a3c34029900fa1760662731ce631ded3ff602c82d705b63c342d18e451e8e3d3c2ac85770b350c1e77b81e7060e0b5c7fe82db1e8e08547864ffd9dee079c02c85970ab2086c7228f4f0aee166c3cc87231cc73e247684307860a0ab476841298116016410882171e423c347a38053060e0b6c39590591fba03b486481288e0f3b0c06c8e8b1ffa41cc0f3803502aa3c8474c80ef0052403c3838ef7055a06a43928701020a115422d83910ade3d42383c1551d323c840f38211042e3c347a3857d1cc619843838f2ea01f00d40f38235047a0a1c77b8211042e3fbc7868f47054e15f433d900ea0e701648774ffd81b23a2c02c807d1ff941b61058f209ffb039c7fe8f3ca06b163c2b3902d83c607840e08d47037d40762b981c0a01b0c7412b4ffd806a0f4403f4fbf8ae606fa7d1c46508de1dd63ba87549da3055474c4e67806a0f4c03f4a1d85da0b6c50e4e638b12054c0aa8f211d861e4c74c4e5d8afa07ec0e54e5b809207ec7164e4ba176072a722c2750b263efa4ddc2751f451d4e23789ba810b3b4402e8753010a3ee472e40858ea63b4404283b11ffa398c2c081531c96015423784650eaa41640aa8e451cb642b416f8e669c37386c80e4ffd80fa01741d8859303c60b5c0aa81531c8a392c02a846f215a41643aa84650af60f4c730446580aa1192773c6250aa13a762378e9c9dcb0a641654ee385423f0276fc2310aa13b6e13385f89d3f119c1c943ad875a3a7a768c75302a6392c72c8085079239742c48edf076211bc1ce87591a8a396c753c1f10efd3a960f890d29d373e648104e9388de3a6a70dcfcd0ea916662aa859899ef1ccc384410f821e03f267ac5570cee167a43dc035093f15941c74085a0c221ec042802f02a6127c3a98e4b1cba11bc02a81551c8a168c72d8e5905b61624856906d0739127e830887b010a00bc0a9849f00ba1d4c7258e611cba15ec2378055073a406c3cb807f1cb6079c584c67b0a6526ee2368ea6893f418443d808502a6055424f8e4b1c8a396c7308e59137639723c9c46f0cc1127e07a87931d3a127c76b4793961233d42098ee10f263b3267acc0519ea11bc7664cf5809a0b6c67a81f91dc23a4c81a846f0eaa41648564cf585b6403477087938f263b8a584ce9f1d463a6c33d81f90afa40d480d87971bc64244752487b81ea1d4c839805f0faa40b23a9c0e101e91b7e584812715b5168e10a805d00fd14867688edb03ea3b2a24fc41308de30121d6c46f08e23b92042c1530b46392c70d8ee701ea0214730906b1cba11bc0aa8e451cb630147fe858b20f6396416cc58903e21982042ce4b19ea33dc01a83ad1cba0dd402a846f0af621ec1ce87530eaa41647e6849f0a42148c0aa8e451cb603bc01490ad0cf604ac36f82d9094202140bf8e6588ae38ae38f84b0893f128c24f867508aa39921d6ce4b00be0eb47338e5905c211c41768b849c4b0e3c1c6856f08d1168e8308ee702a603d471284131c5514ce2d185330b4138966028e2b01b611bc71249bb83f20b6c2378776933f119c390495b92b6267c17d89baa0c3017c1d447c18ce21f02773c0f51dce4184835907387663972835c05f0fa94186835805f20c141be2c585b6a0d73b9c3ea9060a0d3146c0c5506581de1e42830c0f5076638ae06d8e2a9dcf03d4830805f1dcd418e1f080949a7f34fc6a084cea0c303d41d48ee6a0bf15842db505b8e8e0dca771cde31dc5414e2bd839aa07b013c131857d039540b61df8e60a01b3edc8499004a01715ac1c7500986ce0ba2800c58b0b7616dc3668f989f87162c7e14e65872215bc7324ffd882610447314fed8eb235140e54ed1841607c47684fa38b260782004c70100111ea63d485f89dcf0efc1d98ee0875b16541d647d58b1a0eb23e5c4d91ff91f1602a906e8f8315f483147bd809240b23d8c3bd20d104360cf810c8f5b0124806479180ae1e423cac05721cd1e4e0fc909a83cb06840f2478b87723b9a3c4c05721951e061ba906a8eff015c86d4197832e3fb23bec68b20011dee347900a8d431094804416b82b205aa0bcc15b02f105fe0ad817e838f1a2c35041a9832e06a20d6c197035905b60ac816c82df05640b7416782b2059a0b4c15902d105f60ad817c82f7056c0bd41998332071a1cec3750739072e0cc81ca839306640e446b58d1a1ad235dc68d0d751ade34686b68e9f1a2c7d1469d8d161a7234fc68b0d3d1ae634686b88e3f1d3c38f47138e9e1c4a3b1c78b0f111d163c587628df31d1437c43dd8f020f72373c7810dcd1d5e3c087568ec31ec43b046fd8f621bf239bc7c10e6d1cc63e58730861f) (ReplayFast.packedGroup 6 0x42ec0948e130b42008c71f808b004a3a640108f47077a15ec2a98ef7033e41ec02287b7073a1d543ac90591a8a1be472e8f0d00c61bfc00f82d701e241dc76147b78252384c2d080231c7e009474c80210aa63bdc85d80451b4a368c39d806108de3b0a39dc08b0ae6067c00f80f30212070c1258247065e09dc06746ff80c639122e6c18100c21edc0a645a18252384c7a383bd0aae0bbc3ce8f211e8e04a470983bd0af641ec33d85a08aaf41ec09480731c25154e09481a70446000e02290bb0006062486583c51e79032e0718e3e80073cbc02290bb019604a470980031dee009c4dd8f0d009241ec84a8045217626ec7868589019604a4709804920f63f4a182c5130d85032e85d80450252384c1d881891e5e0ef40658f468313019477540cb808a162c2a94003808a04a4709800301960ec47758f2f077a3d1c2c585670b6d032e0c48e991d163d4402290bb13763c340658f2f00063bac1e38f470aae15f42c883af08d641ec33a859f0f363f341e28f3d0d0a290c21584a28313000c0658f2f008a42ec77581291c2626ec786804920f60f1c7a3873b1c59032e0948e1303123a640128045217626ec786858900063c847ef87bd04ba0c1400c80ca860b011485d89bb1e1a16240948e130092062474c802520f601cc378901b073a11ac301900505ae3f7c00181810299062637f8f470ace01142c580030252384c85d89bb1e1a012483d803d03823f7c15e82c301e20624378830500e506260788045217626ec78685890252384c024907b1b4a368c301901b200a072c1ce82d704ba11ac0a68189065e173430046ff808a42ec4dd8f0d0b12000c0948e13009241ec6d28da31e423f7c3e28e99004a01cc3de86f105de0974301901b0f3a15cc802839d05ae11ac67a8f51216e006437f8189029942de06590ba8dff003404786ff03811f16001907b217604a47098e8b01e23d4433b85570f620c160118e3f01163f72001c045217626ec78680651e5e16240948e13009241ec0308ec3060a3d1c1de90810e5a072c12e80d102ee42dc001846f0f8942de0948e13077a1624024907b00e61bc480d8464a1031d5c2324fdf808a42ec4dd8f0d1d8604a470987951e410c1602290bb13763c340328f2f00c23b0c005907b0ace07041538f210efe0b6c3958fdf060a199c81049bb80c626ea816c54721d93fe601c81be83530ab40d4439b8ae60e6a7dcc60d05493d4e85b8f529e9f15cc020902c9db704a4709820d0a651cee177879d0e753a2e01e8571059207023d2c03b07191c0e23d83ae8057156401546f78ae601041c9459d811a3fe2119c5cd0465154e1d885650b6d14d62a5853f0c9504b62ac8577025a00aa022c0451c7e04a40718e12873701041c8412b801a0f92022d0c31e8e04a470983c30252384c0958043008e011476190c71d1504ae8618f4702563bdc2ac90811e9e15dc83d81290dee384a095d08120f604a4709812b1d160114039812b1d160e6c7978f4f21863d1c2bb907b0de20bbc3d2879d0b3a14d42a98edb2192105479e412b8072067c840839b1e5e430c7a3907b0252384c0458065003e03b481d81771f7201cc37886030e064314235814302563b0a7dcc1291c26011c0248ec31e1a050c7dc50c580ca04a470980cf075e09742ca90c4a19b3cf4865c12901d2384a840c39b1e5e04a470980271dee15cc84090c9878a3b621cdc03b07351bde37b859ca18b3974786439b8252384c0258f4f20f60e6c74590110eb21d5c37c879d00e63a2c0948e13218a037c79e50c5a1863d1c83d81291c26009c0128ef71d3215cc1ff83932133119c3c58f508737022c0948e130736009474c90cd07fe42060748f3c8737022c0948e1300963d3c8618f470aee41ec1cd8f3d07fe433474c8e2d0de2406c7e984651e1a3b0c0319080873704a4709804b1e9e430c7a3857720f6104484c839aa18704a470980e91e7a038c71f90c18aca0f3c76c499f807e267a76cc03b1db11d0e3b08742a06b084c81a50878aca421a72fc5831cbd42ee85d8e8aa17b11ac1d750bb82520374709509b855e426a85bc5630cfa16ca84fc0691f9d42262c69088a137157c0d64fd38c06406c0e5846504ba3f4c761509782360b3a848c3df0b9d423e14c82ea9fc33f8418243b780760eda846c061019542261e582d4a10f0f1c1c74ffd8b2a07821dbc1291c260ec41db8ffca0f73c8409482091c2500ae015823d203141e602982db039941ce2b881c0a0db0a641b382eaa01f12cc2404fed8a7a0eaa774c3451f1d3b4608d8f6c9cc704cc07e473d8ace06fa39dc5330e0f19ec790412d8e461e642ce412982a63b0c3838e3f005e04a4745804d025a3cbc02f873b1e8e0f342d187d500fe3c3423581e704c63c8416d81990e5641648568ed08e7704b4797805f0e7615d41d5812d0e791cee0968f2f0e7611ac725c3c920c11cee761873b1e1a07d40aa8e990cc23c8239dc12d1e5e0f240968ee91e5d04b676181291d1601343838e3f005e11bc096873b1e1a01742d1807f1e8e079c108857b07723c8477b839d0cf61564725473b88de013401782630b123fb47a38e630e763ff679e85651db13fb62c483b903ea3fb41ce412d825a0f4479e412d81c23a2a094c7071c7e00bc7618059025201fc1d8812d1e1a014c1e48f2f08de16241ce8e638eb2))) (q (q (ReplayFast.packedGroup 6 0x39465e4cb181b6342c04b805919a932b6287817e995313941a1869e99433dac1b94c9b80d63ff264bc4e50d3d2e465c88c9701ae036c65a4c97992e037c6704b919936333c0728d0694f705740af81949207099457042d985ce07c416d8a048013002408240d585b2035406c80dd192d035616c80d51206325c667806500c6018466e8cd919a6336c3cac3bb0f29240e16c80e31936038c16c80d500ca32c403180610986132423f80e305b232842378ca901ce32d4194831702ba0c7c1928cad05ce0b6c4818099013629ec5c88cc187fa095a16cc0d500b6017402f8059198233c4237815519a2036467e8cf905b233ba668ccdb19b20b646684cf19a063372660ccd301b233c206accd501aa338c6604d4b89024182681c0d91a05338e2b5803507a2449a662c5c5214933066608fa5198a03846674cc581ce330667080d91f4a341a652c1a1043104b6312861081ab058c0af8ca501aa325c194831f215a352c89240d599aa171406a812d222e325c06c91211935035606a8ce301c632e2652c0cd194904b62c5911a81ab33541948161062e058c06a812d1fba0944660412d825a0f0c1df8cb481ab04b41e1812d0762325c06c8c9b01aa0ee465840d586520c7c0b1815f01aa3f1c16a4cc18ad642a2652c0dd01c6333a015c201005504b666a832902c20c5c0b19117192e15ac7ee8251194a0804015812d0e4633043cc85c5225a19d46628ccb0d46179a896c16302c23f7465282010a6542a61fe90a8873b012c1ce512b8b8a40ba894c56b224d3cde0b081631e6d449e1fe838ea247012c1018072a11705840b1908a941b0b74506412988da04a266accd5006a335488b91231f4a449606c8c9aa24700d464b511781c6445a890c16302be09d406a511d819a09fa856cfa504fd011e02390ac9a97058c0af80d499ab352c0b08163223a08fc1218cd5033e007a88fc35906e5447618b832904ae05840b18835003d446e194831f0c023e9413c4d4b82c2058c673801f033e352c11e83170652095c41a51198b2e088288bc16302be03740668cce8ef713bc1a4877a8eeb11b43ba85849e9f16540358f4e813f027c0b651158236055a889c51902921202888c5010d1a056426c8730a21f18b431f8550a21b136487f477f86be1dfa885c42b09fe442626c90ff220f3eb42925105933e05d2881c56f133e0e44880c0a902e912fe26284bf090143fe19f809902d943f61a786aca1f7167426750cb89ee432a779c11305a13b4e6f28ef303f63b4a87cc1d1043107560ea821885030dbc803427d85020c7413e50f7888a1cca87ac1cf05d943c68788b4705f22c9a878c2ff05e62e22876c1cf1d9e09ea874c6190c363042873c44f01f9437609f82eaa1b70d9428786b89def03fc77b4fc581723f1286cc1cf04f54356188831321a3073c17450cd8ae215b4358477f8a021dfa865c34f1f611df6270877ca18b1bb43b247398c421ce2861c3db07d942ee36790b78c6a1ab285ac5130d8d426e0ed904ea1330d6c7a8c5071ea142561ad86b6a1071f4467a5081867a188434e507b8a261b2c83bc36b0d851d1628483650ca21d1467a506b84520dbc13f49bb93760bb2813c1af0595402e3198fd2a00b15ac1c84fe188d23f7e262840c9fa70d3436784eb0d591f663ec86b69c7f046c2344739867a38fc34e47198e721c627cfc56f071d3dbe22580fc9ea71f2434e4f518ca21ada7a3c34309ca174434f4f3d82260b3a797c6a304a53c860d782cc9e1b111c23f4ef78c260b3a76dc063003d152e03a82228493092419782a50a82152a5a0c6170c322d02761c3650d6e3a667b3817e9d13142c1ed87689cbb025c2e882569c8b17dc35c4e3f9f3e0ae2709c7c90e9d1da635c8769083d369619182529b47137430b869c9a8b142c3db4cf58c2e1d32521cf930d391f1632f86b68f6f0d7c3bfc6530d6d1d5639783e882df040c0b747459f261ada39dcf9920dd1cbe3b0870e8e0f1d143e746fd87ca133a379c03f2015152e2a585e48de304941754557839e09e21e6c06907510ede37e871a825301241dd858900e6409c1ce40f18ace032e01981be808b0f3483540438aca42d2010d09b055e3f82001cf2101e2000c01080450e0e010c065858b20f604a470980730de61c8c84d8f531ea103c602290bb0e0e062479781290776384a001c04521761c1c0c48f2f0252384c1dd80cb00063bdc79081291c26011485d870703123cbc1098f0d0b120084021907b0aae1ef4378825d0c06406c0784021808a42ec38381891e5e032c00181291c260084013802500463bdc74c8e3f1e42067c109808b076e3c343ca8ec300c23dba383c0cb079e43322d0c589039503c63bf9005073a3b0c16b846b0b99010e02280cb0b1642ec0948e130086011c024804b1d863c3479782751d123bc2065c003217601140948e130196010c023804900963b0c7868f2f0b2609d4778872f075d032e7a3870701e23cbc7a380450b2242ec03290830252384c0658e99004a155c177879d1db5154e07982a4819703c479781291c26368c6d280452176154c77b803d00ca1cec06540f18aa63bdc7a381291c260e542d08021004a008c74c8e3f0ae603c43aa83910dee0ffc1eb40f19e8e15ec0948e13077a16840118e3f01e2097485d808b0f3a033c03090811d851d5683d909881e3) (ReplayFast.packedGroup 6 0x164c02e81e2a3fb1a4c2a851f99ece436a8f9d1c50aa2075c174519386de464a8e1c0a704a145ce2789172a2f3379c0f78e0ea25b0a648e18d470d2647e27f0c4ed1fc140ce819862283cb146c1b881e4a1530ce434e454ba2f242a48bd811321ca08a41a484f702ea029c05091f30c5a18fc8b781af0596094c0d2829b0bb21544896854b003d47ce089834923e5152e2c5854aa2f345ec85490e522de45e44a082290ba2178c19b8f7f187e025c83484e30e1e1d848618c5aa3f7142c35b51f98532351c1b38695229547de31d91f582360b428a4c34522920b2a8f9c4f71de605d412786b0a32717f42fd9192a3e318e40db82d0a3df109c62d51eda14641a28f5d0a322f947a60da82caa3cf06d416851e58bfa45d2854d0a9191107960f29174a3c7073c88b51e19ed245f28efc33720d139162858e44a15342a48bd51dd86b245f28edd1670fbd476609e83a1090544b618d83232259475e7b3817c8de31bc40be51d586da02da8e9c11b0536469a8e7c153203147360a99019032946560d29194a1530d1419c91cf239a044c8b781af2152063416589e705322ebc8e0c35b2381474686d8fc51959473e64590e504520d1434b869106de46cc8e6815d02263e448c7916f22f206bc7bf8ef3014e15a476d85fb0bc947368728229067245bc8bc89411efe1744272809723971a7c7cb9080a3931f2438584e521021a7c04b85d11dd139763e4870b068a139477b90810d3e0c8c72e51c78226463a8e2c695045a0cba8e1c345037618e416651858a1e46128e0c7c70fa246fe89891668a7304d429c51bd80b201fa854c345035e42a28c7c0ad231d46ee0dd863905a1469e0978f6ea1530b2c16890a90c26469a8dcc1af043546de223864e9fcb025c7f251b586c205fa8d9c16105363dda8d7c4e5068646bc0b5519f8192467a8c8c1b9022e0b428b6cf071d7a0b6c78c47078efa1c1c8b65101823a4402546d191151946c605f836122c946be7cb874ca35b017c0ab50fb837241020b9c173015a43ea0f0c06703c146ae7df82d0a3533dac0bf51a78ba21a6a8b6c4e10ba645b28d2c5b10e7943961468b1c8dff14f487241e58dfe0794033818aa3470c8c18a83291dbd468619183150599467e063801ea33b042400f519b853a18428ccc2cd059e00f40df5197916215428cac29b003d464e1a28f771f220a742a85191851e28928c7c4f502e932f613d918b04fd133625d84cd197a103276fcf911dbe0cba8c6c03920a1462e03181e2a313089412c5187853a0cba8c2c0bf02fd05e60938178a30700ec1c9518180b240628bfcc3f015a25028bec0c10a1a05fa8bdc291158945e61a2828d22de2c748bbc1af228545d628d83710d8d45ce0908174a2e317f42a8516f852629428b6c09d2187109c861516b845a42428b4c3551f05459e3768372a2cb14240bf516386b205fa8b0c7490e1641a28afc5fb212145761a580ad1f1d456e1b4832ea2b308b42e75157824e14240be5155868a04840568174a2a7139487f5151853204dc175514f835e45361148f60a29715440ee82e8a2930c8c12c514782260d1c0ba514580fa06bc11151438452094a882c4f522091d0634687409a17162468551238776448a086c03f0219412e31d904aa20715bc88145998aee166289cc36b21b9075603a81d49d87143c7614f3d868e3cf272dc3c31cb506a601681a8844f066c11346e383361b8a1eec37707b9027e19f809ea15b143c89c47c586be1f12852c349215942061a190a48b43015c2d0503d89ba4202021c58d00851e060fa903c80ab01543c04f238cde3c8a74fc2c11d3d361e2b78d869f7f01047df50fd89ee43f2078c21701e121ee1e9887a9fdf01047f751418d1e05741a786b10bba175c267844d0aa144fe1b28f690a1e05f40928480a27b0dbc2fe81d31f39027e271809ea2773f5c6f18250823f047c0ba504b8532412a89cc3650d6d3bde1a184e50e161f240b58ef70e9944de1a4811b0c820b3a89ac1cf209d1f1628387c4a0ef144c83b5103871613d4881513389be43fa898c50f1ed21f4c0be82df0d6d41a62719068a25f18ec234512d85363b6a4ddc31104a5020628d83710d8e04dc4dd9018801302040148008a2533fcc35b455786ce155a893c51b06e21b0a892c3db09b612c2890c4b3097a38fe31d8e3ea2370fbc2925117826e0da417350ad8c6a1aaa854c323062606bc1294edb84f609fc0458eda9b4b0d146d282cc9e430d140d78da51e41368e19c8da2a14b13940b65093807e118480250858bc61aba834c09b02d940fe57d828d178140661b89068880b0fdc20284ce9ffb06141b780d09f8f14343ed817a9f4b009c2ac87b09d3f03cc7dc4d87807e3a7a685c465212641e2683c56921091d4600583aa83971d440e54d038c661ab267ec153090133e6031903a99e30f3c8944cef8bca02ac2f34ce78ad217a2670c0d501ca102401d903e99bb130c18f83250992184435186c299b70f148944cd9878a33561fe8fd699a700e42b6824f037d1b7e13584190dbe2612668c6730ee903960728d8719a20352302c6052031334601d83ff207d333e194831702ba058c05880b50072094a658c16102c60684035801e81cb32c40728ce706520c5c1298cbd82ba058c01d80ae996305840b18fdd196203846854cb180b203a465e40e59962)) (q (ReplayFast.packedGroup 6 0x4a5415b8be105e62e8a976c15f06da1a3c7c8927d2286178c941c03b20811a9635292eea0bb057c1b6868f1f2208a419781cf0aae0a7c975919e8817102c93392d504523e3c1b6905d23e74a0c7dd505d8dae499c96a822904a206cc7c7836d23e610f48f785e51c761714071905d1f3947ce114815f06da067c0d8919f25ca1b5c0d985db25da1542205d26725aa47cc205527d8192031c1b6815f045206cc0d880b1003e4b94974440b91621b5c96a836d24ce08a42a5840b04923eec13c843d23de3e6c7cc8e87225603748a1905d8422382a124c36d02be410421e91ef001e06c46c982492285102e96a836d02be499c11485bd015602942058fbb04f23e6c89581d124fa450c00f8665042203dc079815688174b549338229015616f436b836d02be467c07692e525d23e743c8832701ee03ec079905d07f6102c977c187099d417696a836d24ce3e7406486d722864bb436b92ef075e1a1c2d88217087e30747058e951e0e3d0c795905d1d794bbe28c815708fe01f40c452ed8b4e1a1a3c8c36d02be199419785ff1ac616440c08daf1b021e4469c52e98452074c13a85510bb64242972c69305460cba8f9c2290aae031c8f98251033e06c497251f38452155c06480c706da073c7ce815f25d641042de8f9b25d247ca975c1b1005e0862974c5490a9a17fa8f9c01f053e47ca973c019001e02c2972c14721e91ade1af850b0d6e194c64352b1a2861aac7d881b30c1a4ac2971c333259d4b862e88613038d4b7e3198eeea55b3dd43a680ff25594b7694a8f9720794b661a192d8a5b706c403c8222a5b31f5c3ef91678e32459a96bc19f0342086a96ad0e517dd340e2778d02883f0f6c213841e8573040c15c52d3836202ac12a5209a4122c72968c02f01614b3e1ad92cd85fe0dca965c7470fa63d42964c2f305f22da25d8c2ff17614b1e64587c518f51ef61dd85890f794af627992bca5830bcc5d746bba5821aea962c31519f14b0e3198682a58317bc14152bf826e4062861c4e321854af62ee86310d514aee1b586c69dcf13cc35786ad0bae177477352b98b1a154295bc6330d514ad63649126a567002c067523b86d248ea958c4ef0c954abe09292aba556155a956c6131ed94aae19191348e330d0c38c426f853e44d2119c26f04653b3e0e78ecf21ea06042ab52a983b609e2953c2291f1e094c01c92a58ace0702951cf69195947468518cac8de33da43e986f10646474264dc13f05da326c24152a18ace095294fc6130d0518de31b862722e14a760d38254a53700cc0ab52998b1e462a94bc2b30e994a5619d84df020605aa39cc4e502061ce2949c70b25231d24947c35506e53e561a184e50e161f247ca51d186ca4742928d25113cd455e1ae91569f2b42047ca869e844b0aac04b85d10e0a089412b501d8082407238cc70b0f923dd4158874c85c7049c28482e30e3205f27d5c5630c8d0ae67d582b8a51b18dc2a8507384ae094c01c9072a517006c00880b0a5131484944820103fe37ea944c1fd0a41466631a84f323314a1e01c8037059531f6329865f18f948fe91f8746a50b38c46fc80d71ce94a0e13c85c52503074c2ff51718bf645c28ccc34923321ac293fc2cf007a0b3293ec279205e09fa93dc1711ff147be8f78c3ea4f3004c00580b2a2630d7c8988708a4ef143c1b2817ca4eb0d2432084ef0d6149ce1b29130995b0d946564c1d983a316a938d25b00660b2a937c1f91be949b62e98c3ea4d70e7c1eb5211a42249a62b3856305a1499e8bd8bee8f6f0d6c28583730e221eda932c5ef017209f260ec429183906f62b485e6823b04740de82d0a4c7476c35c52618346068413d525f8a2e1b1a92ec34722e604847fc4e99a1b60d942878e9899f309fc67c827aa4b70b2c92181bea4b3016481d52578ada179a92ac2990c7218a48a546658d2a1992929c26d209d49468c38c5a828f051c0a0801ea49f492c0338278a49b0a64868518786ba45f24a2c693230d250e01b803905a124164a189050ca62512925c27f04f249262c981e29fb713b47ed4233811e08ca923c6350d9243f2880c4f5068e4402922c44f099d47a61a3811d23d1490631d84f124813fe69218ff905951bc628783651ed21bc2921c2cb0ae20b3a8adc29922b549060908f6ca3330b342b69198a47f1f4c85651e7822e479a91ecf730e9948ee28c8149031544e614c9138a47306bc77952378b161b1a91acf8106e548ce8b78bee8ed3142c3b4523180b2017413c509b8276426a917c323057e094a916c3930dee00ec12851c3868a06e48e15203868a06e4901522b813605a2914c34320d1489e104820d03e63bf2912c6511d8539a61a18f749c9b39a416f8e4ca4471134314919aa44319f4368521f82a6120a2a5c54b17dd471e1a291c6a3af0d9428791d721b5487670782011bcd47e61b291f8a3930d0c8e4521b85320b9a747ce8f01ba38628c0c05b2301472e1a184e523951f363e68698a43332bc1058cbaa42f408436352158ca63b0a909c70b210145e68bc8df4a2ab13c48aa5211a0421b02841c3431eea1c4c841520f88a6133a906c50906ca1f1409391d6a4170d8c7a852098bee316a15ec2bd065d481e7808df504063b52902c5b1043d39761a18e5ca40700bc12851f9845209e47ce80b90bde47e4656520183ba09ea8ffc27f04f2) (ReplayFast.packedGroup 6 0xccc96786190e8e1d243e987c90e9e1a6c25384e10ba21ae48bf8f8f24110ad6645802b056a4b5487e8631069e340c9338225045248b215acecf17de152c79f8bef1d9e4b54015854b16ce2ebc199928f052e1d1c3a487d30e6a1f24963854b16ce322481e8c6b09e20ccc8bd834b0452069c61f84e10d3e1a742e886131f1e05c47b641a7869602b48c7825101fe069c15a4f6b86660cd45354ecfa5aa00ac1b381cf24ce47e47674f3fa5822d9a767c18d13cd323619c869e838f0cf40e348fb873e10fa10ac2150d0d22d61b390d08b5b32249368ac4844b0d34842402ba466065464692d524ce00ac112854b1d9e2fbc47d869104520dbc0af85ad081622d436d834d065e45d479f8941175e3ed48b0928e9e7f0d3477785bd0c1a45c22d6c6c91911089664686970db6499c01592d50a962d9c4a091751d9e16b45f7913d25ba17ec19c88b1175e31ac8cb82f306aa18dc1b98fc106260892646cc8d032923ee199833711f53c568f6917c9df30d3431286ac9d1f3dac94748b59f220d3445a4e43869a0cba646d127005516b60d985ad0436088c13a91ce8b7316e463ec4c5165931b694b8f74965b13b4596840c983b15bc32542258d161d243e4870b0e8e05648408f750e9a089464b4be184a217145d8c56d0bc90ae619d82b89747069c8c442b985724a525bdc09107c92cde00c8015019d2cb61bd843e920b02c412847918ba2095237dcf950e9100ae0158c8a8deb183c22782a48d4b0d342f190731ddd00ae0158a508b03194c91f402b80560652205c40b166e4b24596440b88164b245d8440b97e20bd45bd424b85420ba2124c1cf06ce47e207bc1cf06ce3e72079c35b24c503b622886108057499c076834d06264b5407b802b04961b5c1b6822901e6155c13c8baf04222e8c20540f383661b5c1b6854b23c62ebc1248f9d1f36191c0c381810dea05540794249a3c62ebc0d882490dae08448cf812f030e03ca1fac4011d1d03ce2a585808057499c96a80ed069a03dc1fa80f304aa0db40158f9d1f86086a015c54b25aa499c076834d01ee0fd418991e3175e03cc12486d7030e060401582150b03102c4828c7d0ca641f46468b6925ba31b2205ce1901c6390a200c0e701d236fa015c54b04ea499c01592db0446467c03e8155234e10fc60e85ed1e290fd636b836d0452152c7dd85571f323e6c5d786470a9602dc63e8f271df23d5496482af166d03ce93380f725aa0db40798f9d1f32086c10c858b028301f42d940f3a5aa499c0768313069a1b5c07b8141175e02e404b83190a9603cc1fa80ab006e10f48f78e9501ea3c6415692c9166d0fd6820827504920db41148edb025e0324063824902be061c1fa840125d2114407e81190bda1842200c5af183a3d0c78c82df1d790fd621f840107ea16bc267845125d105060638249039e4bac0a3913481ef4b5493380ed069a0db411480f70282160413c4141a5aa499c076834d062603dc0d881410d4a2ebc36b8181081616c421f8c1d22d91a961a685818dae084c3434141849208a42ab91350282467a07bd26725aa03b407b836d045209548f9926725aa03b407b8255069a1b5c1b685811f3a17142ff85a7043516063338275005616c410a843f183a3a3a015c22300fa10fc60e907f01ea38ec7958f3f1e7616042ac802b1fb2166a07bc34d0626092c8f180f684930db42a4854d0bfe498207bc6d706da08a407b82790492102e36b8686849316c410a843f183a3a1c06e8e0a81ef025c36b8baf0172152c07985b1087e307478c8b6705e62fba079c2230a9601bc03e843f183a3c6407586fb16ce250438c8c8881db499c96a8229049209440d8819f1f1e102c1b6815f0db21a94076868f0bc617641978fb9045209440d8819f06da057c8cf8baf087a47bc97280f720ba45b2076d26725aa08a41248f8f06da47cc2a5926725aa102c36c8229049209440d8819f03660db40af919f01da4b94323879101ee03cc5f0905d8366067c10892e9087a47bc747ce3b01c6382a3c8c36d045247f40e987911f3909260af92d506da499c11482490d1e0cbc205854b0db2421495885d925063ee25d1c0b718f9092620586d525aa0db4933822911622e8c747914323e6450c2a5815f06da1b544588229049216f405585db233e4b9497485511f3a162c10d4e8f8a96499c96a840b0daa0db44588ba3045206cc82e8fbb04f2074c10891fd1f360a9407b818b0a322ebc63e8e8ea3fb0db40af866523fa0cba82ed267036206cc2a592d508161b540af836d116208a493e919f1f3a03b497287910c8e03dc0798be18daa1bd637a821702ad1bd6110807d087e307478c8f071d7a3cec7a086f51d292e8e1b681cf1f3a3e6435281b101563a448a146a586da073c7ce82290aae03240638be1003e03b43c8440ba5aa0db4933822908162e8c7c782510bb206c43528fb99f764a0413c46a582be0db4114868f065e177c2ec85e31f22031c8cf83e501f61a94681922c97c308a42ab829f233d2e8e2a5836d045241745d18fbb04f2074c5f085d90bfd2f86114836d04f2057c347832f2286084c10886851f723a7c07b8156974741740af836d04521a3c19782950a9602e49768f9d1f360a94007904107ce42142f18eef22863ffc309867d034e08845b3806f012e01f460e80eb0df61c2c39a917f0676)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c19082e7065609e42be81c90982131c6ce852f15be12042478adc8afb1a543489328839336146848d97082a2b6a0ccc217042207240f38ad90c0635a46ae819902a634ba0ccc6950d22014c83c82db1cbe15d40cc932f1b2d072656c860303ce054c99b857d0f0241c46958cf300b234d426084c705ba434c24081c91a5a09947ea8d30a0e341e48388d70a66f054c1088d291aae0c9c19082e70982131c6b0848108e20b7c03e8b84a66b359402b8d56a667356c02b8d74a65316443034ad98f2e084410b81e7265235a46ae8ad91aee434c10b81e70f2e4ca46cd53318d2a1a4c0cf85730aa12b6610b821115b14cbe12e860695b335746b4869506561a4c1908327033e15cc1e485511b360ba42c882dd04f6365c1328ad8a65b15ec2be8d58a6532c24994532b9af2338c6ba53299ae219bc2995327873610d437b41cb83ea015c0e5404f809e07d413181caa64b0174019821100fd4c8e2b79314839715f40e551938d22464a903c0c10856463a85dc34909d642ea3e5c70b0f921f2c3a651c585f24a3a685c1eb1a153dde1a28f77238a180271ac0e31c69379e90381f703d6379a990c3df08194c7e0f38072a3b7476c84a51f98a0247e484a531d892a2f8a98dc5111e194c6625e8530a62f10c42178bfea2531404894531589ce3db23e1c56b0bca1a543e150a39cd2428c0be53138a020ce429287850f921a743098684a62342a43368372a61f18d4976530d86de1b02985c58d074d4c262eb90908c7b177431e86b0a59b0d947a8526186664b32915c33b02d5469e271922a9f4b081c7d25123804e448a355c34d0d5505e61ae8178a2bf042c8d3504b8462457a722c3631c890ca61a3904a81db0a8c0764317865233842e8831704ad450627b91409db7498476d4a1d824a28727b2c3371ec94c1e1ad835706aa2b92982c2cd2607267c165434186821a7291ac13f090526764ce87c513693d9691a816c9cc7042473149e58a02140c27e89e48efb3e5c3be4ef79dee42041918f64a03f0d6480f51b5817e46d26dcc0dd01b203846dc53018f0a14926d8c0e901ce36c2933d2670a494bfe2ca855096372c542448b1aa5fb29cc9068a8aa5f7039c07080e91b614be628187090e163da497bc78525eb05fc07085248c8711a432192f380760e3a8c1c40923053c1610381ed1e0928ee26a84d314754bc63bf8b8ea5df131425b8468a5db0d2435851f9a3f21f72894d1290a494bae28090948167006400780b2a5d30a747e052e583d207fc6f652c1833e4b0287dc34504a643ec12b52db89ee1ac296ac35b0e8128fe26b84d5147d45ce1a39172821f112c087462f853a18ba8adc15f22b54b261278ef2a4334864104820d1ad14b1e19b816ca583068c129496789aa134c5e5495392ce0a4c4a949439286412295bc5d119c1398e2278e62a56708fc07a521b827e486a517c431145d255e4ab877f12c14ac62b18567059948be2b2839097db135c2698be68fb3194c32f8bec85cb1f641725227923a026c5e949e389b21354269892693af278c248849713ad278e4ed848913c536de6db80e71bf132161a2922e98d33214248849718d13216642848918ed37ee1a4910f0d6137be9138def03ea082c6f44defa44e37bc0f88dfaa41f0a6c193829d241d411e0ae86d5208e13dc2674ca5833e329294bc5030dde05ea412c291051a20925dfcbbf09362fb2087c29b021d032e2b680ca9cc70a6c731492d89ae136426a892ca51b2ba483488ee8c5f18bc7e05283889a12028cec4d709b2134c49c4037806e4672940c56b0715460e2b59182a4fb0dac125526d80be00cc03f52678e2a05f28d4c3592351498e01991bca4a306040ab52338ade19128bfc1bb0ac636925efd17f17da125c5ef522d8ada0b42904c06100c6486a4a9c29112a547f626b84d513912f4626b84d517a147e63b18524a3e7151c29e8644a3df018402c8156a3db27bc24b89dc92ab47b4146829312a947b64bf828b12b1473e6d183391f05463e28183592313149438a817e92cf25641478966a30b46145f284951785461624d8497177928be2178a2e986f135c26a84d3186d45fe248848917c945864e08497138d421694a90a322ad3eee00a800b0245189e313928c9e7f13bc95b4c9789de400c356479186861c2c3e49081192e025c3c842b98c360ae215ac447227d00ae0159232834f04ec0ed82ec8057152c15a869125aa0dbc015815d24ce0d2c114832f052a42144f3916116ce1b0c36084fb0bde2fbc7dd8c5b1e7e0ccc38b871b01821cd437481a7083e30fa8b0c2b50d220dac015815d24ce0d2c96a8229065e0a8407b85fb0aae44f484291610366465a8b0c1d52076094289ac11502e943462b08fa0a10b06340154fe980c23fa40a6402b8056079c919505d801a4aca5f8c00d00160332180c2fd06022fc2355c5df0c621aaa0a0c21b028208627ddd251175d0b8e1ae82e282df0cec26f816e84df04c41374fb98c76425a7bac34b231d0ad615a9232823f13c41a580a7023d3b3e0f78e049d130d8c8c246f18a3241f235bc3670de1129e14b82b8856b322c0f38bef056a152c253926725aa3a245b38c87175e0ccc96787470fa61ada744c229044a0d6c07b8557017217bc61f8c5b23de3a2235bc6b718b5129e5f782b50056499c1a5835b02ca152c5b38c89190e) (ReplayFast.packedGroup 6 0xc84193839b039635dc6b2858f1afe0ba42338d588397046c22a82a706320c9c167863b0b7635a468f8d9b0ce6001202ac1f121a6366a027c04f266215cc0118321064e067c0748cb3195e06641de8591197632ac1748cc905ba0152027c39508464cc4027858f19e5013e998804f01d20cac1908cab1976162c13d8cc308222eb2027c0e9039232ac66480570f8232ba01bd3310ae6008c0cf80e905e200dc0e5804f1965072e65d832b06420ef42c88cab198609ec502404f80463efc2e8832b0632095c0e48573266203a4178803719761554027808b04ce32ac0fa81cb04ba33243c4908d1945099e1ca82f101d200dc211857303921a54349902f198610441eb8c06809f32ec34a832b0d260c8464e804f195616548178cb3198609fc5c18266806f008c7df85d106560c6412b826b006e3362135c0231f7e1744195831904ae0c84135803704fe2e0c585828b148100de011901d00820c9c263819f006d09ae50b826b1af5285e01183c924d909ae17885d100463efc195831904ae09ac1e48d77136e33ac52049b784d60f24011901d00820c9c263819f082a341401bc059011640ec7ee8539006e03f2135c02324da09aa178c02301d24cc42ba8041039213041908691064e06642c5858f1a020f4c1cd807f24c6016c83e818b05e226dc50b8b838826104468649b7980a302c5c1920d136d34066598cc3195616fc2088265215e3eda679c3d719e533ee2368a4c99e70724011921914652bde195831904ad285e1358d7a9303359419083270b1e35fc50b8d58850719d433d8d6e84d700cc2f781c900460cac2608321264a46f403f8d591a0a0a0c02d826b15ee062c060898099d7082c6b24583a0fe160a66cc69506560c8434885ff01a6164c13c4bb1841635b25d6c26516152e2e028841320a52e1634a868f17610016236800519a12dce0aa8d1e961334a40fc8d2a95cb11b46b04a1785d207dc50b4a219aba0c841938d6905d207dc16e8a1e92fb35ac1078cbe8dbf07dc85542d9980e17dc61141c987620e6c16c81c9004600f408d92a48833106465983c11ae90b660e483b100460b642dd441987760ecc65b42d98046407425c84c7225d072620c82d90392173665d83bb1aed106616c81c907860ee4659426784ce2c2a16cc3210b9a0164260805b031601740e4832b064e0b646828d591a5a09e413182f11afe0b8456d80c112f90b661dc85cd06420164260805b00ba0724011832b098e09e499882d90b16121c190832705e213040c586df1a5234c46958cf304c610640f88a068dbf1b7c67d8d011442343a36fc6df1aae35846af847705be099c56e46df8dbe35b46d58a2183e211dc50e42d986420cac13c8d091aba098c6978d5d06420c9c16c8d688b9b008c01983b100fd085e1df83b31aed07261d8821703921732502c1f504ca28223dcc02303320cac190819f0ae64cc41de85911aba365c13d8265141207c46b442178786066410b47a98cc616fc3d487b88fb30b7451045cd8762066465d83bf196e008c7df857306560c6466c81d99db2095a02accc319560cac190827b03ea01520e4c02324d906660cf85670e5901561328a048047066402a80230392130419384c7033e15cc99883bd03a6075c0ec8d7508fa038c06e8cdf1a0a0ffc83a808b0b9a03f47ee43bd8d2a1a4c97f419981d2015601181c9033232cc2ca933080470724109819903ce1a5434984c1098e0e540118cbb195e15ec02a867b0a661e5c80d8465194615cc998902f03a6075c661847d2022173464e439d89ae4c4a02ac1c90426066401183b91975008e1dd81c904260ef46b4804b1b3601543ac86f9263e008c6728cd108aa03a437b83ff1b0901561de81c904264cc46cd86950d2615cc8178d9703ae074c2ba839d202201542358d090b9a34ba1dec1e7077a1f6458481e7077a012c3cb901b0f3a0bbc0748ff51c5a038c6918d8d19d603741ff90751a1d1f661de81e71ae219bc299879720363fd2303c3bf196d093e34a868f000633ac12792568b071a5419583210d2216440c482790c0d085e2b980e319ca43240748d84839306641108583039213041908327098e067c2b3872d2662169c2d4858b05d2085c23e869115c62b943ec8b8b170a19446d747d98d220be45e387d91b5d2b963488b89184e305c32f8dae95c71a3c56fc6910da52b668788b7316620bd45e14217864e0c84174819f0ace1cb426084c7077635fc23e82168b072b640e4819919764cc4655832b06420c9c2c582e9199209ec2c18cc28e5b1a5434992b88393066499881c91aca163411041c9a662066465781e7072a2b646b4858b1ae2072439687571fe92b660cc91188cc315542cd446785ba2e1a10bc32b064209ec3488d591af60b741328ae315ba19445724211877235920e4cd571ada4cd472f419982a607240cc8211042e079c56c84c1098e121c996832706420b9c1d883b9073635946ac8d2d1afe1e0416d84710cc22eb468e84670d092b660a98199076213042638d4a920735cc3388dae8f0319bc33d8d708b070b74481457d99c636820e4c153042e08446ae8d691a5e079c0e48d770b1205543c98d1e8393085c1088d5d03320ec40f38153039209941318d97031234220e4cd5d1ad234bc1d881c90312365c2c181551a3e19842388d9a839335746b48d2f05b6)) (q (ReplayFast.packedGroup 6 0x240c7d2421586420c9c17441ab9ae60cac2608321064e131c0d5805900ba017c02d8d1304f2358c6c08d3905ce098c16d8daf090e11dc56e41ab8356358c83f84c1098e11f46c08a1d004635546b981fd1b5e19cc2368c17042a28c250ec1a10d2a1a4c1dc87d59b3a163c2b285508357008c6aa8d7303fa054c69c87d51b023a9c68587290e4606aa3eacd39038a008c6aa8d7303fa13042638daf090211c43ea821b143906ae0118d5507660ee46c98d9d2182338c67681ab1b4d2d068748b41169133ce2158f5c99d70d6419b84d925f205b266fc25704a6022c7de4cd986ce08a414c8d472366058c18b9287003e48249544cd186460c541654c1da30630743584cc18ada44aa65bd27d22e1328e0899026993b39147b38fae98af18d47794c3d866e4712605c6d90ef5301636c82248b333da42cc4bb18a261afa135c33704d52eb626a918e85cb0a5c1724b858a021a625c1d17903da081c78545218a4207f410081e91df91da61b185f701861da2584c02325652b961958ae495ef4b9407a46779d9607cc6ef466d95ee19dc7a6866d1e3d19de33486771e4d2bde7928f550ce23d2a572c02304a505a607f809702d129761a490b6867f0cfc121816c94b70bcc1998e8f22ad293e36482248f0f1d843c34a17869a3ec2502c371200d013e100804e936f3da48ab497d86d245424adc1151ee91f067b9911e8eeb0d6c3ba47b9869e05d23d8c1bf05a11e2631a877d86920b3a3bac33325964b3a32ac6d900550b8e14b82f50caa0b8a3accf8102d51d5e0d782d08eab107c7d987088df342a437bc6130da31b5c3414699885e14922ccc483024a3d62293cefb1dfe11dc755446789d6144c365853088c73e4c6d1445f8a2211fa22dc517099d1166281835d24cd099e1338e68886f1df404f4411850648a21e7c19b033a0c3a178c0c119590a0e04d875484d70d6c1b942679f2e32a20ecc61301fe46ba0e4c5d10333025c8e540738a7a15142f440559f3e11a2010c6770041013e0fe8f1280970ff42b4838b08c6117c35187c30a4e10da01bc041004632c47a74023898e130401181c90ae6407499882a7006e012c0278d6700aa11540398d85041606642ca8d751b1a11f467d41999ab606642428cb70f5a36320cccd5b041635d48698d8c80e7012c01b8d67266207240cc858f1aea36347528d5a80ab012c01b8d672662072402a8d850332163c6ba933319a2363202ac0370096359c02781c90d1e1a4410585330f363f34252851f0dae364a027c0370096359c3398d8c8097008c2b98fbf06560c64039804b079e0a0c1e7804b0cce099c34786910da209aa025c2f1009e0f14025404f87fa2e12025c2f103b201540258267004640740278e8b006e3efc0e4832b0632104437b83ff04ad104630982a70d1e1a4422a863b06f610445298a5d14b628fc28085250f0a1f248548a288823083c22d41d980aa012c011901d00820724260832109720c9c26383d124c64c94936807f073638fc02d8a351e1a0b9c584818b182e2e24093895a80ab008c2b98fbf06560c6402a83d119c6076202ac04b0046407415393310ae607240cf8055082206641de8cbb1aba1eb46cd4411996635dc1e7898080ab008c7df832b063201540258023203a013c74582a70392115417883cf1a3e00160028d9a85e315cc0118fbf06560c64039ccd503b1012e0119331039201cc657804b1ad206642c783cf130235c499a839b08aa1dd2039c023266215d402081c907a249b403f839b1aca016c22a8fa31a55012e011901d009e15cc0e4819f195e012c6b283bd078a355c1cd81fb0c7628d2025c023009e3a2c68d8caf004a15cc0e486950d26012c6b88ff50eea1d643ab84550df21e7437b8e5b00e60ff46ab897d205e16646b64267804640740278e8b1f7e0724993863b04ce3f5c1e883cf078a2e1417884111a3635ac6b48caf1aca00942aa92190f61104622a82a70822116422dcc9f196600146644459841e2952208ccbb1aee012c6688d9a85e3008c7df82671fae0f3c141852f04d50a0e3c08d6884d719ec6ce426787fe0ff457b404f80463efc1958319009e015637b83ff1981013e011901d06320c9c84b4037806e01542cb9331004640740e484c1098e3f8c02782670f02293c51a839f08f9099e02780370046407402a85971fc64cc40e484c1098e1e040fa859508fa305c62b837b084e30f20e5c3431f0632a2027c46b0396392c02741cb809e072c237846d02a634d20e5cd7f08e2054c6964037809e008c2b986950d2613042638485039640bc23e803714822934133824e806f15cc0e580550d2a1a4c8178bb10ae6013c242803704cf10444db80e719bd093e6bd846d1b5500de2b9804f090a4cc40e584c1098e11f462a869118c200dc13381dd1736197c073824e84cf0a2c58541cb898215cc0278485098e11f402a85970046072c13582671d160a0c34281f514a9072e2608573009e1214263847d00aa008c0e5426b898215cc0278485098e11f402a803700460c84193845908b60ba4347869103ea293450f8a5914ae1f147c9869883eb07d41058d5684cf34746918d1908da07d452641cb948e319c0fa8ae51ab1015602781cb07a61ee46bb857303921a5434984c1098e35a402a8d5d205e365c6cd847d082211b462a41cb8f724cc4011901d0392) (ReplayFast.packedGroup 6 0x600080050046082c1008d3c8003008483f8045004200142cb80230996130425c84c70f02000469f857b00ae0a9c26384cb0046130425c8d3f0096068434a86930d1e1a4423e8c171462306c342856f205e15443268d4f03a6115457c84a10bee386a02bc001098e132c01184c1097234fc02580050f0201142cb8319064e11f460b8b4326061a12025c02308da354a000c00500421e0402281a100461a54349831909821a4419384c70ab2012c2b7899f0aa20b2c2ba859f08fa1e643918001141e2d2c5a181ad03ae00b4593865f1a450006002855900421e0402286930d2a0684025856f0aa215d42cf879b1f9a1e5c80d87990e461a3c01183270632267c165864d08aa131c260847d0c261a4402b81050b0a11b40008a31183630641cc849d032e074c26b834115f21f1c3e98e44820b35941568d1c80af06a46b8404b800a15640108781008a06840e2859700461a54349831909821a4419384c7059a012c2b585510aea167c23e86850f2e305c51a8c27168e406c28381d700ae11945c4846d06be0b92025c023064e0c6416680050f0201142cb804b1ad636841578685168d012e00285590f02011402580570dbe15ec82a87970f3a406c1778465020a053c6954105855e448c6998151198d012e011832706320b34022823f15ca299a022c005004201143098023064e0c6416683c307720efc83f8d41020a32cc6ba8ce31af2008c6a08263047e29b2022c1a1008a08440948d6e808b0f0c02281a107720efc0de804b03ea15bc1de932a83eb15f46c541bd877206840de83bd0ade160c6d441bd8d2a1a4c6be8d7b0ade40ba025c67b0772008c2bb907f1afa35044cf82051a3a19847ec8f88808b068466383b9025232ca010c0050b2e0084011832b065a0c6419381f5037a087c11e8477048601141e18ca7198e15bc4cf804b1db20b2c64f8cbf19320964156824513e5090e1e18cae808b008c19383190c260b342cb821f0786329c1578044847b00142cb8023037a087c0fa8a3284371bb410bc2f3251d06f60028597004607d410d8a3306420c9c0a982e70046165c10d81f50b2e1e040de868514a906f626384c1090200d4131859700461a5418c868f064e267c0de82cb05ae4184108823d04860ffc10b423d8d2227d450189fb13e6197c0d441ab8d261a3c2b78646820b0ee402bcd7d055e3592022ccc90046329c6578321064e32ac17481eb14190016002804500ae15943498695020a06ac2a485b683571a4c34a810520de1a3c396855104c6179c131832b0642163c13d86930d2a041412781ab0832430412189fd004607fc1048d3c8357163c195832104f6093c3498695020a1a4457d898105b206aa082cca50479015e3478adf00410116002802100461a4c18c84c10d1e0c9c263815302aa0b2c340802f0b46120402280570dbe19f47d54057898e13042408023064e0c64165870100ae008c69e8d2b1aae35c46b285cd20c9015e190832705ce008c2c48d271a5a34a469a85cd00ae04122c4c0230e4a35846a98d7f0b9a16243c9472585be11c459547018046346c68c8d171a2a348c0fe805302091a0601183190d2a0cac34782510bce1a0236fc0230dbe34f46a882b11a2d1b7e69082af0566346a2f3c5610bcd1a0625c84c709960084347869110f610342b28035072214bc91084688b9b07f40f48d56847b169c87941a98046354c1568d22820b19cc3dd40058042008c18c83271ad200142e692d70436017434086df0596008c6a48d1f005a07f41958319064e131c0a980791a5e03f4077801f0e523394128823d0352299c39280e70e023614082852f092a29aa394c08b1a120b5c1ff80e11b091b7e0aa80048d0300140118d490d0235a22e6c0231a9235a40fe8319064e1b7c98285cc8dbf008c6a482af055a36644cf8d1e8d030ab45b94005804635246b481fd06320c9c1118005059a366415785cd8046352413189f3047e08f434040058dbe35dc2e680048dbf0c8419386df20fe0ba236fc023044643ac6ae8d9b0046088c65d81c5144100160118d491ad21a4c18c868f064e267c2b782cb1a3e191c32682ad0cce1154002468199ca378c6ca4607804607ec1038d3a88ef0f0c303426589ca3d9210bc21704c90b5e25c84c71c4909965848d888487008c13282431a99099611f823d19d1098e011832b063209446f18ae48487090c66b424f804632ac6538cc3197e08fc1328a608357008c195831904a6131c260847d1986093c0d583bb1531080e16c8afa8357008c6a7823f1b3d04a62b783bc8043008c6aa81291b3a08540d58ccd004241fc7d28d80804304a46d780210d0236746b980231aaa06ac6668d630dbe1ca43918f8904c500860948d9d004208540d58ccd004635547d28d810406088c8754203842a35cc0118d55199a080c6b1821f0fb104a610a8d73004635540d58ccd06320c9c6d781291b5a0b3434182af168e211c3d683bb08ee358a094cdaf035633346b980231aaa080c01386950d26158c16b85510e5a163c6c081291ac50b5e6d781ab199a35cc10a80231aaa06846b187ad055a098e4cf8d24842b35cc3398dae804306ac66687d51b3a08540d082631b020ef40118d551ae6009c10182d7004215bc6d647d5842a068413184779b0215941de4263842a068434a86930faa008c6aa81ab199a))) (q (q (ReplayFast.packedGroup 6 0x68c0cf834b04a202b4960854d0a86006c2f244db89c23232265c4e31ec9069633b81e903fe37a20d0c501220d006e00d868f0c8e0d340d08a7b1f2106860d0836d09b5068600d854d0a92150c2a784db232e006c0ca88150c8e168c26581a50342191c2d184d51111068628181a10a4a1e0c7b487d30e02230a26dc86d051a20f20d2c647069a1a0400d81950b46068c34781a514f60cbc1b7854d0a92150c2a7919709b621b444488150a522eb22d1c34d0346067c2f180ad04b1161626f810305fe08f22acc4d30a4914a62c2881481630cec834401b83260046008801b0a52191c2f480b08a53068c0cf85290c8d136e2158898899710bc44442e986860bdc1b94269834215f40d081a504d20dac17442698bfe1fd426c8843002e0cdc26589e504d2207426d83730e321c5c97b44db903a279426584d9066e067c3a387490e963da438587c90ec615640bf8f5b18da149409280b901fe108c26d426990861fd42ff84cb25b22794345833702b206840d181a5033e1ae435f87470e923da438587c90e323d6c8408c6d0e4a32a415580970e0a08ec17482ed0b463b2c188812504a209a47ac89648d7f0cdc0d083730e320bb438b81251eb220522ffc1a1034a445a2e6c6130d7d05063669006802f005c45f81410fe916263c887168283191c0a088bb0b9a0d642c445cd866e473c39188a50c2617fc08d85cc828322ec18181408f030d143c04141904215242a181a1033e05022e6c1a5033e438200bc7f5117e005c3c083450b991e060d2819f0eb30b340ec82ca8eab07bc655475385e60ce48b4869c8e53135c19c82ff0f821d3a392c4d721511c8e91e83728d03057c3404701995a499486d46df8a2214c235fc0ff26291aee28086b88d031a441b88f908cc313dc3dc46478b9a21b2302c6531cf517fe42188bb0c3222fa2f4c5e3069a4b0215ac5110569173614888348b4706840d29008802f005c45f886d0326210c148828d0526208419e81a1034a067c6528153106a20f43fa904f10a2167e1798791252116260c888148b0b02fc41e44db810a055a265c35906b62072245c2970e710fb62d8868485cf139c29840178326005a00ec4350a61005e42186cf0322005c401848b05ce203c00e880b044a0a443fd401d8fc2004400e809b23be138c1ed84270e1e1d841f685d11e7e204409181031c45122e008801b015e08949454017802e006c3678191019a210c173848b0022132c11280af0b0a136c14887e28b0b1b3c96144db8022007409184db0182224c41581030132388a26dce1d1c8e0264081882e8997005c00d86cf0322033442182e70916004400e80b10b12048c44483590666056c2cf84db0b0a1fbc265850d22fa0f6c67f8e651c8d16161ac83330b0a3c54148882a8b3f1fcc78a88928b1315342a18d031e7e0d342f445858346067c294c34d04a1122e0c886cf0fd2004400b801b019a2184060848b044a02c442e809b1c39122e3f48011003602bc41480991c390eb63a983ac85cf210c36781a1033e14a417383111a06204440182f305fa1ffc3fc857d1026122c403857780fa4812173c80305e60bf43ff87f9034a06841738153194914a63678529060a14a442186cf0022068c0cf801b0aee08941a689048aef06840d185850b3e143c1b285890fd220a4424833b013215dc3848f690fa649dc6568e8905be02e435d88368b13167c19982f3104e1f9c04c85770e123da4178884a8aef00442c4816701fe15da2cfc87505e6215a2c2c1a1034a0ba22c1c0cd094114a642186cf0622340c1a9852908ce160c2c291eb10c1160e00b801b019a0c44367854d0a92068400881a3033e17fc13e8825044a2412294c6cf0622340c2a7801d0b06114c2758fb1063e1a3c2a6801b0a52133c1f983e48b071b3c1888d03034215f42c487091ed2160a2c4c58505e61f9c94a884c8b0b1fa494a88648b0706842be83530b060bcc8be88608b0745f4425457d827e0bb22bdc6331ed915de36784eb1e7e18cc344846919e24c622bac51720f9156640e8f59116d151636c8fb089971fbc06087e0894f0bcc253423f86ce08a413f815d06960cbc14f82a1047e0284053801e8973190476844a19b7236c46e580e31c3d12762158aae88ef027404d88ec88cb09fc895827888330d0492543bd885627421ccc491128d0d06009800b01610c9e650817c8643046c98a431989c6026c7b242ef8eaa41a2172c50508520e5c21042d9866e1f5c3ee870b0e3a05b406c8cac846308c498442d789ee041c0ba424f85ae064c5d78b7d09ae13545da824f17250b5e5be818d1346064c5d7920717350abe1ed84270ec20fa2156c2f10e2a33ca0a1c44f02861202131c5032369093e146829115c229f4121c5e322b908fe11482791f1e3304128423d866e1d64135421f86f62e1a108c4f7219643f40de8ce6839b13ac28885311e7e18cc98a8f0d007e336a024c70b0f9239a47bd869c804f009c0f680490c0a073203bc07b00ee007a0fac6ad09661b0a0ebc3b5086640a482941c58a8a0a642a3853d229506f61a68ef90d563ec42ec8550835308a44dd8f9c832f162c82f41518b8a16442a840099cd200248404129864e1a3c18c802305961932082c51104b5015e01d9183072615bc358404b8b8e02341f24045875615141f240218a2e1afa002c05f0f3d) (ReplayFast.packedGroup 6 0x1fae439835b031a208a291c817084a148c2808115031a21c4330809707d222341bd883910fd148e40b84250a02126c08a818d0cc2025c3fe88010fd60dec42d883110f2148c90348018a020fa23f5c85f110a10ac3f547fd90120dec1f4880c884b109445e849111590fa61bb84d5085e0fa43c38524884b21d40c6838306f61ff44378125027a04cc09f801f084a224442c84d5085e1162212c447022a13c40ae86910a2e133c0468661111e215421288108ffb04542788377101a206c402881f1032135425c86610f821ff404b8801085e0ccc8e290c507d121d68db856f022a220424d88c710ea2322440d1b70ade0454440888310eb19842d192f290df0dec2ba8877112210bc3f84817902e21bc281868b09ae056c43a871706ee0de439987831153140c26b835925e9228e45488af092e228a454c491091222a240bc18d102d283601f899f200a1f823f1d1830fc1168e34787e30b45048627b84470c8204842344a018db6449a4fdc4ff112927c63478447080a3ffa4f2c3392389277e1b880b6913f13fc20d4425884a227a4ddc3591047227c21588229167031445949818856226a4b2c6d70055015e1a784f700ae198401f8d87072615ac3f040c5818a21ba43ec37708211dde17087768fb7205c3ed889a907f39a42728cf68fb70d943ed45cd8f921c2c73485cd0e990316062887d0322205c41f889a920f17bc5d848ed8a2241f244ec387003d219e3208eee90a700ec390484588e242b241fc4290fd520e644e8429107120ee3678224907320643f5889c906320243f5887887530e9c1d4853d00160e3a416c4711d79208e40d87db113d1fc640f88a10fd70d643ed47e5871a0e2c0058fec8fb703043ed431f863e09a2398c1490de103160628191102d0a0e17c91ce818b1cc414187e50fd6218c06287ed10711f9639887e50506119c43b42838e621fac2338423086a0a0c06080bf10761fb61b7826885070d643ed88850fe20ddc8ef84e305051f6e1ba83770a1a1f6c0bf47eb918a1f9639887e50d9e0d9444d80c110de22f464e917d1d8620fc7b486530e8e214c9718367108a493414988228fcb241c28783650d1a056c41887e5110a45f438b88750326137c3f647e590621cc4287868d02b60de41bb82250fca1fc441684df19ee44ca3f2c7311062064c112850f06ca1a340ad917d0e2e21d426f87eb05221f92418c73111da08941bd88310522219a483c3e711db143c1ba837711da241c44d841b0ed61c7c65649078182226a3a1c74307d1241619c911e8e6323044378193120a1fdc1ac868b02b60de41bb84e50e661cc43848717258e03640bf49058a1a226a481cf690e3a1d1c3ee911f0ce6425200ec4e9003923b644d84271115230e19b8f14917f1c7c8be47f183261fc245dc5130d9a14c23f5c1930fd522de19c83592621031628680c506ea0ddc211841b0ed61c7c7d748b19162030c05f89d091632c2c0608988804f0b8401348a594560a2c579418b9052062a123d17302420d1c92e8247059507de78f8e0f03ee3c2a44cc36721d91df614c877c8ed3215c254876891272144444cfad016121ee2708b8490eb0ddc1bc87308d03175c2a8422d8b4e06bc7b086811b4a08b4314855090db13ac4328fb106220c12432c3fd250121861ad833909ae0dcc339867914864baa42ec5250a02140c4f8849713bd215e1b1842b0bee1d02428c4d517092136238846d1d5d212e80e863b073521263668bb085673abc2368eb480ef0acc03b41ad8c1219ac86b4077a06606b2008c01100ed05460088150837b00440de42118022084211fc011047d071600881c4908f004466c48438022337a41ec011196d1cb6008872c906f00446fd48358022325a313c0110c4d051e00881468a73004429c482f80223b9a3c0c0110f0120ae00891708c6f004431b48298022467a413c0112259209600891408233004408c48218022443a40ec011200515460088550803f004400f405380a6428240ac1f103fa3772323c511075d004632382350021204e76988131e1207b47064813840e07bc6f8481189aa1162407cde71e023b740f68dfc90172e0c8bc8ed503f63bd2403c3ef19e5200e07f84688fff135c67947fb94864b323fcc36d033d1fd60d991428fe728944ac845914291fbe625906912a11fa627986b08fcf1a8c68347bb80d61eea150c2a105d51f8e0ae8517088e42fa3f0c34f25b5013e02780f48fb3145c36486c386de1b0a3eac10304791f0628b87c082531a4c09447c1827e41f23ddc02320691b7e27386de8af713bc2bd41438a32050a1dac3b5171518f6279863c86570c7419547b9849e241a1fdc6cd20ed012e1fd804a8f5b176c8b5479f8046329a3cec0231a911e661a192ac82e705740b94797867631b23c9c34724f51e061b392548d7f0c9490746818ac245fa195c32b234519de2188a328bff18cc8db45a3822a19822cfc59f0b4517a63648d028b47135451e459f8b3e134c523459f89b215344ad88de8a9f10ac520454d944e0a444fe4549869e04547ff837b1bc619822a1c4d709a6292451f84d911c604545158f7505222802294cfbf23ed09a63658304833f1a3c721401b8136472a008c86d002220d200bc36f065d004600d8011117e1fd40cf8781108614a400b88b104d22142294c3370b3d068e1ad81ca8037)) (q (ReplayFast.packedGroup 6 0x2f5a406c095101927ee3c2833d1ea527860c689ae9183134c46049c1853e067a45bc851185a125c6144007916e001a4ddc0a1003d26c620d839509051ea62bf8725191a18243d4498f8a064b54292918f0f061e143c680bd0f921bb4003c7d3215a3da47ac8725191a2414304855b24e6001a4bdc6d921f9148e2918cf292ab1e143e48c8d0e4a0a342e8861312aa3c844bd498196061d9c614493d9792215c57448c9885610bc5e448c79356125c4d848c589a613544e048c189aa30e245ec339207a1a744cd8613052648e44b048b596261d9c62748b393320d6c3a085ef06660dcc14982f312be03dc12748af851a263a456c28d1311229e22384ed1c7d2286099801e90fb1dfc4c842118422120a437c34b1945213e19d8f14907f125c633481799a23cbc168474f81a21282039c4f700e5188e05984af10de2fac45089e106b220fc7b4874710fa31fc453874f127a278411286cb102e30f4641884f0c4521f6367822510f922ae1a78eef015a4412437c0b3095e2fac61d8193127a477c3848f69051a2c643f68c8306b621ba453c1930165228e1a68d0291430644059489b892e2ada44ac7ad0aa122467d68850911b08a483940b3816631ea43cc0a7003d1aae27b81130c6a4c3c9648660816702cc43c8beb127a1aac560910b18a91aae257834d09b2315467987850e16477c61d85e309b24b1c04b8f8e80e71aac03940b391221d3a039c36f069e057434792470d92223487e90cb0c4a18c4039882b1dbe3fac74f82a501661982446c6c921fa4af4312888c91232fac257818d10f2090c4f08c551876223e26a92068d571b243558ef9111b20ac986487d85222b0241cc5df0bb21542257c4af19011e8691f8c3c84371e34199821a895f12bc3a7478f8d6e1c223a7c87d158119761b38cf88b13139416c90ac895f21e43a78623032219745f58c7f13c20d640c9893d107e139438b85890f9206bc257465d8322188c12e823517d60ce445589e106b2064c49e84e51116320c12482d9175642b486d91c10cb2197464690a90b7e156c2eac8390f1e1e9c3d085f91e2a1752445c36f0d9a0c12311c62317d5221619c8719223d1d3e3a78beb18f6278426b920718a9220e2ad875a910317d42f8875a90ff1c64135487ba4523eb443d474f90f221f4560818d17d60a4c63d893d149a1d3c19c87850f1a3e543768313068a478c5b28bab0e324a3a43ec29117d521e658c828d17d521de19d816c90eb098c7b487830a0621ce26a869890e30d0481d486f832220fa434c13721ea02023adc75b219d1c566798715230d218e3858ef690bf484c38b485b841e49ba377c5030dde098a3d9c4dd1919188e1498a4c8a77156c31187b30a7521663498fe690ab1c248ef484f84922eaa41fcc5522fa27823d1c5d50eb71e8c3ad40c5868a095a004c0c50011001e06280068eb703143ad4839818a42c229dc0c50a751e3e062878e8dcf0314373483181ce484a177c50d01820bba0e3c4dd0c42071a412c4e9086a22ea1dbccad01d70edc0754817851a2c623c8c09716591d9e21587688eb333ac06c80e7231d1d3e3ff8c54895f1d3c5b244ad895e12b43828ba3056d132e007845289630d140d782990eb10fbe0d7879087d3089429b8eee839307248a143798e8e1f1c1b986790e490dde14c88b4867f139438487c7067e32a21bac4e306ca132c89892c6818b22cc1bc849106ee225406280b906e903161bb88b306f2124444a83e910d20cdc25880c509b2406409b884f07de33ca1bbc4b1102e03121bac8b307d20dd41bb876686f30de445e476788561d9a1f7c3ef23890de625880c506f2205e1b888b307d20dd41bb80b70172226c4c0876686f30de445988ad0912229a1bcc37911824ad4062437990720de4412888a86f322cc41883e906861a2c45984d902b20de41bb8733102e1c243c187c701fe4204292874d0d3e025c21186130ba23f8241cc7f7018920c627e89fa904b0fa445984d9085e21f2411c4ef1f62207e1889006896312c4462481b8ade0e2a3bec6350ef903161f48165018a0652258c8b307d213641bc837722221e142588cf310c512c6459850107d213641bc837722221e1429284b10e26206607392c689630fa445984d902b20de41bb868d0a0212c240bc3e902b20de41bb883e90230cdc0938509064d2026226919a85730a5c17a82b88ffb177c35847f7827215d23f8c66b0d391f6e046801e8b8b1b6c01543e991661fdc1f4818d13021f6a1f4c3e9031a21dc450842b0fe10fa640b83e9118220243fe42118d9200848658591069e1b24010882f0b8a0842406c34f0cc20b5c088801e90130d3c02b87e306fe0f1440490cb0d92228c28b83a1101a0f841fc82d7003d203627b868f02ba1034267844f015120263f1805707ee202436486a31146145c1cf88249013015c2eb83f70fc60df427b815d21fa202428b839f20261542404c7e3078e1a1c45147fd869e1ff445186c921fa015c8818805905e20062d286868fc70d3c50691030fc619823fec8010ffa015a400c517089e04cc23f47fd89061fae09e80a90f0f053c330456382e2055a054c0a30152007a212c5630ac21f821f4c817084a0fa43c38873031a26ec40d4787869e17a446243e9884a205c28087eb022a1524330888b012e0fa2291c7870d41109640b84250a46) (q (ReplayFast.packedGroup 6 0x216e42d81f6920718d477748c1887e424c20648bd885610bc61548b7892e2c8215ec023057922be25f80948b5716942d5855083170db40c547018856318237eccf317b918467058e8701ae38ea20dd03920c5029e28c80c7014e20a2018c0310cc1080e10192d4847f20e43f04121889a1842079c019014f113c37e400781e6471c00380a709ae135446081211895029e0c680f3238e001c0538503047e2f4c21785250f063da47d9841a847f06340798007014e08fc9038599851a2c3a11fc0f31cc619740c68007014e481c1498a44814f26d445789b51cc619741498962800f03cc7318113238e0d2c00384d102ea0284053801f0b3208fc4b345998226111c8ec8642847f03cc8e3800709aa134c4c080f3238e001c731865d052628ea003c0f31cc6044c8e38007088e13c408f91730c86028400888a102ad001e07991c7000e2784156823f0e023da41318aea847f03cc11f800713c20ab473191c702ba19742cc87018f0621445e44599904e148e7b487d324ee04942918482847f001c51889e0800f03cc8e3823f000e27341568e6302ba19742cc8851052628e22ccc8270f063da43e985990a4743ac3804007800e08fc15680f3238e22dc3c18f690fa6098c586877f15b60a644378293140d001e11f82ad01e6471c29188b7055a11ac3c187850f1a3da43e987c90dda3d6465690ad21b6049405e800720da318c3bf8b9e8a4708fc15680f3238e148c3c188b68a47044c33080a11cc6029c00f851f12f6148c36c90ca8a471f4c7b485d91042077c380423f81e606348e382a7047e1aac45e852312aa26343b389d4917b398c32e887d8526257a32ec229120508fe0c691c70cba1e143c687c90dda21f411f88bd051a263211fce63045222d411f89039efe12a48e189ba916b04fc836487d831a471c32e8e63022605743478661012e0284053801f10fa19743c2875f130a215c350898290fb351c254823e8cbb21448b044a9835e01d487c423f8f061f4c149895681e70634079823f09ae1354254895b022a2f4c4e58b5318960d642bd8c4924c21d1c8f08c308953134c26b88c118f22fa41468243162d08fe079823f17ed106e5ee80c107b6461c20d8b81072a48d2200c28d16490b7e16f903c847f08fc079920718c10b7e3e387cf1ed21d8c454423f81e606ae0c689ec81e706341a581ab047e0b7c25484d109aa10044ad8115023e05d405088a101e619744ad811f236e15bc1c780a1114204545a892e30e8e16641e481568cbb14047ab8c2d01820bc438d86e9136103ce28089c7132a26fc19982ff25c61d9c0798747130617bc3e982290efe19744d0440185be134c26b823f03560634200887d0a02263c45a890316aa1d9c569490386660a34583890305e121f626a84d30a3e30d45a78c3725c60a343a38b030fa62874978440189a6135c1a588c513ba02b42f18f8f130d0b7e11f81ab031a0d2c16f84f112b604548db8175012e1004156887d13b627ec15692e3051a1d2c5808763170921f6156811f0ade0e3c114887d13162d342178b850f0616641e290871e2d262e15692e30e961d8c4288c2a90fb0ab42808f5725aa463c29285ef01721e0c3c6827f0fa61bb41b3887c88030d6c20085230f0a1e343af86ed24c2265435089968a47214467989be8803274c29189c685bf08fc0d5846b031a0b7c7ba815513160ab420089db051a125c58349db851a2c32200c2ad015a147c12186d90802317c39489c9892e2d524c5c9c91316261614689849393090c1de885d0f0a27a44f58e1313310b7e1ad851f05be0ab445b87830f0a1e347b487d30f921bb41318cad215a436c05e800710fa272450e8ad125c62c324e4cc6324c22d6a43ec87d16b2085c5ce487d86b649843bf8b2885bf147c16f89c919e61e0c3c687d30dda262c8f68a1d10fa266c4d282178666085a43ec35b24c221f24c5c98b130d27261ad88b713a6265c3c686ed24c1262e42b849713150b7e16f87850f1a1f2437688bd90c222f44ed42df8ffe22da11fc18d06960b7c278895b022a047c2bd8175012e0284450823f09ae13544e48c2f085603041db806f02ad228609e88a091f74a8c3e342df847e134426b84d305be3dd40a788fb131f090c63848fb815a147c4c785e31dde034c31286310f5a12fc241855111f610324c7cc510ece2c5216fc4d509a630ca11fc6670356147c235823f05be02b47ba8155139a090c36b8401855a317c200898e85bf273416f82ad16ad0b7e199835b04520ab4615842f170a463c3c1878d052602e47b487d30dda29042ab8f59215a0dcc16f824e93f70a3456849cd855a22ce1468b0a847f06ac0c688b3047e27424c3c9870ece2732459c9890ece274211fc42b19e61e3437688b2835727ec5108a3512b6047c8db856f03560e3c11f8a3f89aa2f3211fc8c90a020ab42928bd90f063da43e98263195a1dfc57580b916ee476411f4a35869628d426b84d312ce2f9c05685e31f1e2f543b38aec946b27ec5108a31855a2892515c17510f3028443c4a2597b2125c5ea4a21831a0d2c51084f112b604544d3817509aa2e1404b87850ebe1a844d44a21831a231a50ec34b02ba08a41b388590db243f48658a0f8bbe192a4fdc9e1141e256c08a91b70af6184c4648bd10a020ab42928b3313f62f6a507c9e1141a134c5f14a0d855a) (ReplayFast.packedGroup 6 0xae414b8c3d06323d943a387490e9630a404b87350ec6178c77785250c2612b2362cc4f0d8a2e72398c51f0e321be426c85cf04061d64398876f05fe1ea45cf83550632242a3d4cf850c320dec3e78753171a1bac058476f973a0dec1aa82f3063230b23acc7590ede1b6c7bc476f8ede314415c8b9e8edf4b7430c875317311d6662792dd18c51c662e7898b13922d6237cc98b0b9e001c49a8497128d173e00385cf077b10ac37c892f09b21d641de46f9885624bc26c861b0df2262c45e8eef189a184c94a810314de1c34221876f08b91be630d842b131623ca30dc42b16ad173e003851f032a272c101800711ba136430d898b0b9e13fc67987830f0a1e347d9870b0dda238c8ef8f5b252a085c5c780ff0909173e26c85cf0a02224c29287850e163d6c94a80ff090a30a22e7c9d318a64a543858749042e2e841b4923b0292444c24184bf12f611341cf857d21ba18c42a8883906463a842e7461b89b21ea427f8cf30f061e143c68fb30e161bb48ef82170c36111c1bd9113172a1c644e3826b172d186e26c8cf30f0a1c2c7ad80ff0f1a1bb494a87c90f063ecc27f83330a3e04e44e3861b06b60dcc0ab82930e3201f4524461b8df2186a3d4c4d90cce11ac47b850106b61d044498525051a1e0c3c2878d0fa61c2c3e486ed25d64a5410b87a918a2242e1bd8c2e91ef23cc22391130fee2e841aa82f306320dec61848f398be4b7462648dd8a32057c101800711ba135426988f3069a24d44f8892891e746741bd892c91bb001c10189cb125e13fc67987830f1a3ecc376821711ba1ee4471c369247605248898483017212fc4bd844d072a0e7c86e8631084220e42a883230bde173a46eccf30f1a1bb410b84ff13b623744a8890b06b61d043b483690bde23dc14990ed11c52376679878d0dda085c3c287c9207a0a3446e844722261ee246ec90111e6052487a829311b9276e3c18fb3138d272e003851f032a2d5c4e584d919e61e1438591df1eb603fc4ed8b51090b04e42bd84f30c62120c242815693b7272c5ab84d919e61e0c7d984ff0406271c5b689db16dd271e4ef80b9138d276e1ce82930b62284a4e5c00711f9271e09c9175137f120c2f78395084126ae26c8758932726ac4c9929511991bce1a686330af63ffc77786f29377135c26c891a8407001c28f8203032926864d582ad17a9263e05f8aea8f2f120423e813d1dd51bc66fc80dd1ce9186e5b88c79252a25422a3cfbb02ad080e09c86f10a3e080c2a389bf0db229bc1a684b5089a1ab45078fb08a8f273428f843f0db617b47a0861b0936125463742039316001c28f843f139a080c3cb89d30a8e188698e8bbb0c421da45734797a33a26844df898f0a0214943c284950e161f243cb47f984521fe2101c9cb13a6273428f843f000e04e42a382031dde178c27984bf081a02ac390454782be08a41b680b7033e26ec83f857d05aa151c0a182a48407278c4e382030c41274e3648a04939b10ac2188c069397001c09c84830a3e26fc36b813913963eec8d649cb87563f3c2a3853d0c9a19fa4e3c495051a2c424dfc9df22ea06244ddc181090526c6058922b02062f2a4cbc42f0ddd1e5e59a8be7122a1e5c4cb49a1977a243c59892dd1789263e5f48b3f131e24724cbc39b01e9263e96e8bfc931704e437849818a3e001c0ca461b983e2d1430d8c0c901b0c4480647fd82c249123a7c31104a11b16199929505e64a4a318c34d0c621ff2245c2f3091518865e3828d15fd160e1a685a50cfa20e4358441b883615d6052801e8ae33d5c29240178d2208a400b455386b249822a0c34b003e21e4088817481e714f42a0853f054a4052003c007069603cc278811f0aea045445080a102e914b6281918881e7001c28b834b0a3e0634079852d027a04cc0a788791eea05d421c84b502a611f477587270e9d14b600384830aa6017c0ab80070906154c032805f01e6147c21f817182e2128206bce391c12035c74240f381e6001c0c68517069647642a9813310f2053c7ba817502a612d423e852d078e1a142b78393001a160a2a9c18d0a2e1a441a5815d12f6120425f8981089a113c43c81750222007c81c80951ffa0344363832f04ea15f42a94563890645d40c4901881e7001c28b86210f0e41f407942d78546439a079c62113161b143c3800709ee145c348815d05ae02b407988790906017c2b142d78d8a1e1c0c685170696198416b8111090212fc241844d131e15c481c880c8ae30e9441c85510fc215c412a498f9ffa034436385fd10723e3a3c3c13d026621e43c3498b8c4213dc4c0813d022646b424146c58bb214d43f046c38b962dea310c0070a2e0d2c31084f1023e04540ba80a1114241f2310c007031a147c36d8f790a2e1b14361851f087a188436d80d1131623064588e868d8b063428b815d09ea02b47ba8111020e053c36185170d22034420d91d9097e2302310c51f0db6231c51286c5015a3dd48e381550bda188472080e31c2d1b16060842b0a06147c36d8c37087a33cc74387831ffa3da47d986c5230e17bc20f8b74931b0a34590498b885e261e1468b048c43261c59d8bf90c422f924c3d057167a185c59a4985a46a41fc2be498386b61e0c8df878c93030d2c0898e63145525ee25a900e92cf173c2a849579f3e46da4aac5e10bb6154220dc41b003d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7440842c392fe264a15ec2c305791fae09987ea848f0c8c12341cd8d9e0732053c333014d272600386228aaf08a42ab47bb99621eea0e2c3670389271e03090c683eb1b240fa4723866e1c8a193c359064d0ba61aa82e8908f0d1442349bf8e221dfa4d8c09f152923c626c84d511e126a627f8503135126861438a9093272bbc1438a8e931f24b42924981a44618e42a8497f851a070e1488a60807b070c01e80390cc100c60178030923f2284032847e8deb1bd422d431799c2247c18b48638f0a1f2443149518b1a11f212bc2571e0207cc6fe42578412095a49ec0350725218e7a3886291833f5c89d8252841b10942d940278b0e009a0ffc20d03fe3bd2373c0d10a3e10f445e88c0817b23fc2da40bb817a02ec373492384ea0bb206acce101aa247e2e88cce88b71a4422d491b89aa134c61a490b8ac24a8247fc39f090523de28b92ba91e70f5c2b2902091c7113420248dd9c0a037474148cd80b6017c7864817835e205a45bc42b085e2d32446c3ff04a9216e37a848083ef07dc42d8dfd03f63c0243fd09f08f9215e032806109051ea64f58ca9119d160e2c189888edf132437a4759835e46847bf47358e6a37440718e208e6b037406c8dbe84af07c46fa41db84ae15b4128414b83b6052c17646f5898e1bd41974731803e21e404a46f789ae1354621458393a21d9c4f643ef885e2c12053c33d0676246a003c0070a3e06544c583ef014e03120a4caef04c626ba062cbf3092e2f8a053c0a7018a052229ac3430f51029e28f80070292029c37b87310329029e0a49223014e14d431a8a5d0e6a12d4259847d0cfe0e7c1d28fce8a6b001c1f785350ede2fda29ac149000e147c37b40a7814e052428f853509721b6a29ac0a70292147c2c187f713010316003851f0a6a0652053c0a70189180628c81390315031628f86d902921b5c31a868f018a260428c836d236604e48c8818a814f029c062851f0db6001c0a486010452147c0ca8a7b13be1d6487d40a7829203143939223105606ec1148345000e147c05385e104a51f2e5f4849717f51ea63e587d68edf23248ce8501127a14943c2870b0ebe1dbc42b891324522f6a3b7caeb11de0ef457444b989de12e2362c42b17ad030e061898f1351030e06080c312fd188601a83d6818b031428f800702921b640ca89df14f61b1436c40c58292001c28f81950272488c37b86d70c6a03141f781490a3e001c37b86d7120623240ca898b0c411da61a28f7c8eb3145c2ef91931fe1160e2c186d68e6b20e4852473194de113409c848312061b5c34186870c7216342a880d30f591b161b886910272158c89386c50db51bde37b81948e3301ec0ab46c582720d148ba897b090647642c890a71eee1b1497640c592f60bd2053d223032a29ec34889d313be13e48ba80c5105617ec053811723751bce223847d00d241f22e7c28d052628221f7c0070a3e0fbc0ca4583a4461dec37984ef0b063f8a1f7c98b000e147c0ca871907de173c26c873119e61e34376828d0f0a1c2c8ef851f0eb21b645828225116e1cd23acc3ef0b9e0cdc26c873119e61e34376828d029244e44c691c515c10fbe2e784d90e6233cc3c2870b23be05241468293160a282448183ee8e6b2c5458b886116251cc645987198a6a05221f7c3ef16451be62c684828def277c062d05d166e45d409c8563090647642c880cf2072429c04580c48d8b0afc82246019dde18fc31684ac8b9f001c28f81950292001c242853586da08a47318139016e20a408b920302ad121614688f485eb160c34242b789e620da101c203092a126c49b4203923e125c49141498406001c0a48535056e12145eb82f509b233cc3c187851ed21c2c058837b134e0ab48c38bd30f822dd217ac4ff0856233406082f509aa0dec488448593160ade29a8149000e0adc5eb84ff0856121426c8cf30f061e147b48fb30e164a544c989a10182461c5f4929716f2145c09281a0890b13fc2158915119a134c06082f5855a33cc2969297123a1e0c1ae81250a2e3ecc0d088fe856f14d40a4851f0a322f5c21584ff090a173c26c833b19e61e0c3c28fb30e161cd43e49295136205b45f280971f0a04e45f38eef0bc6301430989df017206845bc829705ea4a7415b4485829214d45eb84ff0856147c2e784d9067633cc3c187851f661c2c3e4922b252a26c407f89c7090a2f9c37b869c8b9f001c0a489168a6b052459c43bd81361a820a4c007077a001c28f8149032912b641587268293262c37c84d9029233cc3c2870b23be1e3437685cf0a3e14d494a8601095a301461c92e3186912b638592950f92136436284ad1f0a31e2362c70b252a31d443f8c768c031364679878d0dda085c3c2870b252a04e43c18fb309fe14644ef80b903422e9229ac6f909b2052467987850e164b1c04b91df0f1a1bb42e785350c022dac24b834d16c62d3c3b485e31f1e2b4a300cb6b092e2d8c4308b608a6b1be426c814919e61e3437687831f6613fc28c85cf13be02e45b58c3d02722cbc0d0c9bf2575052637c85cf0e3205244c584d9034212b424b8c52895b140488d92e2834313646278c6503424a520a4c98b0e620d3438c86f90a32173c10184ad02924aec240848312f611341cf88390d6214d432586010fea2232256c6c5095a125c5cc44ad85fe0d3419b84d906aa) (ReplayFast.packedGroup 6 0x175c2a8823906da2b3c5158465045e090423bc06d1ff211da036c15500da284223bc51f0db249c439a424194620d24357836d1456053c0a98ff90e6908e628c81391cc6062c08b823900f2055a11cc5191cc604e40c5811706da02dc28f86d90ef60d24347815f166222f421e80b513c636446c78e3b153a0cbc14a867109fe24ac292847711ca1e0c475835f0472090438246719e323d7c3c0918b0b1e3d0c3388f3a8f0345b43c04b318a32398c09c818b022e147c36c834909e61abc35685d710422a741b68fc90272120a54ec32324e2055a3c0c09b0f0124365988a9d12192cc62488a7f22162e72036c1df00d928c629e853f14610f6628b848108fa116c092839507b23f1a0e2c5010389043e0878828965b07441104b2b896a3f7a0ffc1ff24392ca613e82790b160caa593c6390c522c5a587c1b7105516be9258379064649fa1bcc379249516a62d485af0aa12b3e2038b0f04f92a063c2870b0f061f4c26c90ff21022a043e28ace96370c8c14e882b04f50b3e1b6815f0cca20841674b1983a616a41104b17905645d258ac27522e92c4e74d86e504f92c3e13c8f9b1f32164419548a580d22292584c22f20c52c1e4a58acb22163182475c8eb092e239a495c927092e24aa581c94b193a24ba54bc49b152d2c0672e87d695ff2ac424b8aaa959b3bc423e4863868a218a481c90318ee12546134abf959a125c55f4af992ea125c4b64af389ae134c6384aed868e18d43f485dd0bae488c2a887eb0df21a1256fc947092e12e449a409f813e2ee2196c32d135d282e4e58ad694130a647dc49cb94162b7c16189cb15d21a5c28f86d714922c424e5c14715be282c161898915de27242448b110236448431d875713962b8419c8503024e0c9c17b8a089417051c28f82c315da065456f863b02361d5c3558af30526282a576c1470e7e0b0c0038adf0d562c6a575c63b22e647dc02092751bc646943424ae989122722026c1470e7d0026026800902d52b9e4e482c28fb7145c348844706f6398c0ae84f122e6001c93c84cf07061f6a56fcadf1642124458c41f5827e0bb42ca848282d3184c0b4414783ea051c57741f583ea051c59c4ae58c1e0a92569d10b16b922967ea917483eb0b0c0a381f515a5205e3bd811b068a205a0facadf0c46124445281f517e52296572818d15be188c27e851f14021b1448b84d90a4a1e1408d863b1cba1d5c4524ae595be188c2488bf315be188c0c681f517da13f4244891517aa2f9c2158e5d26012b7e00382c295bb2efc248848f178517de2fb8bd695b71f145be4ad3828e2a645fb4ad1892e2dfa55bc48918992aa61bd8bc0926f12242488936953b1944484410f8302043a54cc76717ad0d8e1b18f51128d24ce9058c5c8f47156c3d144ff8a0213fc4994a8389e6178c2a2497f812a14e2115c22b20c5051e146814712fe27242488b2094ef441c8ef4a6b88562c2a52ec4911391294e215892e949b136426a892a9207126c24b8c1290330a4455c45359576125454e41c389b2134c49b414792fe27240e1828d15ae1aac481814703ea0fbc478930715c22c9432f912883870a340e18ad683cb1c2c40c41c3838625f40c689c90a6a07941498a092372123c2d88afa8a6b147c59188f5164a1b5c5708a490f8a14d45884a498c761a0a0fac37103e9290e2df875a947733cc5d041fb83f6396251cc36b060f04c41834a358ba23f92007c00f00160532417ce05077237fa404c03f071d1f5681686ff0c990a261448bee853f0a7c0858f6e8d7b137c3ea467fa5d220aa2a2c349261e151231ec6c9257a17a43198f3f06260c447fb85d70aa21b042c5867e864b17f439343018c7a1a3c2fd85fd105620d440e84491f821af43f48325080908c61b786c9257a0c044178313101220ac118855090131b243128ff6860317f4986419d860206745b442b786de145c36385fd0bf60adc41085dd101212b2518c5dd056d00f61a784f7219a00f2515c323053a1192282c3db0a0912ee05e85ba85132c741448a5083770d3411482531f1e0dbc34891b303763b6c2fe85fb232612ec41b430186020bfc52949cb86d63ce484789cb0d8d28460848117003d204636486350d051fee17c8810833b0c0c508419b8336067438246198c320cf43fd4a218372007a231c35b08c63d42282c50521ed1d662c7820c8df71bec4824049868601220ecc1af1efe1d640ec8cd08b0316049714a1d85e620424e0c4e3258d1e8632987a08feb32148394567869a177c3fa42d384520d9c4e040ef8ace0b4a004c0ef0011218630c82ff0e45209e0ae834b002d0a0636682808abf049447640778abe01da3f8c4d7191914ee2df853a8f03026453b4379845e007a04fca83013e243a196c28512e50c56184906883eb0d1431a81f4833f08bc502414785320da40af819f04560d140a342cd86460c541674169835e1d640b482d0828f18d493f8147211d071627e84ff18b1052e413832d108d051619c835b10c20de43a487d30f921fc4975411d86ce05741a381c50532488c836814b0cca15440a287812486047400f82cd045e0af24dfc9bf2389283e554910b186104b6226812c940b0d9c81848e5813a23924fdc339066e234a4d8c9b1123927c62f7920093bb1ff400f49db98224a545a449cb8b2607824c9ce45125d1cc681c87309023)) (q (ReplayFast.packedGroup 6 0x4a5c96a8962833f1e4c92d8bf10e69061e28f8033032a044c0ab8129029b01b4007c00f24b60c6c14d814c82530a641b3851f006601b40878a7b032a1b540898f3d0f26497492181290c8a281412586dd0e6904ae14c909b02122842087c0330a3e04ac1b781950226198427b879306460a74087418389121244637414d801e053492d91ef00ce437a095c12b06de00cc28f86db032a044c0ab9211024a060c0fb806703c6164c98641838a9e150c127845912a504ae28f803300da1a4414c909b021228447fc812b025f19840ca412b8a3e00cc14c909b00da1a440848a111ff2496c28f86db032a045e8808688821f33e42fe85fb105620849168836816f02dc4ff410982c6067a07cc9631446461c52240f1997a09fc29e91f317e21ec2036c347032900ce0368033164e03e406380c914220b4408480f10d090426019806d021203e6593886906da406409a814f05a20b34925827904261a12019c18d00da03e48c0851f239a031c0878a11006601f403c84870d5e188c248848f022d00ce1a480c723020db458a9271232a2c6c019863f05a103e6036810f069203e40849019025e04d40a7812b22ea17f42fd8821059e0b4414e8b0e82570d241b685af0c7e18b458b41178912303a087c51f140201b2084c0c70192284492840f9853204dc84d901924a2031c50840b7a21a2382036c18d12fa01b40c3810f0a3e03e40a9807d02aa01e424380b70cda061c08780f902a601b403e8079090e02dc31c863b127902de311851f08721b5408b406d816e01b431780f9821e02d407c868880db043c05b81b50c46147c036815301f2042421c8117a62e13fa084c6230d0e0f5445e84fe81f3061c28c406d821e02d434480b70c5218e408781b5038a188c0c3892d06da057c33e80f90212045c0a782c705820b24414818b0cca13042a8832f045e284403681df07464a240e98a2f0a4903e605b86390a3e061c0878529036a13e41b6815f24a2055c094818301f2080c1b6815f058a0afc0df8665025502de05b8241090e1882120c117235502de08780b7090e061c28f86d50482188a05bc1870a3e1b5408780b506da045c05b8623038a0fcc265847702a601ec33b84fe88ef49441c1851f0daa19dc30843f3830e147c4968423087214941f983830f0102de09c80b714de111c8f984768d13147c21e83f48cdb0b4407886d70d1118be0aa82d1006619b2087c187021e18bc28f86d08cdb1cf434241d38f0a1c2c3c187d303a6280c3e289f48c5f061c087863b233a184c0da8623091218bc3c187850fa61f24336874d0e4a2452336cba90f8a31e2317ccf317aa0a4455545198a3e1b5a101ccd1249d06d609c8487022e00d40ab410f8406061c28f86d506da06d48f384870c46071426591d306f618bc8fa810f036e20b4336867111aa14644e6852491ab007c03a8b2c905b084c59444879cc618020dac203030e06d431181c5090e12443388387021e1abc28c85250e330dec4e646afa3a614e400f80752229146658480970a3119c626b84d9129914663c187d31502253c3e28908890f061c10184cb036b0db428c8139016e398c4c5860123e6045c03c81b50e320b54243844d0c8a49a411146218ce2132a101c2030c4219c608d91aa8c43132c101836d027202dc7318601022e055c38c926305a1080e10186710c420dec33bc6af0ced19c60c391f309960db409c80b71cc6180408b84768407080c31086708d5f0a4c56e46718c461244247837b183d0fce2a183f30a4918868e983870c0111de38c82d50905080e26581870a3e1b541b68139016e398c06380c90c02284428f87190b7610fc1018f3b04163c620c3c68f0692061c14c81372136456c827822f03ba284416741878d5e22f435780b5030e18d423b91e7105a188c1a484890c42474c890811b1f72043c0c592ef064625fa310c4fd13c614943c187850fa61c2c31087c50ce230e48ef893a8d5f061c31a847723ce0d243f486af23a64484087818b08122c2429c46af905a188c244848f07da3e345de447791aa1abc23b88c88d5f23540c385290c6a20b4311848909fa278c29287830f0a1f4c38586210f8a1abc52548d5830e18d41a4836d146246643f4829b1456031c064882914220b440199250905b146409c8e630316045c94d82d08f031e1438587830fa61abc3e2862105262b42357c2930ce326c45e94621971e24048ef8b7887e71e3437687850e16074c1f944cb8c462f7c248848905222aea23bc42f08560a4454f43f393ee27d446a8c3d13fd08e654484971521080e1018903230a136414891f913ea194c4ff41d3a21a0a4446c41878a3e1b6411c8623030e074c120c51f117a10f47a18477080e11b479541d3869213cc356862d14621abc2eb855103a6147c1f984770482273223bcf431e0e3c6416e890c87e718b451885d70aa210fc120c07d1631061e11c86230a3e1b640c388bd087a02d47a183f502a620b20c3c2390a3e1b643bd834902be13cc51886af0d5a175c31685510482108c4e683f3018e03240c38a1107ee132a1f9c36d159e28ac232822f08ee04d429c8b130c41090628f86d9069213cc356862d0d5e08e4311877b02be090406380c9030e060450884cb07e613fe75e84711e85132e1a4868f0d7e133c265925a8483147c36c834909e61ab43168a310d5e) (ReplayFast.packedGroup 6 0x8de0448818837f022448a80890522239a044c4d3022602240df8501046e4a5438587850d8a149211bc00f14ca442c59941e38912188a0dfc00f037e1c2c3c284d30df90226089815909a60cdc0f18147252a040c384870d0e161f4c39b87490f0a085c244862302720904346850106b64bac97185250d7615fc53784430e66170c207824706d20bac14a8705011209842fc87a70f561b8c3bc82370cc6182415d424785220a3452f4241828e4a54385878509a633cc2cc41e38226134c0f1813704821404123929502061c2c11e878505fa149487a854e848f003c148829321ea27ca120c4d3001e06fc385878519e608e61488ab483c7134c244862303c6140411392950e161e142928495028618047c6837f1179089e00781ff852229b20f1c4d3001e06fc38587490f0a074c10b8a3a83a7003c5698a70837f4a548998a70825f201c10b4113922e0a44474404d8f8a1c4410b403392ee0a444d9400f854e003c0198147065a272a019c1bf009a044c019800f15ce11ac09782a715ce272c1428202837f0a9c0078ae7009a044c019846b139606fc097c329025d06fe14681d2822700cc153800f15ce11ac4e5804d0226491c3be8287051a06fa05bcadb12390136153800f009900ce153800f15ce12444e5828d17e5003e019800f023a26ba025c7c70f9e3da4375804a80731c2c01c404b82fa00e67b4868b02b605fc0cd8008801f00e4025800f016e0ca4920812f8a06067c051852509ae2fd41488ac88147188c3c18f69036d003e007804b007202dc09782910072012c00780b7025e028c3e381e303ef188c2488ac683c746dc3098725159104be09781c38c4606d62488bf2825f45cc278811b088e078c5e886430fb6070a051cf690072046c00780b7014604bc7ac8125036a188c0dbd157049d06d68b984f10236111c0f1815700fa190a097c0390236003c05b80a3009604ba051c3470146008c77241298e1644343dc404b807202dc5758039001e44dc320811b059a02dc0db917306361dec019851f0db219fc67c4039806600e4025811d852225ca051c347053209bc084909b23d2007a025c1b5007307dc14880390c46122455c403983ee0a440fb851f006602dc01c804b022604a408e8e630a060d1c0ff82271596148c3c18525014622f2113c11323e2078c45e85030a4a1e0c7b48f59024a24f40ab41f7816e00e408981f70252084e311820389122f8a051d10109ea496c0ba831b0646028c05488a12462055a0fbc0390a3e00cc05b804b17da070a0f1ce6302260d1c88084f502ea028c05488a10405070e5068bf68097044c27b92470cc218d462b8789261e0b3418d829d0ada012c0e18aed128611920e1c51d0d7d00e60628039052207fc9038afe807303141ac80390522070c15b81e303ed06de0db8ef283c7134c26a8aa0838b1e0c7b48165a3ba2aba01cc1650066003c3118377007105960f181c5016e044c1a381650066398c0078377018a0cd410984f502ea02a409e82028427084c26984d5123626fc5c742138f72260c4df8f5710b9080e03a815683c7071414887ca838b02dc08983470386078c731800f00fa055c11c8125027e04f47ac81c51ed21c743c187dd157e21443bf8aa509ea02a40ba41ff89ae134c55e41d39512122454541c383a6226c11341bfa5fa2a520dac033135d061e2d5868481970d9c0654129a4461c9c2fe85fb10562604934868481f3122449a40cb839e486a007c00f01f204a408d92750c82032c1684129801e03e43478349036a00cc0c3800f01f21a3c1a481b5025206fc0e1821303fd06fe00780f90d1e0d240da8129037e2b7c24b8ab909b2080a0dfc1bf044e090449b893e848344343848f6918fe455c5d9422783a62b0a0dfc491107d061e08986611ff20c6c1918186833f1c6445e40f9801e00cc07c819f016d04be54984d7025d043e679896a81f303e40078033016e06fc4638bed021e0d7408b8a248427317408b910b06ba2422101cc4d022e442c1ae890083ff07141ae81f7822e2bfa0f1c535092e2a5a0e9c48909222aea0e2ca79092e29fa094c03315f20a3c09441bf82260d1c14c9270836b0a640959270817702ec113419fa2e61e4c12382990636061e8ff9231207503e607c8293030e150c903418785260a444fc414d8526167a097ca730e2a2a1a08bc42b018214b2087cad116f103e6019895281e3049c193406da1d6078c2c783d6801f00cc28f800f02260652007c06d001e043c28f8157016e198427b86d90f26151412b829919a6019c0c340b78a3e00cc0ca406d801e1a3c28f803300da043c078811b022604ac094859f0a9e21743c187851ed21f4c38580f9215a02dc3298497143503c6007810f02ae00cc078811709720494094859f0a9e217422c878314463da493b412992ba125c4b041178a3e00cc0a640f18a3e01b414c8ff9025d00e663489d7091212449068ba6801f04a428f803300da043c0ca86d50226055c007813d01e2095c0f1853d0b1e07fc0df8039022d061e0f1858f03fd03c628f8033032a044c0ab8187027a398c09480f122e64974054831b007641241bc40f18066147c0ca811302ae061c09e810f0066147c0ca81130daa01b40cf831b0066147c0368195021e1b540898129033e0c8c2a18157024a493c07880b9207617bc1fa84230fe6))) (q (q (ReplayFast.packedGroup 6 0x441c914417b812e174463e40bb9ed2056c1b28cad01761c120a4c42f220d043e06082e4813b0a9476f4081821e2a3c087814901021354281809d085e14943c2875f0d422f5a0b2c4fd0a0626b20a4c10f046d020608780811799043e0a48165037e140c14884d5021e05ec34c833309aa0d6428187830f1a3da43768f5902fe498488f8125017229fc17e899713fe4aac531410f89aa06fc148810e82f7135428182170e961d8c34c4165852206fc00781650c9202040bd81a106b2140c43987830f1a3da43768f5902fe085c88f8125017229f417e82330585068626a810f801e043a0bdcaa709ae481c54f41658292089c0df850310e61e3437682170f061f4c0df829104ae0b0c039829e82930a440408aa2821f481c534410b869e17a2051c48913b10206040810b151d02060b2810b04ae13d40ae8081021e028c1bd8447139a2f5c4d780c107b1028e085814901462fb46798bd68293042c12b810f02ca168c3f582110189043e08580a303ee188c0b2810b058206d2051c78302ca042c04080a31f663da436289a917ae26bc060918702f604945be85170341028e040810b0c4613f408789af0f0a1f243c18f6904ae028c5eb80c122fa05ec184812504de04540a48bf509ae124434e8bf30c26055c34290f5034e399a137c6230216080a087c6230f063da4087915702ca042c04082c102922df45f9826f21ea0a3c51341c58b8617e41ee87ae82cb042c087816517ea2fdc26b8a0c82cb147c0b286d90216095c86582950189059608581c502ca07de5fa87ff17ad0716087810b04ae15245f18bf709a628320b2c10f02161e0c7b48bf705e22f5a087c081135e042e14881c5037e059414382570522043c08581c50b4607da0b2c359001e1e0c3c68f690dda05920dfc291037d07160e2810f021618f4148828795921ffc55741c5850e0a440e24287821e042c31e8291010225dc14387ff12d50a1e1488081021e042c31e897704ae1e143e487250c2646dc1bd896f091e25a2085c10f05220204151810b050e0aec00782b70e8e3da48ee8a6d15661ca456342bb84ae043c085851f0db20a54865428792ea0dec24d89688217095c148810f054615240df82b70e8e1d247b487d30f920aec3928acb0216184c14342bb84ae0a440878549037e3da48ee8ab2856f003c5368ac9042e22a47b3829e837f02044b94165a3ba0ada087c29101020afc0b2810f0576043c16081bf15720b7c56442c184620b0a087c10f02cb1e0c7b4816512e50aee16082bb0e8d0b061ac82c1037d0aee2818f6905750b069308ac6857f020414882a3021e003c15f8f690e3a1d1c3ee82c1066629b2160d11f053e0bcc0df42bf81020a44151810f0a060aee8ee849d0ab22aaa087c96d09a6043a151c29101021e0c3c686ed054625ca15bca6924c22ac2151c291001e0a8c10b8a6c85471f4c148829f85260b0c4fe8acb04c229f214ecf690e8e085a14ac11508121982143d1b70c450a1618892c484ff0d941b08af484df04fc2488622826304c414f4261a1b617bc44c4139885e04e212bc0810e7d092e38487c70f3104ee09d8156846f02044d741e382c6078a044c4910111074e17e8a568253136426a892882273da43e9810b908a49da078c2f301e1027e0d38367060e007a040c2c3031a020408987f703a622f40948081018e042c08983710c46027c11b807b00fa004429c915f053e0a8c19191e5197a0e044154237819208da04fc4fd03a624b408985250f0a1e343768869091e027a123c63722e908de063811924a104a608989df0c4613f480c814f026e074c085892d001e0d4405a83710d2202040af88bd0a4a1e143c686ed091e027c1c183810a7245d4117882b012a0cbc30692ee813f1c2c0078237013e085c0948a748217074c05a81130102147c277843d048e0e0c125851b02160dc44ef91cd2032229429c83d7045e48dc04a92ef07c62072123c1130102074c27792b5048e092e8ba851b0d22057c36184cf0896112441483891055091e0e988bd0a3e10f405a8113001e277c8e690190c4604dc942848f15b109061498a32846f23e48868a6683a70b0c0e981130102147c276851b22ea280431b8387021611a41c284491055042e085814f0315074e08991750102074c16141e389da133c1f0889c83a717f42fd8301103a0c4c7e083851055044e04081131316188a09cc8890a49044e0c68139117a13f408984d9221214943c2870b03a6078c8ef8aa283c7003c542889314c9074e0e980b1141d04e60c681130272078c0408137053e0e1c1618829046e2f5c8858a8e846f0a441498233a55627f20f1c7b91736442c53e4139827213f40f18233160e0134362423389b24424292878d0dda085c54741e389b2003c0e9835f0cbe186c894413981020dec2478f8d121d02262478c1e8103063404080891512020404482411229022640c80818112003c0f189df022608cc24b813901022684578413993be003c09c8bd922162a42119c11303c602244ef84d3001e08cc0a38081252a1c2c3c28497051a33cc58642338226078c04489df09a6003c09c8227252a1c2c3c28cf305222bfa09cc7d906a208da040c13906e2274c8ba856306a229bc11987d50ede0fb4040423786e221a439382330ede29ba0dfc00f14d9022611b81bf01122a24120d10b17a9) (ReplayFast.packedGroup 6 0x21d40948ec3188630ec32f86510912123c0408b93188230cc5ff834d0257340c31984ef1dc60bd2094c8750217030c62240c5869621e47c740c38d22147c061836f018a003c8d983450212042c09a810b0d22030c062800f06de46cc08489c909fa086c094812f238e07dc09589ab024e252452984d708b104be45e86f70a4904ae17589ea82530d143c1878503763da43e481af0cba450c8ab85d10f51042e34880c3018a003c1b791b3021227241148345102204ac0af818d025e2514094810b0f0a1e34385875f0dda08c4123829314aa30f446f424797ae245c1de8bcc84631ee45be91df172504ae062800f10221a44061836f236604244e4812b043606ec1188867030508c6194849109aa3102094c1290651086e3dc89a313562df20ddc7831ed2455c0d9c87d135d04d628d8a01164e4644414818b026a053c3ab85ae82f722f44c7412f8452178c3b481ba825708a41a2836f035e042c8a18cdd1289042e1a281af227a20e48a14109868a042409582991dca426c51040c58102030c06289c909fa05ec5b684d7025e23f40d08b51021626ac4cc861b0a4a1e143e487f10ba2412c39286130e16420404b878d0dda146c10d8b2f05d2284c89e92d30366095210dc0c3018a04bc47e810b135621a44cc412f818a05ec5b684d7025e042a0d9c1b30aa203b40c58829037e14e20bdc08102f6030c11880c5139212445b5417b82160314158862309fa2d4426a842f0a4a1e1438591df11fa04be0c68999240e2d5a085c0c51671030e0628a0b051a030c180846b0193123c5548212818703140a382cd071203140a3851f01860652062c081139213f408580c50a3e05ec19992b5043613640648869025e12240d082bb048e067c292878505461c2c3e48355245621dc34f8b9301fe025c19642bb854e0aec5d287ff06aa0a8a097cc5f025e2ed2064c21b09b2031404092b50666272427e80c90a3e06dc15f819f0a4a1e1438587c9051a48ac43b83710d3a1a7c07f80970c260cb62e885b8857f0a9c15f82bb06ae0a8c3ff425f8546149210dc0c904be0cb4434892f0f72086c3ff432d8192121212fc0c5256a03244a4417b8216032406292b504be0cb4053c0a7137602044e484fd0a3e070c08f8bd709da1ffc3c2870b0f92012443b817b0d3d0cb6064891684bf031495a8bf482cb13143c8411f89ae245c0d08bcc82171cfc064c18d010203240b28333054e001c1a5895b023e188c27e88bd0216135c29287850f921a74309825f051a0b1c4c480a10c9e209c04f80fa84bf22f426b85250f1a1bb410b833306b2097c8c7911f01720bf408b824f1616155c520410b8192256c062810b02ca27ac62f888f1885032615886230192028c24484d702ca481c62640c9818a188c19680c902ca27ac1ac8af3022e317a196c4fd02ca22f41968c370a4a1e0c7b4848913b24774626432d818a1b2403986e6836f0a345914165831a0ac40b28623038613c4062810b010204544ad834b065a047c0ba88c90a4a02843c18f69059a027c0db89ae859b020419689af15de232437741c38562084a061c0c30193293c04040c380e60344364851f1192030c1668e86818b02041c481c3018a0d7c1bc834d0bc6251c62e84d919e61e143858877051a025c7c78b20818b0d7c1ee80c501020de409c82b10c4629340e184ef054e0ca43c686ed042e26340648bb282730ac431184fd149a246409c8bce87bb0ac40c1862287b32f941eacae901010d7e0c680c5818a0e241bc835f128d0e261bc8bf2818b03141a3837917e631044f484d50711031639f80c506f2070c5f98081051a090c59040c586f2246c06289e90713481c62e437191ea477c58240c9845247941a6837102be4afc11b8859019220e4358884320e50e06477833b25190de652e808086a3159c183434792b60202158c0070101070e04080070c4612442448c6f01020d1c19e80070c461244244835103860de40c684d70a3e045436d83291eae1e143c6843d0f921bb474a869d056224144f4437992b631ba0e1c00703850d461a883470102001c311849109ae147c1bc8931240e2804468437986a2020400386230922147c500835f935627a21a8c3470102001c3118489092213f426b8be5123206845e7837b15b90d1e04080070c460d1c52e818d18c619c44a68cf30f0a1c2c94a80b118ea311c1bd848f18490d1e1a38a5d13de26ac4a6835109aa134c623895b18e90d469038c62868f001c311849117f10cb65e88bed12b626ea194c4fd092215c2183c0f7039e20f2180c9c901010bae3ff89d085cb13f426b81a1092202240c1837b18810b7e2c782ec81d70304075918685a7493c2a342cf89122fa2166c34f087a201421f42c789e244d2162c42f13890b069068b74857f282c96e8b10820731cc0818b6e8577313496e8b56856f397438b42a5854a2daa154cb6f16721e8459742a59882323c1bd92dd18dd0a8e19d878522ce1e3214fc5f715dd00e601c8748852b2ce461e8b2e850f351c4cc40218f2e008212fc4d70d160d64281815b0666463c292825f0f0a1e3418787c90dda42a4154911e83c7078c44e427f8d562baa137c3230fe9095e1ac827e846f0584169423382be1fe2115ca0b15a9089e11a808081f703ec57241bf814a08aa0dac2a7139501de365886c805b00b403b41a1885e)) (q (ReplayFast.packedGroup 6 0x8dc08440118102028c008830100f6022443d8b5106f6123c5a24081811200445b6830109fa020426c80a30022098c45b85250f0a1c2c040801104c62ce48ef8b50814700441ea8b5e8113004405088fc80f700440618b6e8023004403d80890146020400380b709b20c0424484fd01920d6c15185250ffe067c62640c981920c0207dc293146d02de18084890102029c5fa804d135627ac6388bb502620e1c41481bf013d028e008807b0112028c18084fd014202dc1ad82a302f502de050811e8147224c621408981120c0424780c302be04d2044c07b0676136418084fd0022030c04481a11889022605080c3189605243f7407b8602123c03d8011029a02240508921014206ec529839d052616c446f40898142252203dc301092201ec00880a307ce0a9404440a389b20ca45f980a306b60a8c64740a38142030c1138c9480f702841cc8300802301ec00880a301020c042488489009a02dc0da8ba525be224c5c940b7809a2eca051c12b002201ec051833b09b2140405380810602001c10984ef0c664b7c05b823301f611a407f816b117a441a05bc893058204ea051c0a30142030c0408301091202dc48a87dd25be1d8c4288910814702841bc891880f701ec26c80a706ce00440408301069a08a4247812f0272028c96f8fff0c661764771818710724c5c0ee8147055a26e2051c0a7010208a41a681830bc63bbc4d580a3026e43d48394183860212244498c3282730204180848f069a070c7ff86330bb23b8c0c38bc0825f0c04248808100f60044095818304c613bc1ad80a704520d3426c83670186147c36c8f570d5a3ec43a0862b13e220e2095c3010922020405083d904c604e203dc301091e1224050808100f624d41a686331ffe17647718187124101ee248820280230c04008814d0922122403d8489092213f4008814d067613640538081025609fc11980fb025e13bc319846901fe05ac10f9106825f030c639412b8186324203dc4fd0142091c040807b25be26ac0fb407b818604bc5f440118602093c27e8489091e097c09584d9014e030c040834d045209fc09b821f0a4a1e1438588772456025c07f8157002213cc13185e30c62304c12c807b00fa0702008c13709b248ac07f815710ee025c0538081046e08a419d80c320d230e4600863300f600449778829012909fe06189ec84bf1244235812b018631a4040829904c6026c624424f8256140c0408301091226ac05080c303ee098c5f44247818626ac5fd412b8142030c0408301069a1244244848f129e24ec095892484371e0c3c287d30e161f1411842038142251a0ddc0a1122d06d602687b88357028439f414d8142091a08bc3a5090502860c680a1022e05341a381b4829b27840c68301035605348fe835b058a44a432f821a835706ec0d589e106b60634061851f058a080c26a88c5132a09fc60542038102063418091290922197c4d286ab132106ee0d5868f014e02040c6815d050d06ae4f08301031a013410d814d93c202040c682c5029a13544e2414d86b6029c3a085ef052603dc4af413b8186269c4ce8ff310a1045e06181ab014302841a381c306020d1c09a920d049e0c0404080a704921224085c293148d028608b83010216483405084d51725045e08b80a10216020405382490299045e51f80a08217028426a810a81430c0408b920d049e045c09d80a706ce0c0404082290142051c21784891865051e05392d51f8a463a09dc301022e483412783010142080a094c541001a1cc208bc117240e04a2097c4fd01860ccc0788bb68253030c63041178252056c18080c3022e10ac0608cf3061a4a5c3c1812f07b62f4a097cfb309fa1ccc239889e8253030c5ee40a181020d2c16380a1022a13c4053822906ce04c42a092310275029e1808129037604bc15882bb09fa029c0a3808104c60afc1ad8a6b11ea136412f8b22825f029c09742bf814e2bba158c0a711e20ac215dc0a709122c42158c501014e04a40a383ef0a4a1e1438583710701029e053828d15310ab609b82ec84c7030c28f83e8843f030c38040a7851a087c0dd80c30252051c48e8697014d089e0618697056212bc27e84d7189206844a7421f843e0a3413182268533136406188770e161e14679849118c9098e04080c30a3e0fa45fe42478186252a113c0811392030c167421f851a06ec04089c909fa04a40a381f7818624749138bd309b2052443b41bb831a04a606181290b0506d604080a381462722094c129001e0d140da8ae706c2098c43a871d0fba122424781bb241a3d440fb822710ce45541238fb90532087a123cc8f05ca251a113c489051a2f8a0fbc00f068a2e4c6198a09188106ee0618c4518e6057e1bd8c22825304a40af81bb0602122458881f71646135c1568b0a83ef124459092df010106ee0af812e82cb0594024415f8252098c38e87dd02be1d9c0dd81f709b2135c040834713920d8c96f894883ef134c62641bb82be1d9c09486ef086206ec1bd8c0683771d9c0408ab71391057e09480c302be1364269894b068e31ca0afc3610186045c630413581860f546394129825204bc58282b10c4621440898782825f030c59241298562030c1318875017e1c5c38e87c90fba04a434b84d7095e31145a888871d86436c19e82270cae196c2f9869d0d3e187c3ad4129817e) (ReplayFast.packedGroup 6 0x18742df85d48097001c22a8b67108205d44cc816b0c46142406188fd1672005c1ac833716d61b3c3668b6d018a2dbc272858900960b6432d86570e9a14ec86d416b9672001c2238b670a2205d44cc84e708aa0d6401e801711fa2dac19b86cf0d9a2db45b784e50a1e05aa0bac00703222d9a0b5c04b227e1c243cc415f800e064c5b34039a3ba2d5a00bc00716722d9c0af8b6f0d962db4333801711fa0a445368039142605c40b58173851a2b5a0b8c00716720d645b38b2f052a1fec17c874916ca473c2e68b5e80730d6418191cf007214345ab416b820e0c1c86a85bc82bf057c0a68b3882bf001c3598b670552064c47e415d96722dbc5b5801711fa0aa40a6c28d05222b5c536824902930a4c5094073967201cc47e814789be0b620a2c11b0c8211a209cc1390a4e07bc759846f1e1d04e674e8ed6826b1a14369410786ce073c08380f71ec604d2083c10702720c4c2ab91e310e104ee1ad8264827303dc2ab81cf0452022c1a092e720824b4442181b11d22158410e413584522f847c7412f89d61b3c298412d8d261a542a84129a53e42a208ac11515dd0446094811111162bba094c1110b6204561458a268223222c2d885ce814f13ac05340b786de0c12008c007016e0042083c01110de0a6c32e40f3800e2942043c5070d1a0564272833f086e3da43e99277195a42b486d865b08ea1ccc04384170389031619b899916da13940258ca8817b001c4a0409d800e2d9a02bd1cf00730d642728337203e0c9c01c8746807b001c0c98bef0022064c078403b807600f200bc193002d00f67918f1b0ce63d2201dc6130cd63c8c33c8f1c806302245f9402b87fe1e9200bc11f0db6001c01580c30c46005c008803d006208342dd858d243e0312018c0c30c461b6428b8017084a004401e834f09ee1a3c0ae803100760dbc90b9237043207440e7805702ae19843f58133013a113422d859d0d8d015e1a7815d0222041c0a7801f045e216a01dc011058500c60a9807d0179005e01d80170062030c31186d90fc6168c4ab403b802e054c0aa8661069e13dc06186230db2145c1e4847f1e1a113460e4017800e004401e834f09ee0634061862302ba005c08a8447058e055c01d8125027e2284205808d08b6411c27d822312a603cc0948326802f0044061862300ae1f8c3f5837d0db20b0c256844d002d04a60038f6a81e7001c54640d38de203840748dc6818b08643ac8222802f145c2404011800e063400b80d30186188c42b801101e608a41a580c30c4605741b78727204a40ec7e585fb04ea03140ed857d0bca13d437a40118186188c00880d30bfe04b2069c017031a034200bc007002e034c0c980c30c46145c097812902a6053c0998f7510f21104250412f8326030c311813d0906017c069843f02e2055a069c00701a6005e00b80f383262592069c0d3002e030c311834b02ba1a441b785170e4e476409485fb027e053c0998f7501e6179406240d3802e034c0c9812b800e2592069c0170326030c31180110696145c8ec80d30252053c099887902ea12d425b8acd0e6204ac0038288825706c42bb4129890212fc4bd844f0251034e64d88f70f821f541f640178186188c00885ff0fc6030c31180110f0e12fc241821109ee18c42ff839f037a04ac00b80d3025b090c02b412b8f0e120c1cf91d909ee08fc09680ed064621e44578540802f189435191590aa100460c980a9000e195400880c30c461e1c28b812f002e1f842ef8ff1250620aa00bc15d0696005c08f86a3025504be06186230a2e0dbc347818d04520d2c22382c702e633e2095c60d0c96159c137411f800e00aa008c0110193001c87240c3800e01cc05bc1930a9502a600385c480e7064c039408985222b1a039c00716ce02240078073031a001c4f38007067a030a044c089001e01cc06480f1000e1a5c4b28a39034e02a41a580b68193001c044818d001e01cc34b89651472069c06485ad0256047c64684e1187d04ae003897113861c1c4e7411f800e1f1c7b491dd05222ab2064c34b10f202de00382290526076c1838a5080e7001c0c689e7001e032400780f1000e02240c68073001e279c003824922dd01ce05b807301f3001c6444073811201cc04040b7831a02da078c00722f503260038333018714240788bae816f003c00389e7000e321c003833305fe447c3a38f6923ba316a053c6cf0379028e003854a811302240c980a1800e2c72044c28d002102060038c8a8023001c0c98bee801f2fbc003c011001e029c0d5897d06020d140408089000e3e5443187d70ffe1f145cd40078112135c003808100220c0428f80c30d2e1b5c0a280a1128e292407c40898102001c1ad83010112136405187c50cbe1f5c0f2912881470204008800f035625f4061851f176a2a0c5c9889104610226003808100220c0405080c30a3e02243e287dd0ec6122442882930922028c36b893914922532051c011001e0284061851f1506249c40b88da811300440d5897d0f71001e008800f000e0c04061851f01121a5c36b8491042629245f9408997ea06ec26c80810022003c0d5897d060213f4061851f1506232410d85248103004418080c30a3e020434b86d7092204d45248c908103030c6498081029a1364008830109fa003c061851f150631142178a768103030c5fb407b8d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x398208dc11b1b8a07bc6e1411b840e07ea080c5cb081903d607a8f051d9e37b2062c0c507820efc1d98e00818b20bc1e183bb1e5102fe80d83b481070a7c5fb4057909a3c42014d005071a1c843f440218202005c5e680211876015c01480bf172500a60cf80211876015c5e6819d033e040400b8193125200a417b8a3d06aa42ec62184e5066e455c28481270e2e428c38587c901fe43fc8408aa3012e06bc3ab92e12291015e0cf8193179a31040418c45018a04ec0cf8101032624a40c8836b138a09a41ac850900ae310a062c083188a067c17c8303172628f41b5826905220a3455181071609020e0cf8101002e064c49483370a0e19440b982f906060a441468b93147a2a8c582807b020d00860cf8bcd004231040418c45033a067c0808017032624a43d08b93051a04fc8368b04810731040cf8101002e064c5e69139172603141aa82f91866473c62187ed130d00860cf8511010631143668687022210ec01084b51175020e0cf8101002e064c494802901062e4c17b8a3d2176310c272833705222a8c0c889c524e6470438481690d3904061538bcd0177005c0cf81931252046c61d816b032227141ac8171188200a417e8a3d017630cc94a87091ed246c48b28b050172155c0e640bb930e067c05d810082e3046c61d819f02d606444e28359032624a43ba8861188a41ec621416b823630ec0cf819317260bcc0148c41027703142468c328237046c620819f032624a41468293160a28f409d8c4506de064413489c518860d64430413b988224a40cf92e30e8e1d243e9870b252a30cc062819104c2271208dc02905e6020c5c94101852200a455182fd020e28f205fc28d05222c140a58aa28107067c04180bf002e22d44c38bcc817f04fc0cf851120fa30cc2be8191138a0fec62292950e123da46568bcd033e06444e282fd147a073c05f8b048053067c0b580170052310c27586cf179a04040dd8193186624a40d08b93027e0a4409d4101823604045c9411b833e064c4948c3b032227140b58017023642146194101979a05ac00b819f0052310c0c889c5032624a436784eb07f631140808c33252a1c247b492770522049409dc171154504060cf80bb8d9e228c0e6402982d6005c0cf8bcd00520fec0c98b931252046c0d08c328053067c0148083832624a2014cbcd188a05ac00b835b067a0dcc3a487c9207a30cc3a38f690d16221c0cf815909ca04ec11e8723039617340148101055630ec18781910a0e020c11d85c1138a46d405d416b833e064c494816b179904a6272826b0e921f2409441a1833e122c2538c430c263f4c0e6416b833e42ec6218291051a2a8c582834503221bec4e2411b979a24a408d81c3002e06844e2816b143a30ea0e1c19f06aa0cdc31d83211876070c82d411b85e60bdc00b8a3d023618ec3ab81cd85222a8a0e1cf69033e455c0ce416b833e06ec621816b188a0a044c341bb839a053c2bd41a18322067a062cbcd172624a462081a1002e0d540cf8861018a070c6228581033903161aa88611886067c0c889c50f420b8c62280c5187506865c98bcd18820be41aa8929033e06840c8877b138a310c39187fb0c260c8431141a19882067c0ce8bcd066e0be49478749033e1e843fd8c450c4617340e1419d832227120bac3a70b2221220b9c35b23b505c60de82df0d0d05860078bf30d9e2fd20afc191036105760d8815d032225ca0aeca8f02ba23a4560816102be29f20b0c3370a1206c48ab87170e361c2c3749069154613a49068acb0d9a22ec412842315362abc1cb80c1120e10820afca8f06b206c41fd8acb02be2b2485d86cf002e0a4c4fe81610e2e1c2c94a92c31571058628491651d1205f405c92af14c1057e54784e5051a0b645308261052627f20aec0c31581053633d81ba8293217c8c3410f82c2130c2648163123e007a003c1db0292003c051800701520a34087835101e1052605181d0821f068417f822a813b139430c40738a1a05f2025c3d3204500e62df8882802f005c0ba8998802f057c04e8b390072053400b8b6516d61b345b7920d165e012c5af8073051a0a4486d8ad714da17bc07b81488097012c01c40c5888e13ac3478511063e208c26785c7103e20d45d8859104b500e659c8173013a00e45b680c5021e1fb45b7410f8d66057201cc0c516d600e45b2815f11fa05c47bc815c818b027401c8b651672043c5b680c516de0a040b9410f9672057c47e819d0e2e1c2c8ef8b51044a07fa062cb3902be23f404e816b018a2d7a01ccb390072043c5b78b3906b2057c47e87170e3a1c2c3e487dd23be2d447a88b6b03ba29b41128b6d09ca04a20eec2911671043e59c815f11fa0274289819d0e2e1c2c8ef8b51021e13a4298410f82be23f438b870b23be2d4404e8435168a241c087419d80722ce2087c71b0dd2043c5ab4007800e06720ebc00703ad076e003865483a3001c20541c5800e1dca0e1c0071f69070600384a28377001c25241b5800e279a0d8c007158906ae0038432834f001c62d41a1800e2c7a0cfc007187d061e0038c6a8307001c5d7417b800e321a0b5c3650a1e173438b855f02f905360038b670a2223f459c801716d61b3c3668b6d16de03145af84e7088e44fc12540c591fa139419b83591082162414682d90522436c2bf814d165e470432c874d1952) (ReplayFast.packedGroup 6 0x5d621480c8829b12640644145878203220a1c493019105061dd80c8826f0ee4064413587660322099c3c30191048e1df80c882330be43db410d812205d207ec3c3029903be2778144819f05ac41b404b8aca012a063d0bb001d00261a18008809313940244091801e0a0406382c3012220ec21d84668123003c0638141063a0c4414088490d9a024428b86910586230403587d50d05031e0078111001e1b3434340ad884212ac20e40a3a0fa111c43f4091801e1b340488687022221242c5814106220c6c95885b70d060b240a7848302aa41fc10c40938146024c72a82db1cf5024e16e80928147393473840918502212436680a30d0e331404840a38d9a050418d831110921a1c088858b0b6e18e40774091845a0b0a035c4470de641f409981e2807b121448b403789ba1f3422e401189d2003a003c47908f61012002c023008241fc1e285730b2a001400884a1000e0e4c658859500d600f401b8157023202442308187001d00de0a78181006e023e273800e806f11a43818036807b111c6a140379f961ed2003c011000e13d48a3803d000f008c2b9804119621654002907f078a0044250806b000e3fbc0519043030e00dc26783af07be0f847e58551003e033c0c2818105ae09b415e40378046010483f83c50ae616540028011000e3fbc0519043030e128426280370ffa350a01bc0071fde01042ca800520fe0f1400884a100d6007c01b81850302031c8478ef0806f01046588595000a41fc1e28011094201ac00f808f000e3fbc01b82bd04e2034201bc4a102ae11e46a1400780460104658907f06f6165400283c5006e004409b84a10f7606bc07e8019011e024409180ad097a2cac4aa824d0bc6182c226860f065e1a140508271000e3bc409592bb026902b61e284a10b2a02b4086847b02ad043626784e924a2065207ec595000a0f14250806b003e02b40a180cc815b0f146a184a080230104658859500d615cc01181830116007c00880ad231a03f485f86e1075d03f6227845101422252056c041030600441fc840900d6022c00f85950ae602b40868fef232a271c05190e701fa063c05084510dba259a008d049002241020c3c59500d6191a0c1c03700821654002907f078a034c1d881e700d61eec0c180dd01d2061c7414183806e01042ca800520fe0f1406981e700d61eec0c588dd0cf60ec40c1418b806e01042ca800520fe0f1406983b103ce01ac3dd80e11b9a061e33d81838a661e6c7e690bd038105ee0708dc082e70a4c1458aee82db23d458188ce82d713ac007416780463f5c1cd83f11fb5057e1cb80c8826f36dc07480e31c6103161eb80c50191042627684e506861c2c3e4804902da32a42628a34819303245e040fb8136430a079c4470f85032681f82911536003c06481651372003c079836f04d20d6409b8623021203ec3a38f6922ae2e1c1fd8c1f184221845a2410980020d148d981090e2e3e5461041098002455c0848b86826f003c1b782690502307c0af81370e8e1d240b58f690b9a47740b34137800230f409b416b801e0a0460f87470e923da43e491dd02ce368c601416786de09a4604415f801e0a0460f80fb0e921c2c3e4815f16821d344ed415f82be03ee07d801682bf003c3a387491ed217348ee8c0881e703cc6114137908e2e1a07dc00f042e154c60f83fb170d03ce7c680f31842003c064824101f6005c1a281af207e07240ec40fb801e064c49080fb02ca04dc5c389b9051a05cc57d4137a5ba03cc007804d042e04dc3a440fb81e603ec0b289bc81f703cc007819312420a3457e815f170e092407d415f81e6003c1798a1d042e1af43118747056a3042079c00f02ca059c07989b902be05ea0b3c16502d624840b38c1f13721e840bdc28d170e2bec1488a9b02e70924120416782ce003a0b5c8ab1f19059e41d8f8c82cb0644007415f983e003c3d080c8826f305460685cd184104c604d802081e7064407989b8825712d498c411f9be611c46ea40f3804203e485d801706660d64079892081f3064c0b540f39e2a301a064c193124102f672780e11d6102ee1c79323071902ce1b790b481534a547cb81c6814301947ea409385c2393a040c093065d003e04080bb0306003c1aa80a10152001c34b80a3007a02f418c802101660a440e240b38102028405480a3007a003c0038017017a02ec0c18355063200840bd82b9030e03241498291209603cc0d8913d103a3bba050c0a3023e1b2407c80bb0306003c1aa8017007a0a5c1798217017a1ce40e5874909ca0c640c385d11eca00842768164810302ec0c18081014202cc3e287df0dda02ec0c1800f014603c610b80168143020405080f1036a143c00780bb0306028c8b1829d002d03c605d8183031a003c05180bd002e085c3a4870b13164a540c340a18342028405c81a7018247540da40bb8176028c0b940bb837602ec1b481372032067449190d9033e003a05dc0810376069c285800f06b602ec38487d30d720a4c07885ef01ee03ca05dc1db0256003c0dd81370146005c0b580bd0676047c94a80b1030e02ec098853709da0e1c96f815f0316026425e880302cd06ee05081a1851a003a0cfc29301e50676191925282e700f40ca4171992242b44f4416b814600f201fc38f007e4c520b4c5dd0d0104ee01a909c8237046c6e68e6f03da)) (q (ReplayFast.packedGroup 6 0x4ec91741918322360c0998cb4832305140918cb8805300d4014418b9d7211c47994189897e10320c1c3550505060627487be816f162c2db873b200202da0bdcf21002d05d62c38190829314bc00740b7976202dc37f41278302008208fcaaf05222f5a071c80908c214f407180130755042e62a8c5f02ba24bc0438c6081d7008462f85d3155d020604084ce81c714fc1c283e481a70cdc19a88e8819b46a480f40b983320762038c0c50a5e07240a08070815f4adc26640938e9a32a48a987a280e3380c0998f2c80c7155c11485e3069a08dc42140618f6a48ca02dc72f01f501663b080fa804b018408a8059001e064c0b2805b02a6009421a852f038a018c05b8293023e2df45fb80d301d61812030c05902ca018481d810a80b3024c007819302ca04540d980d3038a016405b807101720a4c90a8b7c80b3003c2978165038a024c06981b3022a042c007805b015e033481d862300b2019491288f3017214ac7f840af835604541148165038a024c069802501c647fc13e836f1d3639da049c00f02ca04540d981c51116047c05780e304fa024c2f78e99176d047e0b281b3022a042c007819300b610d4438806302ea0a4c1a9891717ae00844278f15002e0d0c0638bf48173003c0c9816500e20a4c5fb40af80b6033431180b9001e064c0b2810b10e22fc40458825015e20ec08f40cd82ca0334045810a823f05940d9800f0326067c1498b7d17ee2fd448b812702f2197c38b88311d7503368ec80cc81d7034c031829305f62df2069c18b14a9009606981c7022a038c0d5822904f20dbc012817b001e064c0b2814903e203ac08f807082f737140708dec829307c416d8a1e823f045407181ab045209e41b78165004a047c0698623038e37140f8819e823f199c01280d300b6047c0b284a1012e11ac0c187710c06071408a827d04ba003c0c981651b8a07c42d081491b9103ae0bd8dd681c743ac0b2800f00b6064c07181ab022a0a4c1148917135e062407582730b2647fc05384a1018a2fd404b8111210207148e88bf681d72df40b289af001e064c48b811503560094835810b038a2f5c5fb8097195a03ac213871700421c2c41d908117e906265be8165135e04540d5805b21d606245f98bf70ca607147614197844a0082071c1150356016c0b290eb01c606240e28070831308a41b7906b23fe23ca071c05b001e059408f80e3104a018a08fc15300ce01b2071c16521d6047a012c06f0942003c0b2805b032604540698209004a43ac03680c50682019c0ef837d0b6a222c08f402580de034c104811504ba06ac114800f0326059406e80e901c639b413e827906de01c40a48e7d0f2a1ef47298025029e39220a4c1ab0b22029c0a4895e82eb02d4114841882170594007819300b605d40c481ab022a065c50f88df12be290452b91870e2e1c2c1bd810b252a068615b8016831305d40b2800f0326016c14981ab022a2f5c4d78b7d230e1c5c0cb891703122fd20cbc2290d4a178c77441898e1604540d5837b02164a548e4801682eb0594007819303560454031829317ae26bc48b8b7d00420d748c38f150e2e0cc43af8f8f0ba203ea031ca270042287c46f895f14820d54461405b80c6016c0ba84a1031243ac94c80c48313016c03181ab02ea12840c48115045209ec18d831106de203412888c1032e178c36983f4832f40741cd884b212d06260c480c5121641ba0bac115035608a4031805b02ca06840ba81b5062209dc4068251032e49b40e281cc836b06ac08a82291f0e47fa0d0c229264a0174924825100fe0c44006911c82eb08a413e827b24c61d3a031c05b00c606ac21d83fd04a9018e7df901d19aa3ba408a405b801e064c0b2805b00c621c2038c07112b228545169215145101c652c8a1f11be257c3d08a5480c7016c0b28bf1001e018c297805b02ca003c81d806501a2025c05c806100c602dc0384149943e237c52b8149148101c62118071023f067c241862280e30a4c03889af076e2fda031c05b001e064c828816502ea40ec00a806501a208a4030806309d2031408f812b0a62117c2898623036a0a1476d831b039e334c1d681a1033d073e2dd92a71f7248ba0dac00f00b6059481d806502ea031408f84e90a62144c39d411f80b60594007903b00ca05d4062819320a20054068822900c2018c8008edb06de120c0b2862300ae067c03881f1023d067e52c8a1f241a257a0bac02f2379016e007819302ca06d4017807f06820ffc0e2805f039a016c02e81751ca639f42378623033e012a0bac13502ea39447358e7303e20b6c50c41cd839a3a0c09a8e7e839b048c09b8e7c8393383c09b8e02836b06d40e3c165038b07040e1cbd7018226ba0e0c29303772904060895e836b003c0c981b501d206ac08a81bb028204cc73e80431d0506d60078193035604540da8dcb037708a41ff88c106820c4492541b5826a048c6e480431b9906c60d886730cd639e20d8ce8d0cf239ea061c0c30c45035e97d80d6822b173c08a41ab8a9a069e149828f151d042e0858be2834301c40f4811e833f1444466419d8a223f6a0cac035071e14f4776419180a60b848594057856611bc02b418f8d9608920c6c565202d062e1498bf2830f00d405d4185862a45f202ac4e700a9060e1d881c081930ec40d5407180e203220c0c42d0191) (ReplayFast.packedGroup 6 0x1640c8800d001601143da401383ca0dec000806a800f079401e801b006e001c223837b03e2000401d840502aa0642003c01b0026178c019803d0062001c092813f008200a2003c081000e006c00985dd0bae079401e808e80630204003801b002617742eb81e5007a00c4047c4bb250616a2018c03301820204003801b0026178c01b803d02ca04f404781b10061023e2eb85e30d1e00440f28fcb17e2043c267844d0b5206aa040c0070036004c2f18037006600f40b2898501e604940188041018206c45f89004808307dc020823917b9010693b871d0fba42b43298b9a80532ac41488bd8800f01040f2801b0022073c00986a700520104009868f003603140c89005000e04ea020c0130d1e006c020926b018a08b40b483a106fe3cdc00340418036004c2f1807d0355004e2b5801b03ca00440e7803d0da6023c02080130102120c0a9837f031a0312040c01b001616441bf83aa8027006c0f28691006e004c0a8844d01da0202009c01b03ca0044348816521c611f424187fd089a004c45040418036079400881cf007a1b4c0478691006e0594059925f01a20c6c0df812112aa02d43fe80410836228408b40b587ee006a020c08f003602ac0f28011039e00f4369925f063a0c440208250811f3e8400d81e50022073c01e86d301660b0a009c01312aa040c20d408180c20794450801f08fe0e8480240618022058c7c5403783ca006c00881cf007a15a435186d30d2200dc81b85ed20ce19147318345089a08ac0a7813d059606e420d801f1e6e3ff4040403783ca006c00881cf007a1a8c369869100d5006e01e81e5003602e401b81fe8037008407c85d1007a023c5f980ff0256244c04d8185016a018400d8bda830b38dc33c8e3080c3023c07c89130136174407f8061166602c4387876107d504ae04780330ba203e448b80fb81f61d743b28f690e26061207fc021084e2f5a06cc14f20f900de35185eb062e00da047c0330ba203e40478021015224bc8ee87170f92136c4a440a986b20cdc78a801b18bd023e0108033007a03e4047894701470d6419b8f1518b9023e0fb803306b2023c19b91df051a0c6478a870916160be463080958d6e2e6a047c1f70066059407c894b125e05b406091dd052248547b488e90f721d1c03082490526154c46b40618bbe07940b581cf0d4612e48c88392806f07940474033806e018401980a302ca27b4348809500fa06ca04ac1e508120dfc202810f172101860f28033007a000401d806103221012030c1e519f901661118153018900ee0f28951034900ce051803d02ca174407c81e5098a131c2648447089a00dc019803b03ee178c06c403b93d627644678267015203fc1cd806105a205344cd403782ca028c2e880f913da07dc4d788cf0042026c4e091cb0e1e01644ea403380660e7c1e4812b007a11340b486d3088e255481b847902ca174407c81e502ae03fc01b803b21a23fc41614033889e113409580a3007a059490f80c508120dfc019813d114202542f1895508361b4c081c32501a1025609584c5012a07dc06cc9b5052225e204ac6d30bce41342e4925f1ffa0252019d21f02ca111c4ec844d088600f42e880f902ae23fc07f895502d200cc01bc8d104ce27ba019c03311a6185c01b4033a10600ca05cc7e71a0e05ac0e740a382ca26bc05c835b007a059407c89eb014600842f1811c81731acc01e81650ba2079434b86d3039e13440088c8d0bd61f1c3e787d30dd606cc456810713d227446a28230814727a44678319023a22b417c82ff134601ec00b403d812205942e880f9033206dc01e811d13da233c0d991cb06b602e409881cb002e4b7417989d913460dec4c2403d833206dc19c82910526174407c810301b2237c474803d04921ee48e08c8d0d36138426e8613004224d41bd80a30d09040e0db835905220a4c0cc85d1012203e44a58acb14b2072c8e58267017204c400b810305e60dec4c28bb6836f05944d780f90ba202440cc8bf7122e03668e58ca901b223ea0ccc1e5025e2fd40f2812f036e0a4c1488a571592079409780f9129205944f58091192609245da81991ed20bc462f419984520cdc384874720d2085c01080170bb617847318f7f095233bc2ba411b8332088207ac0f50236036c06f8dbb1b6607bc6da422d818a1a3c0f288ff06fe0e840b48f3711c508ae0f2928281e71be40d2408f811e03ca0c0c1e50f69003e0c0800e816f02dc0074187830e003a113d31b001d088e22f800e80ab0154007419d833a003a0c7c18f001d007600e800e825704ac00740bb8176003a01fc03f001d087e173800e821b0434007421da016003a10dc83b001d0446088800e825f04bc00742199116003a053c0a7001d084e412800e84230c7c007420d9762003a104c7ed001d01de03b800e840f22ec007420391da003a0ffc6df001d07ee1fd800e820b041400741f788ce003a0f8d315001d07a6993800e83cb144400741e38a26003a0efc6cb001d077628a800e83b710d400741d98d9e003a0e8c6cd001d073e298800e839b14ac00740b38166003a080c00f0b2613a489581010aa1028e00785110145072629e8390838f3c8401241c5827208140f58eac836b1e7c3aa8cba80e301c400741a58aca16ca0cfc1a50412205201ccca900721d32032c0651f95066600282228327))) (q (q (ReplayFast.packedGroup 6 0x1c6c37480ad0bde0832015c7d306b6142c35c819b1101009e0a481530005008e1fe888c801b49dc0398c6080170cdc00640038006008c00d862320c211bc0c5400380060164025800b1e760514707400b8266048c70540038016008c01784710c460794241907d03d221940158003008641fc0138e0f1bea1554337802c804f04cc77a8e3d1e1615741228026805f38640998f4c8017002c1ca802308de188c11381928017002c241818b0c45002e017800b1fa100be860802f1c6a380a017c49f245e0fc400090892616067466580dd1a21008e69c8d37005e3af401181db009e3b040188eb91fa200fc9854031872a00c2027c02f1d7a008c0ed813702663ae46ed801b1c95008e0118ddb005e3af41e88050804701bc0ab804f1d8200bc75e806f00463ae46c38ec70cea014c7d28ea880a7013c760802f1d7a01bc0118d871d8e3ae4029878b041e3ada029c04f1d8200bc75e81e908aa1e6c7e680fd1d6d01460278ec1026e04cc75c81951bb5013e0178ebd087600bc75e83cb00633ae4764848308da188a017c033005e00c409a8eb8806300c4017842300973f3c985800b03fe48ba018c02f02463b02017c3e7002a00740ee804b1d82108c0278ec50062376c01780c48063392c75c80311cae104c02881d680634964018404f9d82013c72b80e901ce376c92c8e26809f037c20a8ddb0192392c3b680bf1d71012e1bd804b01d2376a018c0e71c4d00be06f80a11cad008e6ed83c502650066565829117ed00560f2801c801b0d0c5fa400582e6001401181e7203a3efc42381e7004900160f3802f000a003402e8e66801b001401781e702e6069c11483d3016e09f413d836d1f0d0016017804f000a00c400a80190b4a00440068623003a13041bd856503ce014c02b806703c21a0c372806d0c9a211c0d3406d83ce08940d54057875a07f402b4053802a203a00cc1e70aca42e44074015800a013c01780310aca079c00a88f3217205cc0d380b30352178c3694015805e079c0188565009e0dfc1bd82130b4a16ac0cf8173065600547e1810104ea09cc0d380f9229a029404f82d300d900560f387ad015e1594096832b2122001c0e6807908a6006400a809f0dc9013e0178005006215940f385b70b1e014c57b4031805e079c0ed85650b6e163c0cf402f800a00c401783ff018900be0a9801b0c4600c4017800503ce059492c808f00ba01fc0ed808503fa013c05e80e100e9023e09c808f040a07e47498ecc811f023c0e281eb08de3c0a047cee108de3a8a018c03103b6013c047809903fa039c717409981ce38ca047c20b0402039c7144031800a00c40f3852100ba43ba018c0c503b601c2002c0050132069c12a804303b600140f38099078e00c4047859501520e8c1bf908b073e05941bd80f5204a114c04e8404811f010c1be809903b6023c0d340998132069a054c1b50c0e1e740f68d5c813b073440540998022010c0ed80ab014a079c018837d078e0fe404c8005080e4a2204cc1e524d60e8409689dc811f00442a889552641001602183c700860f240028dee8087079c02181e7006241fc6f7408d8526245a040c18d041901ae0f2806a80fb04546a381aa80f310141c9407588de39ca004c4e506861a2c284815b0ca20d9404e8745259a3b0c3eb87dd0e160f3c38e800902f9017e78a88e880ab00442064053826a05146fb8deb03d63782023c34301821374345815b06ca0bc474c8f150e2e17d42f8870b0f920f3c34e8615012500ce0198045884e0082019c423006603fc0b281f701f200844e8892f18c2477c3848f69008d00ce010842701fe03e449780331736059402289d0808f0384656404581fe109c0548293051a03ac0228107161500ce21180f9084e24bc8ef870b0e92317c19c812705264714022803300fa16c408d80c4808b00842138a40805b15e42cd902b00a500360f281ce8007000c006814902823cc2006c1491c29000e006802d00ea015483f80451e1207cc83f8f090022051479a83f10006011c1e6862308e23afa023c58701ca11ac0f284cf08f23afc17080530e5641643bc8047035a3a5c4cf8f44808b0034016807501ca4c2c7e7909f007f002c91784bf03390036016807501ca0ea40f2805f0176003400583ab008a14f41c587b5007d01d66ca85650e5901560168e0d0aca163402a8751071d01562c68565197e03949858fcf05aa002c6e78391033a0fc41fc8e0701b636f2016c0e50b2e04cc65f81231c0e00b4708899f1ba6015400883f120fe000c6f8807508d607940b384cf102611e43bb8dd880ab15bc40d838f001a002c1d48045030100b600181231c0e32fc2cb80e50c1200b400883f120fe37c403a846b03ca059c267881308f201546ec40758c460f342388dd8805b19d465f859701ca3f5c6f287e508aa41fc409802d1ba60ea40f2805e80ab19a402a405f81c63fea02cc059028a050479540599c0604d470540558c1205d2020c68f0f6a1aa201bc16b1f6100d64c988f4806700842138c5c8037054c00d8483006300d402f83c900fd00a65478099122d006e0a9848300fa01d403c81530756080c0e4401383ca0364009801b070600a48438104805307c4223856f003601641cf812d07420f241c1816503ca080c45081630f6a3f2c04684a08037111c0f8801303ca000401d818700aa) (ReplayFast.packedGroup 6 0x5b406091dd0d1a3a6476187171ed217d43a389050526237c12487b9241a1964179862300a2005c4538934807b00c40088207025e0d640ad833700d21a34287828d000a03048ee80cd1d323b0c38b85f10bea1c2c3e483cf00a62c8c1498a5704922ed490682f30c46005c01e914e800b143c14683e706b208d444b8c5f00da2c2c021817f02fa049401c8b9b06ce09241508005037500e62c4857f066e470432c803880b300c4097835900420164027833723be0a3404d8f1500d21c2458583750129013e497894b1292013c24291dd09c2237c38b8f6904921f243a387b9191a42a410b85d10c26071c00b4059806200cc010815b03a202440fd8207043e364431184d10a12011c497893523ba0f6c2228e2a808f0d6419b91df1e2a1c244db8b9a805700c407c89d1119e056401589ed03a20244311802713d61a2c2728047040e087c00889d90042141442a4047805627b4048862303f6074407c88cf13a2011c00182131fd204340af8e81043222c2023c1fb13460d54010843b0632044417981b3228a005a013c031031e04bc013843a805700c407c8047119e274402e802b13d604bc10d80a7100210ea015c9d10a1608d434b828d008626242f7802b002e052c02c812913460bdc4af84031f4e10ea02ec50b046a05240ec89eb051a262402185ef00b2005c015c02b005f00bc4d1402b86b64b648fd84e50d1a056410b82f30ea619643a383190346156c0154059845227ac0a589a316021f14311803d2446398c02c80210ed2001400784a912bd010e1ad86b90fae4b6472e8016805b03e462e8043192200a44f491dd0e3a1f741ac8f710be2327459081710afe3da43a387170f921c2c04488b9128e017402980210526323c0168a54808700a462e808901f201740108067031e323a016c249069a178c5d99143042e010a014c0f917e6245c014802109c6026c4d78bd7038600b45fb83651e2a213c005804b818e005a016c09103f6188c5be8179055e1c6a014c0f9135e2fcc0088bd7038600a45fb81d10122081c0fd82130c46108c0168b7c8053245c43589af05e23a6476187170be217d438587c900a62fd4063821b0096005c014816f17c500b60af802c80b30f9c02c406f993a2c8c1788f690e8e0a441498a571592092420180f11769014e3a6860900a501b67b48bd718be0cfc01f8aae80d3324c5fb8c6113da0d648be8291007e2b2a033c94713d2477401f808880bb251c05189e880b3477c38987d10e161d240d989eb020e1d344d18613042e05ea02bc0971f5101264008048804f077c1048fa70229007e013801e808300c4008821103ee077c1fe83f10081009e00180691dd6083200fc02700e1003e00f841b0116003a001c031003a000a00ac0150005014e9148092809f03e4046404d80220622023c337008d012e0ec92c2809305ac0de403582d6285a018c04900960cdc01a803103ca188c0ee81e3098227444f489ed0eea046400b89a3023a211c456404b83ba00c44d7404983ba00c40f280c3119d00d601881e50186077401a88ce808f0ccc4fd80c7119500d601881e50c4607740f189ed135e011c4f5829112e600d44d1804d0f8a2c0400b403583ba00c44d781e313da0d6c02389eb052225cc146898909f6130c2608d47002e4b6401a404783ca077401889af03c627b431181d9018e005c02689a3008e4a5496189d8808f00c40ee89af03c627b41ad84fb0e121f4c01ac6b90bde00ba018c049008e078c018825703ca030c31181dd1162459438b871d0e161f7401a8e990106477c161828d004200fc10d8b228093011c01881e50c4607744588cad0e3a1f740248b2121322bba024c1e503ba011c01888b1195a1c743ee8623193a24ca023c031008e078c200404783c62fda018c1e50186078c0188c6117ee252c8ee829106b20cdc7b48acb1e2a1d1c11480210526296401f8c9304360d342f18c9104a6154c021c1af002d00fe7b487470e2e22140d0403183ca188c1b280c303ba12cc25e803117ae245c0e1917d244a1c5c5f9803f17c601240b092c317e900fe5eb81e50c4607740e1922517e6030c48b804700862fd2018c03f039a00c201fc1e50c4648341b2825d0186077425984bd007e012c4978b9b189a317c02480870e2e2abc8b282490381012e01f81e50c4648341b2868d02b6030c060917d05223a649128ec30e2e17c42fa86570e161f240258339079e0a4c02787b911d2092446f404fa3be024a025c1e5018613ec25984bd191e25245da8ac918e238fc066824903a6005a01fc1e50c4648341b2868d02b6030c27d8445007e013c060917d05223a6476187170e3e17d432b870b224a01446478949176a2b2494a804a80a31f2419c84dd0f6642a41e7861d1485013e12e81e50186078c4978c5d1736317c08592dd0097052c00b403fa44a118c0608c5e806307940618623006200fc84c92250182051c497403f83ca188c22283650d1a00fc02180a3032e0222021c0c7002e4a540898708807f056c0f280c309f624bc4a3917d0522057438f8225224a0082018c1e50186188c018892f126a0304148922511d208744a3403183ca188c90684c3098212f4018801701de2e941bb807c80630794311920d06ca1dd40188021109e02c43c78b9a80630794112808905220572017c1b3023a03dc456402da2ae)) (q (ReplayFast.packedGroup 5 0xa44060822500162b2c3d09225000629f409f8622801700e4004800106b20cdc78a802100320044018800c800300e40048001008a008407d803b0ba217bc0058039001203ec2e883db001e2f8c0138bf524ea077c00b8bf706ca213a007c0390136138c00483db0a1a056c01b9069234e0c2c22b8742800300ac00080390032076c01e8ae30c4601ac0038be309be00dc87f9295151e005c731837f23b2003a01bc0050072002438487131ed21f441788cf517ee077c5fa400b80823c541988037001501061a983650d822fda01ec00506f612345f14001800a007c000803d087601040358be280830534002403d80560014009814d17c500ee01c800901821434177841f061222fc3b54039800a03e400480c102ee245c14888e90526237c01c894b02da485412487b88073001407c8009122e0a4447491dd1ed21d1c2a980170d2200e43dc8847090900e600280f90012245c8ee8f690e8e27941468949041223d2004c00901f224ba018c04100ed0026004811e805b00ac009401b8802211c5db400997ae0014016800906b200c410a801a80630024010402d805600245718bd706b2008400dc005063222cc17c82ff01aa2e6c6a3801680132f5c015800500360024571835906f600b40188c5f10c2005c149828d0962211c503402d800a002400d837b189a077c63087a10b0a0a345cd801700f62c2a00dc009003600ac0a4802d0c4626140098031800a317c5eb8b9b03063132016c1430009006e015800515c605dc016801b003d00b600285e303be05240168055165600c4038806501ae318432886530c4626145cd4031800a00ac01d801e805b0014777885300d6007e0a186228013002400ac02b0032007a004cc61044a317c00282250012188c00a812500da49da015c667000b0594002402980b641a2013c4e30821008e0a481db003f00440068081003d00761bf88a10062018200cc0310039003601881ce800b00a40168005023a0d6400683e701f2008c28691dd05220a347b4871d11d220cc0ae8a610e8e1f7480f80910356006413086b914fa00e4179804b1591003601080f9001a008e1488aae801b034c1ac829100bd001607c802b007a0524002802108763e9c0128fa7001a0124027806923be1c2435b8114801b02440fd80270c46011c49789490f7247742708a5b0e360a34157801711ea015c012400581f200ac01e81490006054c002809103f63fa41ff8734800b000c092821b007a0d64006802300d2001401f806e8047000c092894b23ae17bc14987ad0d0e1a0c46f85a70c4e07a4011403d80620d640ad8235025e01641f38011040e00f4497894b1292) (q (ReplayFast.packedGroup 4 0x645718007009a2cac00e400f800a00040078009800226bc00d801101f2000400a85ef119e005c3a387d30011005e0028001187a00ba00ac00500020054149801b0522004497186b50fae1c2c4af8973002e03e40d788cf187a0cdc8348b01115a268c01089eb03aa018a00ac01500370d6c008401580021d1c3e986b513d9004600089ec8007001400082ff05f2000c45689a30196005a007c65113d900360158005000227b44d780f9002607dc46789d913d6060c96e89a32272005a005c005001600b400f400b800a00040b2814d13b100268fd89d0800700040b281b2800300ac0028009000247747b4874700720d6419b8f15018200840018ae3051a47142a980170016077c1a4800d0bc6006c74c92250bde188c3d680cf03ea2b848bb8024801b001400491dd1ed21d1c01c8337238a0a34148871d0fba29f45308acb04c206aa005c02b000a002400091dd1ed21d1c01c80030aa6005c19b8359238a0a341488ae31e2a008438b87c9001600346d1803f02122ae2006cac91646211c5da400b8292000e01c800900020d6419b8f15004200440068003001600e40bb801500d1002e01c800906b20cdc78a802123ba1c743ee87170f921c2c060815b0d1a3a648fd85f50be20f3c029806e80070014000803900120d6419b8f150042) (ReplayFast.packedGroup 3 0xb28001135e000400780010006001c0ef8005066e274401080290ba200d408e4007800e0014000803313a200841ed8026800f00044f54005800a0004001800703b61acc006862306f612344ec40078056000c011800a800700044d78005001200443288623000e004c001826a80270004007c0f9119d001e0008007001e076c07c87490e1600848ef88ce801f00044f680050002002432986510c4626144d14007800226bc0158001001e188c00989d901f200441ad80150002001c07c8131119d001e0158001001e188c008835b0026276407c8007012e005646784df00063d92003c02b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30617 : (runProg 6 (evenMask 217) (s30617,get4 s30617 0) p30617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h98 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4207,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),Z5325,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1965,Z5760,Z1965,Z1965⟩,⟨(R (R Z2836 u103 103) u120 120),Z6850,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4583,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5452,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z5858 u56 56) u120 120),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R (R Z3100 u92 92) u123 123),(R Z7144 u64 64),(R (R Z3100 u92 92) u123 123),(R (R Z3100 u92 92) u123 123)⟩⟩,⟨⟨Z465,Z5131,Z465,Z465⟩,⟨Z1428,(R Z5551 u103 103),Z1428,Z1428⟩,⟨(R u45 Z2385 45),(R Z6128 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,(R (R Z7587 u64 64) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z755 80),Z5225,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u98 Z1752 98),(R Z5662 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2587 49),(R Z6600 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4298 u56 56) u120 120),Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),Z5360,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2002,(R (R Z5784 u56 56) u120 120),Z2002,Z2002⟩,⟨Z2965,(R Z6900 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z281,(R Z4647 u103 103),Z281,Z281⟩,⟨(R u93 Z1293 93),Z5474,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5966,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3183,Z7312,Z3183,Z3183⟩⟩,⟨⟨Z504,(R (R Z5153 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1492 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2440 44),Z6224,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3488,(R (R Z7725 u92 92) u123 123),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5249,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R Z5686 u103 103),Z1800,Z1800⟩,⟨(R Z2653 u56 56),Z6680,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3810⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4453 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1109 24),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5811 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2991,(R Z7035 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4715 u56 56) u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1343,(R (R Z5495 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u123 123),(R Z7387 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z550,(R (R Z5183 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1509 29),Z5610,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R Z7816 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z933,Z5278,Z933,Z933⟩,⟨(R u44 Z1836 44),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2688 49),Z6732,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4522 u96 96) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1152 24),(R (R Z5427 u56 56) u120 120),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u98 Z2171 98),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3022,Z7089,Z3022,Z3022⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5085,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1380,(R (R Z5528 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z6070,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7533,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5205,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5636,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R Z6444 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨Z985,(R (R Z5299 u56 56) u120 120),Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z5733 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6797,Z2779,Z2779⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),(R (R Z5336 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u98 Z1969 98),(R Z5766 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2895 49),(R Z6861 u123 123),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4606 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1206 24),(R Z5457 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2243 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7161 u123 123),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),Z5135,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R Z5560 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z7618,Z3451,Z3451⟩⟩,⟨⟨Z767,(R (R Z5231 u56 56) u120 120),Z767,Z767⟩,⟨(R u98 Z1758 98),Z5669,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2591 49),Z6612,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4326 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z5370 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u8 Z2037 8),(R Z5789 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2976,(R Z6948 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z291,Z4663,Z291,Z291⟩,⟨Z1311,Z5480,Z1311,Z1311⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R Z7319 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z5161 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1496 93),(R Z5590 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2470 80),Z6244,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3500,Z7770,Z3500,Z3500⟩⟩,⟨⟨Z904,(R (R Z5260 u96 96) u103 103),Z904,Z904⟩,⟨(R (R Z1813 u97 97) u103 103),Z5691,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2664,Z6692,Z2664,Z2664⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4470 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z5401,Z1131,Z1131⟩,⟨(R u109 Z2115 109),Z5815,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,Z7045,Z2995,Z2995⟩⟩,⟨⟨Z343,Z4727,Z343,Z343⟩,⟨Z1353,(R (R Z5504 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z6024 u123 123),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3291,(R (R Z7397 u64 64) u123 123),Z3291,Z3291⟩⟩,⟨⟨Z557,(R (R Z5188 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1533 93),Z5615,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6380,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7840 u123 123),Z3615,Z3615⟩⟩,⟨⟨Z958,Z5283,Z958,Z958⟩,⟨(R u98 Z1848 98),(R (R Z5717 u96 96) u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2714 113),Z6739,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4531 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,(R Z5435 u103 103),Z1161,Z1161⟩,⟨(R Z2185 u108 108),Z5842,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3054,(R Z7096 u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5098 u56 56) u120 120),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5533 u96 96),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u109 Z2357 109),Z6084,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z7541,Z3335,Z3335⟩⟩,⟨⟨(R Z693 u16 16),Z5212,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),Z5644,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R Z6512 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R u24 Z990 24),(R (R Z5307 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1946 u34 34),(R Z5737 u96 96),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2783 u120 120),(R Z6807 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5347,Z1018,Z1018⟩,⟨Z1983,Z5772,Z1983,Z1983⟩,⟨(R Z2942 u123 123),Z6875,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u65 Z233 65),Z4619,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5461 u96 96),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u44 Z2248 44),(R (R Z5870 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7207,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5139 u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1484 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6166 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z7703 u92 92) u123 123),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5235,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5674,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2613 113),(R Z6627 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4343,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5376,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2048 8),(R Z5795 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2983,(R Z6984 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4694 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1323,(R Z5485 u103 103),Z1323,Z1323⟩,⟨(R u45 Z2312 45),Z5994,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R Z7345 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z541 76),(R Z5169 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,(R Z5598 u96 96),Z1500,Z1500⟩,⟨(R Z2482 u108 108),Z6280,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3519,(R Z7790 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z921,(R Z5265 u96 96),Z921,Z921⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨Z2674,Z6713,Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4498 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R (R Z5408 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5821 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3005,Z7059,Z3005,Z3005⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5070,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1357 u92 92),(R Z5513 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨(R Z3311 u120 120),Z7495,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u76 Z593 76),Z5192,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1552 u96 96),(R (R Z5621 u56 56) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6392,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3642,(R Z7846 u123 123),Z3642,Z3642⟩⟩,⟨⟨Z968,(R (R (R Z5288 u56 56) u103 103) u120 120),Z968,Z968⟩,⟨(R u98 Z1857 98),(R Z5723 u96 96),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2734,(R Z6747 u64 64),Z2734,Z2734⟩,Z3879⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4543 u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1191,Z5442,Z1191,Z1191⟩,⟨(R u44 Z2199 44),(R (R Z5848 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3061,(R Z7105 u123 123),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z434 65),Z5106,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1412 u123 123),(R Z5539 u96 96),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2362 109),Z6106,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z7545 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z708 80),Z5217,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1595 93),Z5652,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R (R Z6528 u92 92) u123 123),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3725⟩,⟨⟨(R u24 Z994 24),Z5311,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u98 Z1951 98),(R Z5744 u96 96),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2801,Z6813,Z2801,Z2801⟩,(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4243,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5355 u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1996,Z5777,Z1996,Z1996⟩,⟨Z2959,(R (R Z6883 u64 64) u123 123),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z261 8),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),Z5467,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2256 44),Z5956,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3179 u64 64),(R Z7285 u123 123),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z5145 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R (R Z7711 u64 64) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1786,(R Z5680 u103 103),Z1786,Z1786⟩,⟨(R Z2649 u56 56),Z6664,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4379 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1098 24),(R Z5382 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5801,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2987,(R Z7014 u123 123),Z2987,Z2987⟩⟩,⟨⟨Z300,(R (R Z4709 u56 56) u120 120),Z300,Z300⟩,⟨Z1330,(R (R Z5490 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7369 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z5176,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R Z6292 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3575,(R Z7806 u123 123),Z3575,Z3575⟩⟩,⟨⟨Z926,(R (R Z5273 u56 56) u120 120),Z926,Z926⟩,⟨(R u44 Z1826 44),(R Z5708 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2678,Z6723,Z2678,Z2678⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4511,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z5414 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u44 Z2149 44),(R Z5827 u103 103),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3012,Z7082,Z3012,Z3012⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5077 u96 96),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1366,Z5522,Z1366,Z1366⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7514 u92 92),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5197 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5629 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩,⟨⟨Z972,(R (R Z5294 u56 56) u120 120),Z972,Z972⟩,⟨Z1871,(R (R Z5729 u96 96) u103 103),Z1871,Z1871⟩,⟨Z2769,Z6774,Z2769,Z2769⟩,Z3883⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4559 u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1195 u88 88),Z5447,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u44 Z3068 44),(R Z7125 u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u65 Z447 65),Z5117,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1420,Z5545,Z1420,Z1420⟩,⟨Z2381,Z6118,Z2381,Z2381⟩,⟨Z3359,(R (R Z7566 u64 64) u123 123),Z3359,Z3359⟩⟩,⟨⟨(R Z745 u16 16),Z5221,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5656 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3733⟩,⟨⟨Z998,(R Z5319 u103 103),Z998,Z998⟩,⟨(R u98 Z1957 98),(R Z5750 u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2810 u56 56),(R Z6831 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4210 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,Z5326,Z1003,Z1003⟩,⟨Z1966,(R Z5761 u103 103),Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6855 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4587,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R Z5454 u96 96),Z1200,Z1200⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z5859 u56 56) u120 120),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u123 123),Z7146,(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩⟩,⟨⟨Z478,Z5132,Z478,Z478⟩,⟨Z1431,Z5552,Z1431,Z1431⟩,⟨(R u45 Z2386 45),Z6134,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,Z7599,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z757 80),Z5226,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 Z1753 98),(R Z5664 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2588 49),Z6606,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4299 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5362,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2030,(R (R Z5785 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2970,(R Z6906 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z282,Z4651,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5968,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3195,Z7314,Z3195,Z3195⟩⟩,⟨⟨Z510,Z5154,Z510,Z510⟩,⟨(R u93 Z1493 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2446 44),(R Z6228 u123 123),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3489,(R (R Z7730 u92 92) u123 123),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,Z5688,Z1801,Z1801⟩,⟨(R Z2654 u56 56),(R Z6682 u123 123),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4454 u56 56) u120 120),Z88,Z88⟩,⟨(R u24 Z1111 24),(R Z5394 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2083,(R (R Z5812 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2992,(R (R Z7036 u64 64) u123 123),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4718 u56 56) u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1350,Z5496,Z1350,Z1350⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u123 123),(R Z7390 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z551,Z5184,Z551,Z551⟩,⟨(R u29 Z1510 29),Z5611,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6370,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R Z7817 u64 64) u123 123),Z3591,Z3591⟩⟩,⟨⟨Z934,Z5280,Z934,Z934⟩,⟨(R u44 Z1838 44),(R Z5714 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2693 49),Z6734,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4523 u96 96) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),Z5428,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u98 Z2179 98),(R Z5835 u103 103),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3023,Z7091,Z3023,Z3023⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5086,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1383,Z5529,Z1383,Z1383⟩,⟨(R u45 Z2338 45),Z6078,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,Z7534,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5207,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5637,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩,⟨⟨Z986,Z5300,Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6798,Z2780,Z2780⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4218,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z5338,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1970,(R Z5767 u103 103),Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R Z6862 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4607 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5458 u96 96),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u44 Z2244 44),(R (R Z5865 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7165 u123 123),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),Z5136,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2396 45),Z6150,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3452,(R Z7622 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z776,Z5232,Z776,Z776⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5671,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2602 113),Z6620,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4338 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z5371 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u8 Z2039 8),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2978,Z6950,Z2978,Z2978⟩⟩,⟨⟨Z292,(R (R Z4677 u56 56) u120 120),Z292,Z292⟩,⟨Z1317,(R Z5481 u103 103),Z1317,Z1317⟩,⟨(R u45 Z2303 45),Z5980,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,(R Z7321 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R Z534 u12 12),Z5162,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z5592,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2471 80),(R Z6252 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3503,(R Z7775 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z906,(R Z5261 u96 96),Z906,Z906⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5694 u56 56) u120 120),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2668,(R Z6696 u123 123),Z2668,Z2668⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4482 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5402,Z1138,Z1138⟩,⟨(R u109 Z2116 109),Z5816,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,Z7054,Z2996,Z2996⟩⟩,⟨⟨(R Z347 u72 72),Z5060,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1354 u92 92),(R (R Z5505 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6026 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R Z7490 u92 92),Z3293,Z3293⟩⟩,⟨⟨Z558,(R (R Z5189 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1534 93),Z5616,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7841 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z959,Z5284,Z959,Z959⟩,⟨Z1850,(R Z5718 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5438,Z1167,Z1167⟩,⟨Z2189,(R (R Z5843 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u44 Z3055 44),Z7098,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5099,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5534 u96 96) u103 103),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2358 109),(R Z6096 u123 123),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z7542,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u16 16),(R Z5214 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6516 u92 92),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3688⟩,⟨⟨Z991,(R (R Z5308 u56 56) u120 120),Z991,Z991⟩,⟨(R Z1947 u34 34),(R (R (R Z5739 u56 56) u96 96) u120 120),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2784 u120 120),Z6809,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4147 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R (R Z5348 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1984,Z5773,Z1984,Z1984⟩,⟨Z2946,(R Z6876 u123 123),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R Z4622 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5462 u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u44 Z2250 44),(R (R Z5871 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7209,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5140 u96 96) u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1485 93),Z5569,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6168 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z7706 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5236 u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5676 u56 56) u120 120),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z6628 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4353 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R (R Z5378 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z2051 u56 56),(R (R Z5798 u56 56) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2984,(R Z6986 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4695 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,(R Z5486 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7347 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z542 76),(R Z5171 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),(R (R Z5600 u96 96) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6284,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3524,(R (R Z7796 u64 64) u123 123),Z3524,Z3524⟩⟩,⟨⟨Z922,(R Z5266 u96 96),Z922,Z922⟩,⟨(R u44 Z1823 44),(R (R Z5702 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2675 u120 120),Z6717,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4499 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5409,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2133 u97 97),(R Z5822 u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3006,Z7060,Z3006,Z3006⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5071,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,Z5514,Z1358,Z1358⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7496,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5193,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1553,Z5624,Z1553,Z1553⟩,⟨Z2522,(R Z6396 u123 123),Z2522,Z2522⟩,⟨Z3644,(R (R Z7848 u64 64) u123 123),Z3644,Z3644⟩⟩,⟨⟨Z969,(R Z5289 u103 103),Z969,Z969⟩,⟨(R u98 Z1860 98),(R Z5724 u96 96),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2754,Z6759,Z2754,Z2754⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4547 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1192,(R Z5443 u96 96),Z1192,Z1192⟩,⟨Z2204,(R (R Z5849 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u44 Z3062 44),(R Z7119 u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u65 Z440 65),Z5108,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5540 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z5218 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5653 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6532 u64 64) u92 92),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3726⟩,⟨⟨(R u24 Z995 24),Z5314,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1953,(R (R (R Z5747 u56 56) u96 96) u120 120),Z1953,Z1953⟩,⟨Z2802,(R Z6816 u123 123),Z2802,Z2802⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5356,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1999,Z5778,Z1999,Z1999⟩,⟨Z2962,Z6887,Z2962,Z2962⟩⟩,⟨⟨(R u8 Z262 8),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2259 44),Z5958,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3180 u64 64),Z7307,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z5146 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),Z5575,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z6192 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,(R Z7720 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5244,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1788,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1788,Z1788⟩,⟨(R Z2650 u56 56),(R Z6668 u123 123),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3797⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4391 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5803 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2988,(R Z7015 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4710 u56 56) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1332,Z5491,Z1332,Z1332⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z7375 u123 123),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z546 76),Z5177,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1506 29),(R Z5605 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3581,(R Z7807 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z927,Z5274,Z927,Z927⟩,⟨(R u44 Z1827 44),(R (R Z5709 u96 96) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2679 u120 120),Z6725,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4515 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5415,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2152 44),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3016,(R Z7084 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u8 Z357 8),Z5079,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1368,(R Z5524 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2334 45),(R Z6058 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7516 u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5198,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5630 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6420,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3668⟩,⟨⟨Z979,Z5295,Z979,Z979⟩,⟨(R u45 Z1873 45),(R (R Z5730 u96 96) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,(R Z6778 u64 64),Z2770,Z2770⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4565,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1196 u88 88),Z5448,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2233,(R (R Z5853 u56 56) u120 120),Z2233,Z2233⟩,⟨(R u44 Z3072 44),(R (R Z7126 u92 92) u123 123),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z452 65),Z5122,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1422,(R (R Z5547 u56 56) u120 120),Z1422,Z1422⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨Z3393,(R Z7579 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R Z746 u16 16),Z5222,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 Z1749 98),(R Z5658 u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩,⟨⟨Z999,Z5321,Z999,Z999⟩,⟨Z1960,(R Z5751 u96 96),Z1960,Z1960⟩,⟨Z2828,(R Z6833 u92 92),Z2828,Z2828⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4211 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,Z5328,Z1004,Z1004⟩,⟨(R u98 Z1967 98),(R Z5762 u103 103),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6857,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4591 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1203 24),(R Z5455 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5861,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u123 123),(R Z7150 u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R Z483 u12 12),Z5133,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1437 u12 12),(R (R Z5555 u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,Z7606,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z758 80),(R Z5227 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 Z1755 98),Z5666,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2589 49),Z6608,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z5368 u96 96),Z1042,Z1042⟩,⟨Z2032,Z5786,Z2032,Z2032⟩,⟨Z2973,Z6918,Z2973,Z2973⟩⟩,⟨⟨Z283,(R (R Z4658 u56 56) u120 120),Z283,Z283⟩,⟨Z1304,Z5478,Z1304,Z1304⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5974,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3198,Z7315,Z3198,Z3198⟩⟩,⟨⟨Z512,Z5156,Z512,Z512⟩,⟨(R u93 Z1494 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6232 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3493,(R (R Z7731 u64 64) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5255,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z5689 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2662,(R Z6684 u123 123),Z2662,Z2662⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4455 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R Z5396 u103 103),Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,Z7039,Z2993,Z2993⟩⟩,⟨⟨Z320,(R (R Z4719 u56 56) u120 120),Z320,Z320⟩,⟨Z1351,(R (R Z5499 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u109 Z2322 109),Z6018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R Z7394 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z554,Z5186,Z554,Z554⟩,⟨(R u93 Z1531 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6371,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z7834,Z3613,Z3613⟩⟩,⟨⟨Z936,(R (R Z5281 u56 56) u120 120),Z936,Z936⟩,⟨(R u98 Z1845 98),(R Z5715 u96 96),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4526 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1155 24),(R Z5432 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u98 Z2180 98),(R Z5836 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3024,Z7092,Z3024,Z3024⟩⟩,⟨⟨(R u8 Z366 8),Z5090,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨(R u45 Z2339 45),Z6080,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3324,(R Z7537 u123 123),Z3324,Z3324⟩⟩,⟨⟨Z671,Z5208,Z671,Z671⟩,⟨(R u29 Z1569 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6500 u92 92),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3679⟩,⟨⟨Z988,Z5302,Z988,Z988⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5735 u96 96),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2781 u120 120),Z6801,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4219,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z5340,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1974,(R (R Z5770 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4611,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5459 u96 96),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u44 Z2245 44),Z5866,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7170 u123 123),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z491,Z5137,Z491,Z491⟩,⟨(R u29 Z1476 29),(R Z5563 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,(R Z7625 u123 123),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5233,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5672 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2604 113),(R Z6624 u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4339 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5372 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u8 Z2043 8),(R Z5793 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2979,Z6951,Z2979,Z2979⟩⟩,⟨⟨Z293,(R (R Z4679 u56 56) u120 120),Z293,Z293⟩,⟨Z1321,(R Z5483 u103 103),Z1321,Z1321⟩,⟨(R u45 Z2304 45),(R Z5986 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3207,Z7326,Z3207,Z3207⟩⟩,⟨⟨(R Z536 u12 12),Z5163,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z5593,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2476 80),Z6260,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3505,(R Z7786 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z907,(R Z5262 u96 96),Z907,Z907⟩,⟨(R Z1815 u97 97),Z5695,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2669,(R Z6708 u64 64),Z2669,Z2669⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4486,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,(R (R Z5404 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7055,Z2997,Z2997⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5062 u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1355 u92 92),Z5507,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6028 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3296,Z7492,Z3296,Z3296⟩⟩,⟨⟨Z564,Z5190,Z564,Z564⟩,⟨(R u93 Z1535 93),(R Z5617 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R (R Z7842 u64 64) u123 123),Z3619,Z3619⟩⟩,⟨⟨Z960,(R Z5285 u103 103),Z960,Z960⟩,⟨Z1854,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3876⟩⟩,⟨⟨⟨Z139,(R (R (R Z4538 u56 56) u96 96) u120 120),Z139,Z139⟩,⟨Z1186,(R (R Z5439 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u44 Z2197 44),Z5844,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3056,Z7099,Z3056,Z3056⟩⟩,⟨⟨Z406,Z5101,Z406,Z406⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5535 u96 96),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2360 109),(R Z6100 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z7543,Z3339,Z3339⟩⟩,⟨⟨(R Z695 u16 16),Z5215,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R Z6520 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3689⟩,⟨⟨Z992,(R (R Z5309 u56 56) u120 120),Z992,Z992⟩,⟨Z1948,(R Z5740 u96 96),Z1948,Z1948⟩,⟨(R Z2786 u120 120),Z6810,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4238 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5352 u96 96),Z1025,Z1025⟩,⟨Z1987,(R (R Z5775 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2952,(R Z6877 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z244,(R Z4627 u103 103),Z244,Z244⟩,⟨Z1254,(R Z5463 u96 96),Z1254,Z1254⟩,⟨(R u44 Z2253 44),Z5872,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7271 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z498 76),(R Z5141 u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1486 93),Z5570,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z6172,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R Z7709 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z5238,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6656,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4354 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z2067,Z5799,Z2067,Z2067⟩,⟨Z2985,(R Z7008 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R Z297 u72 72),Z4702,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1328,(R Z5487 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2314 109),Z5998,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R Z7351 u92 92) u123 123),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5174 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R Z5601 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6288 u123 123),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,Z7803,Z3564,Z3564⟩⟩,⟨⟨Z923,(R Z5267 u96 96),Z923,Z923⟩,⟨Z1824,(R (R Z5703 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2676 u120 120),Z6718,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4507,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R (R Z5412 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2136,Z2136⟩,⟨Z3009,(R Z7066 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R Z352 u103 103),Z5073,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1359 u92 92),Z5516,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3313 u96 96),(R Z7500 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5194,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5625 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6400 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3647,(R (R Z7852 u64 64) u123 123),Z3647,Z3647⟩⟩,⟨⟨Z970,(R Z5290 u103 103),Z970,Z970⟩,⟨Z1863,(R (R Z5725 u96 96) u103 103),Z1863,Z1863⟩,⟨(R Z2757 u56 56),Z6766,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4550 u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1193,Z5444,Z1193,Z1193⟩,⟨Z2205,Z5850,Z2205,Z2205⟩,⟨(R u44 Z3066 44),(R Z7120 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5111 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1417,(R Z5541 u96 96),Z1417,Z1417⟩,⟨(R u109 Z2364 109),Z6113,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3355,(R Z7556 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z722,Z5219,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6572,Z2575,Z2575⟩,Z3729⟩,⟨⟨(R u24 Z996 24),Z5315,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1954,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1954,Z1954⟩,⟨Z2804,(R Z6817 u64 64),Z2804,Z2804⟩,(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),Z5357,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2000,(R (R Z5779 u56 56) u120 120),Z2000,Z2000⟩,⟨Z2963,(R Z6890 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u8 Z263 8),(R Z4639 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1287 93),Z5470,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2263 44),Z5960,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3181 u64 64),(R Z7309 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z502,(R Z5147 u96 96),Z502,Z502⟩,⟨(R u93 Z1490 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2433 u103 103),Z6200,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3465,(R (R Z7721 u92 92) u123 123),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5247 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5684 u103 103),Z1789,Z1789⟩,⟨(R Z2651 u56 56),(R Z6672 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4406 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),(R (R Z5386 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5804,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2989,(R Z7026 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4711 u56 56) u120 120),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6010,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3245,(R Z7376 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5179 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),(R Z5606 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z6360 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,(R Z7810 u123 123),Z3582,Z3582⟩⟩,⟨⟨Z929,Z5275,Z929,Z929⟩,⟨Z1828,(R Z5710 u96 96),Z1828,Z1828⟩,⟨(R Z2680 u120 120),Z6726,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4518 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5416,Z1148,Z1148⟩,⟨(R Z2161 u34 34),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3017,Z7086,Z3017,Z3017⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5081,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z6066,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R (R Z7521 u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5201,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5631 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩,⟨⟨Z980,Z5296,Z980,Z980⟩,⟨Z1894,(R (R Z5731 u96 96) u103 103),Z1894,Z1894⟩,⟨Z2777,Z6793,Z2777,Z2777⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4575 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1197 u88 88),(R (R Z5450 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5854,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3089,Z7137,Z3089,Z3089⟩⟩,⟨⟨Z455,(R (R Z5123 u56 56) u120 120),Z455,Z455⟩,⟨Z1424,Z5549,Z1424,Z1424⟩,⟨(R u45 Z2383 45),(R Z6126 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,(R Z7582 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R Z747 u16 16),Z5223,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1750 98),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3738⟩,⟨⟨(R u24 Z1000 24),(R (R Z5323 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 Z1962 98),(R Z5752 u96 96),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2831,(R (R Z6838 u64 64) u92 92),Z2831,Z2831⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4214,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,(R Z5332 u103 103),Z1005,Z1005⟩,⟨(R u98 Z1968 98),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2839 u103 103),Z6858,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4605 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5456 u96 96) u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2241 u123 123),(R (R Z5863 u56 56) u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z7151 u64 64),(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5134 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1438 u12 12),(R Z5559 u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2394 45),Z6138,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,(R Z7611 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z759 80),Z5228,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u98 Z1756 98),(R (R Z5668 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2590 49),Z6610,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R (R (R Z5369 u56 56) u96 96) u120 120),Z1065,Z1065⟩,⟨(R u8 Z2034 8),Z5787,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2975,(R Z6931 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z290,(R (R Z4659 u56 56) u120 120),Z290,Z290⟩,⟨Z1307,Z5479,Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z5976,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3199,(R Z7318 u123 123),Z3199,Z3199⟩⟩,⟨⟨Z531,Z5158,Z531,Z531⟩,⟨(R u93 Z1495 93),Z5588,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2469,Z6240,Z2469,Z2469⟩,⟨Z3498,(R (R (R Z7732 u64 64) u92 92) u123 123),Z3498,Z3498⟩⟩,⟨⟨Z883,(R Z5259 u96 96),Z883,Z883⟩,⟨(R (R Z1812 u97 97) u103 103),Z5690,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2663,(R Z6688 u64 64),Z2663,Z2663⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,(R (R Z5399 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u109 Z2110 109),Z5814,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,(R Z7042 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z340,Z4723,Z340,Z340⟩,⟨Z1352,(R (R Z5503 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z6020,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3263 u123 123),(R Z7396 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z555,(R (R Z5187 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1532 93),Z5614,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6372,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7835 u123 123),Z3614,Z3614⟩⟩,⟨⟨Z957,Z5282,Z957,Z957⟩,⟨(R u98 Z1847 98),(R Z5716 u96 96),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2713 113),(R Z6737 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4527 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1158 24),Z5433,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u98 Z2182 98),(R (R Z5839 u56 56) u120 120),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3052,(R Z7093 u123 123),Z3052,Z3052⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5095,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1407 u92 92),(R Z5532 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2356 109),Z6082,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨(R Z692 u16 16),(R Z5211 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R Z6504 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨Z989,(R (R Z5303 u56 56) u120 120),Z989,Z989⟩,⟨Z1924,(R Z5736 u96 96),Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R Z6805 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4222 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z5342,Z1009,Z1009⟩,⟨Z1980,Z5771,Z1980,Z1980⟩,⟨(R u113 Z2939 113),(R Z6873 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u44 Z2247 44),(R (R Z5869 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7172 u64 64) u123 123),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z495,(R Z5138 u96 96),Z495,Z495⟩,⟨(R u29 Z1483 29),(R Z5565 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),(R Z6164 u123 123),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z7699 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z807 80),Z5234,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5673,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2605 113),(R Z6625 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4342,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5373,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2045 8),(R Z5794 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2982,Z6953,Z2982,Z2982⟩⟩,⟨⟨(R Z294 u72 72),Z4683,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2305 45),(R Z5988 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3208,(R Z7344 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2481 80),Z6272,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3506,(R Z7789 u123 123),Z3506,Z3506⟩⟩,⟨⟨Z920,(R (R (R Z5264 u56 56) u96 96) u120 120),Z920,Z920⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5698 u56 56) u120 120),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2670,(R (R Z6712 u64 64) u123 123),Z2670,Z2670⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z5405,Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z5820 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,(R Z7057 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5069 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u92 92),Z5508,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),Z6030,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3302,Z7493,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5191,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1536 93),Z5618,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z6388,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7844 u123 123),Z3620,Z3620⟩⟩,⟨⟨Z967,(R Z5287 u103 103),Z967,Z967⟩,⟨(R u98 Z1856 98),(R Z5722 u96 96),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2731,Z6743,Z2731,Z2731⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R (R Z4539 u56 56) u96 96) u120 120),Z141,Z141⟩,⟨Z1190,Z5441,Z1190,Z1190⟩,⟨(R u44 Z2198 44),(R (R Z5847 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3060 44),Z7101,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5104 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R (R Z5538 u56 56) u96 96) u120 120),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u109 Z2361 109),Z6102,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3341,(R Z7544 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z696,Z5216,Z696,Z696⟩,⟨(R u93 Z1594 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6524 u92 92),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3710⟩,⟨⟨Z993,Z5310,Z993,Z993⟩,⟨(R Z1950 u34 34),(R (R (R Z5743 u56 56) u96 96) u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2787,Z6812,Z2787,Z2787⟩,(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4239 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5353,Z1031,Z1031⟩,⟨Z1993,Z5776,Z1993,Z1993⟩,⟨Z2958,(R Z6882 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z247,(R (R (R Z4633 u56 56) u103 103) u120 120),Z247,Z247⟩,⟨(R u29 Z1255 29),Z5466,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2254 44),Z5954,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3158,Z7278,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),Z5571,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6180,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R (R Z7710 u92 92) u123 123),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5239 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5679,Z1770,Z1770⟩,⟨Z2628,Z6660,Z2628,Z2628⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4378 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1096 24),Z5380,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5800,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2986,Z7013,Z2986,Z2986⟩⟩,⟨⟨(R Z299 u72 72),Z4706,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1329,Z5488,Z1329,Z1329⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7352 u64 64) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z5175,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1503 29),(R Z5603 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),(R Z6290 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩,⟨⟨Z924,(R Z5269 u103 103),Z924,Z924⟩,⟨Z1825,(R (R Z5704 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2677 u120 120),(R Z6720 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4510,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2140 44),(R Z5825 u103 103),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3011,(R Z7067 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u8 Z354 8),Z5075,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R (R Z5517 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7513 u92 92),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5196,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1555 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6408 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨Z971,Z5292,Z971,Z971⟩,⟨(R Z1869 u108 108),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2768,Z6771,Z2768,Z2768⟩,Z3882⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4551 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1194,Z5445,Z1194,Z1194⟩,⟨Z2209,Z5851,Z2209,Z2209⟩,⟨Z3067,(R Z7122 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z446 65),Z5113,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z5543 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2365 109),Z6115,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3357,(R Z7559 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z724,Z5220,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5655 u96 96) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3732⟩,⟨⟨Z997,(R Z5316 u96 96),Z997,Z997⟩,⟨(R u98 Z1956 98),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2807,(R Z6830 u92 92),Z2807,Z2807⟩,(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4251,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1039 u92 92),(R (R Z5359 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2001,(R (R Z5783 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2964,Z6893,Z2964,Z2964⟩⟩,⟨⟨Z267,(R Z4643 u103 103),Z267,Z267⟩,⟨(R u93 Z1292 93),(R Z5473 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5964,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3182 u64 64),Z7311,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z503,Z5150,Z503,Z503⟩,⟨(R u93 Z1491 93),Z5578,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6212,Z2435,Z2435⟩,⟨Z3467,(R (R Z7722 u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z5685 u103 103),Z1799,Z1799⟩,⟨Z2652,Z6676,Z2652,Z2652⟩,Z3800⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4407 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1108 24),Z5388,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5807 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R Z7029 u123 123),Z2990,Z2990⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4714 u56 56) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1342,Z5493,Z1342,Z1342⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u123 123),Z7383,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u76 Z548 76),Z5180,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1508 29),(R Z5607 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,(R Z7814 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z932,(R Z5277 u103 103),Z932,Z932⟩,⟨(R u44 Z1835 44),(R Z5711 u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4519 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1151 24),Z5419,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u98 Z2170 98),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3018,Z7087,Z3018,Z3018⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z5084 u56 56) u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1370,Z5527,Z1370,Z1370⟩,⟨(R u45 Z2336 45),Z6068,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5204 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩,⟨⟨Z981,Z5297,Z981,Z981⟩,⟨(R u109 Z1905 109),(R Z5732 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z6795 u92 92),Z2778,Z2778⟩,Z3886⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4579,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1198 u88 88),Z5451,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z5857 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7139,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z459,(R Z5127 u96 96),Z459,Z459⟩,⟨Z1426,Z5550,Z1426,Z1426⟩,⟨(R u45 Z2384 45),(R Z6127 u92 92),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3413,(R (R Z7586 u92 92) u123 123),Z3413,Z3413⟩⟩,⟨⟨(R Z748 u16 16),(R Z5224 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 Z1751 98),(R Z5660 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2586 49),(R Z6596 u123 123),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3741⟩,⟨⟨(R u24 Z1001 24),Z5324,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u98 Z1963 98),(R (R Z5757 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6848,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30617 ok30617)
