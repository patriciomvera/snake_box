import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s9482 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 66528305913909) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403964941) (lf 3482023) (lf 59926403964941) (lf 59926403964941)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (lf 6510321693)) (node (node (lf 25840603750407) (lf 66528440148023) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460909) (lf 3424565) (lf 12953460909) (lf 12953460909)) (node (lf 12819226783) (lf 139651667968076) (lf 12819226783) (lf 12819226783)) (lf 8523603999)) (node (node (lf 14429905047) (lf 991337) (lf 14429905047) (lf 14429905047)) (node (lf 1098977826827436180) (lf 3285391) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510223437) (lf 15369543845)) (node (node (lf 1581215) (lf 115457101795695841518534718) (lf 1581215) (lf 1581215)) (node (lf 1548443) (lf 1572928) (lf 1548443) (lf 1548443)) (lf 135254830145686) (lf 139104127590605))) (node (node (node (lf 1204363) (lf 136905641320629) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 3440925) (lf 130304007577741) (lf 130304007577741)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (lf 6241755165)) (node (node (lf 95668115988618) (lf 136905775538359) (lf 95668115988618) (lf 95668115988618)) (node (lf 7717953587) (lf 3506491) (lf 7717953587) (lf 7717953587)) (node (lf 11806208975238779568176) (lf 136354475212896) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 17114587295)) (node (node (lf 1286299) (lf 1024123) (lf 1286299) (lf 1286299)) (node (lf 93696104730989123407855638) (lf 3416479) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5839167571) (lf 16712016103)) (node (node (lf 1843393) (lf 1148555359906676926) (lf 1843393) (lf 1843393)) (node (lf 9224227824150015983770) (lf 1753174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8120967255) (lf 1067481769849749676))) (node (node (node (lf 1006739467) (lf 139104933028021) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 3359007) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4228309039) (lf 116561118134336) (lf 4228309039) (lf 4228309039)) (lf 16980353237)) (node (node (lf 46732801187861) (lf 136905775440087) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089971177462849682) (lf 3547567) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 630859) (lf 139654620758136) (lf 630859) (lf 630859)) (lf 1594336947366314084)) (node (node (lf 10478164998020038606868) (lf 2056435) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107989974220062870) (lf 1294366) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 5704933445) (lf 15906726091)) (node (node (lf 15369412773) (lf 8523817025) (lf 15369412773) (lf 15369412773)) (node (lf 4094074925) (lf 2080894) (lf 4094074925) (lf 4094074925)) (lf 1827037) (lf 8523735087))) (node (node (node (lf 918828892453707914) (lf 139104664461525) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1450033) (lf 3490079) (lf 1450033) (lf 1450033)) (node (lf 12953575599) (lf 138551351017536) (lf 12953575599) (lf 12953575599)) (lf 8523620447)) (node (node (lf 1237015) (lf 140204310421687) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 3539291) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 100344827939109294114947084) (lf 15906709733)) (node (node (lf 10551960982613777399830) (lf 1139548161054703804) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023605) (lf 1425454) (lf 66524816023605) (lf 66524816023605)) (lf 1098999269653250196) (lf 1941613)) (node (node (lf 11745468587) (lf 8389402689) (lf 11745468587) (lf 11745468587)) (node (lf 8389107741) (lf 105563719991326) (lf 8389107741) (lf 8389107741)) (lf 1827027) (lf 16577896691)))) (node (node (node (node (lf 1138821) (lf 68727329169461) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 3277077) (lf 59926672416781) (lf 59926672416781)) (node (lf 16980091061) (lf 116559775957036) (lf 16980091061) (lf 16980091061)) (lf 6241820749)) (node (node (lf 3154370575) (lf 69826975031351) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 3424567) (lf 1466419) (lf 1466419)) (node (lf 17114325167) (lf 136353669906516) (lf 17114325167) (lf 17114325167)) (lf 15101321431)) (node (node (lf 1237141) (lf 16712122612) (lf 1237141) (lf 1237141)) (node (lf 1098981675319459988) (lf 3482023) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6510223433) (lf 15638257831)) (node (node (lf 1843359) (lf 1148555360443678942) (lf 1843359) (lf 1843359)) (node (lf 1564851) (lf 1638472) (lf 1564851) (lf 1564851)) (lf 6510272597) (lf 139104127590573))) (node (node (node (lf 80273610948740) (lf 139104664576213) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941189349415) (lf 3473693) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362592311) (lf 105565196386356) (lf 4362592311) (lf 4362592311)) (lf 8389369885)) (node (node (lf 95668115988614) (lf 140204444672231) (lf 95668115988614) (lf 95668115988614)) (node (lf 3691405331) (lf 3375425) (lf 3691405331) (lf 3691405331)) (node (lf 106115624304816) (lf 138553498501216) (lf 106115624304816) (lf 106115624304816)) (lf 1843297)) (node (node (lf 1302683) (lf 1040507) (lf 1302683) (lf 1302683)) (node (lf 855784546461073558) (lf 3359103) (lf 855784546461073558) (lf 855784546461073558)) (lf 14430150867) (lf 16712016101)) (node (node (lf 123158188507292) (lf 8523849825) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575925) (lf 1835104) (lf 4362575925) (lf 4362575925)) (lf 6510256201) (lf 1957999))) (node (node (node (lf 7453250302387237781643) (lf 136905641205973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 3408159) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 4228309023) (lf 117660629778496) (lf 4228309023) (lf 4228309023)) (lf 16980353229)) (node (node (lf 10182981059645083369476) (lf 136905775440055) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 3457357) (lf 1482805) (lf 1482805)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (lf 1892581)) (node (node (lf 10478164998020038606860) (lf 2056427) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (lf 1098999269653364932) (lf 15906726059)) (node (node (lf 99517413499013) (lf 8523620417) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074909) (lf 105563585773596) (lf 4094074909) (lf 4094074909)) (lf 1810643) (lf 140203773485231))) (node (node (node (lf 918828892453707908) (lf 139104664461493) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 3522847) (lf 35737416622125) (lf 35737416622125)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (lf 6510338079)) (node (node (lf 47832447049751) (lf 140204310323415) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 3318163) (lf 134702322573461) (lf 134702322573461)) (lf 7449747531) (lf 16443580645)) (node (node (lf 10551960982613777399822) (lf 1139548161054572732) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 139649654702126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 135254830145746) (lf 59930162339885)) (node (node (lf 15772016811) (lf 8120967233) (lf 15772016811) (lf 15772016811)) (node (lf 12953559221) (lf 138549069316126) (lf 12953559221) (lf 12953559221)) (lf 9224371956932425629850) (lf 16443662515)))) (node (node (node (node (lf 1204357) (lf 139104933028083) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 3375389) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (lf 8389369941)) (node (node (lf 96217938911371) (lf 140204444672243) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 3359035) (lf 3691421747) (lf 3691421747)) (node (lf 17114325151) (lf 138552827412566) (lf 17114325151) (lf 17114325151)) (lf 17114603743)) (node (node (lf 237595) (lf 16712122600) (lf 237595) (lf 237595)) (node (lf 31339772796967) (lf 3449251) (lf 31339772796967) (lf 31339772796967)) (lf 123709085556937) (lf 16577847527)) (node (node (lf 1581213) (lf 1148555360443678910) (lf 1581213) (lf 1581213)) (node (lf 1564827) (lf 1671244) (lf 1564827) (lf 1564827)) (lf 5839167561) (lf 139104127393965))) (node (node (node (lf 1409392645) (lf 139104933028069) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 3490077) (lf 61026184060943) (lf 61026184060943)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (lf 15101305037)) (node (node (lf 12013707411) (lf 140204444672215) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 3408193) (lf 12148170899) (lf 12148170899)) (node (lf 117111747322053) (lf 139653010145376) (lf 117111747322053) (lf 117111747322053)) (lf 794705)) (node (node (lf 1269907) (lf 2072827) (lf 1269907) (lf 1269907)) (node (lf 1107989974220161174) (lf 3383707) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16309199059) (lf 16712016073)) (node (node (lf 29140078338053) (lf 8523849793) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575917) (lf 2031736) (lf 4362575917) (lf 4362575917)) (lf 8120967253) (lf 69826438324271))) (node (node (node (lf 42334217805837) (lf 136905641205941) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 3440927) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (lf 16980353181)) (node (node (lf 12147925125) (lf 136905775308983) (lf 12147925125) (lf 12147925125)) (node (lf 64325255864341) (lf 3457359) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928551710733) (lf 1044912086343680012) (lf 59928551710733) (lf 59928551710733)) (lf 1925351)) (node (node (lf 8117414155484147122316) (lf 114852565098911132447113276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66524279136309) (lf 1409068) (lf 66524279136309) (lf 66524279136309)) (lf 1098999269653364884) (lf 16040943819)) (node (node (lf 12282355879) (lf 8389599329) (lf 12282355879) (lf 12282355879)) (node (lf 4094009373) (lf 117658213859356) (lf 4094009373) (lf 4094009373)) (lf 1810635) (lf 140203773452463))) (node (node (node (lf 1171471) (lf 139104664330421) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 3457325) (lf 106114751783085) (lf 106114751783085)) (node (lf 12819292335) (lf 117661435084876) (lf 12819292335) (lf 12819292335)) (lf 6376054815)) (node (node (lf 10671546515) (lf 140204310323383) (lf 10671546515) (lf 10671546515)) (node (lf 846776247694688404) (lf 3514795) (lf 846776247694688404) (lf 846776247694688404)) (lf 12322920488879407054862) (lf 16443613413)) (node (node (lf 8191210140077751713934) (lf 1139548160517701820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 1474612) (lf 1564861) (lf 1564861)) (lf 122060220809366) (lf 139104127639757)) (node (node (lf 26941055131685) (lf 3260675) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (lf 1810525) (lf 9224480056519836713138)))) (node (node (node (node (lf 1138823) (lf 136905641320661) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 3391773) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16980091037) (lf 138550008840236) (lf 16980091037) (lf 16980091037)) (lf 6241820701)) (node (node (lf 96217938911367) (lf 136905775538391) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557187603) (lf 3391803) (lf 3557187603) (lf 3557187603)) (node (lf 9371810785588483047582) (lf 139652339056726) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114587351)) (node (node (lf 253979) (lf 16712106216) (lf 253979) (lf 253979)) (node (lf 93694038668630720082395158) (lf 3391869) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15034097864) (lf 16040911015)) (node (node (lf 1843357) (lf 1148555360443547838) (lf 1843357) (lf 1843357)) (node (lf 1466539) (lf 1736788) (lf 1466539) (lf 1466539)) (lf 8120885333) (lf 1135037413930598572))) (node (node (node (lf 1646729) (lf 139104933028053) (lf 1646729) (lf 1646729)) (node (lf 91276186993368266130636814) (lf 3522845) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4362592287) (lf 112163071557696) (lf 4362592287) (lf 4362592287)) (lf 16980386013)) (node (node (lf 1220629) (lf 140204444672183) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 3506497) (lf 16308936883) (lf 16308936883)) (node (lf 1044949476249731208) (lf 138555109113976) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 123709958095056)) (node (node (lf 1269899) (lf 2089211) (lf 1269899) (lf 1269899)) (node (lf 1107986125593821334) (lf 1277980) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16309215443) (lf 16040960235)) (node (node (lf 12148121765) (lf 8523817057) (lf 12148121765) (lf 12148121765)) (node (lf 8389140541) (lf 2064508) (lf 8389140541) (lf 8389140541)) (lf 104576584825608356753915930) (lf 69826438291503))) (node (node (node (lf 918828891447050372) (lf 136905641074869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 3473695) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8523341855) (lf 136352327729216) (lf 8523341855) (lf 8523341855)) (lf 6510338135)) (node (node (lf 14295670933) (lf 140204310421719) (lf 14295670933) (lf 14295670933)) (node (lf 93089501971846011145191444) (lf 3391835) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344237589254090412032012) (lf 8707800029585975410702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 133056612319460)) (node (node (lf 1302559) (lf 1139548161054703836) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 138550008840236) (lf 66524816023607) (lf 66524816023607)) (lf 1098995421161226388) (lf 9224444023324234301610)) (node (node (lf 3154485291) (lf 8389599297) (lf 3154485291) (lf 3154485291)) (node (lf 8389107757) (lf 139648446742556) (lf 8389107757) (lf 8389107757)) (lf 1810587) (lf 131407344877742))) (node (node (node (lf 25840603750411) (lf 2023543) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460911) (lf 3506479) (lf 12953460911) (lf 12953460911)) (node (lf 17114325175) (lf 138552156323916) (lf 17114325175) (lf 17114325175)) (lf 778271)) (node (node (lf 10671546503) (lf 140204310192311) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675319574676) (lf 3309923) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1712209) (lf 15906676933)) (node (node (lf 1302685) (lf 9335178535360133824700) (lf 1302685) (lf 1302685)) (node (lf 1548467) (lf 1490998) (lf 1548467) (lf 1548467)) (lf 135254360342678) (lf 139104127639725)) (node (node (lf 24741897609229) (lf 3293443) (lf 24741897609229) (lf 24741897609229)) (node (lf 16980123837) (lf 105564659515436) (lf 16980123837) (lf 16980123837)) (lf 6510321741) (lf 2007157)))))
set_option maxRecDepth 524288 in
private def p9482 : Prog := (q (q (ReplayFast.packedGroup 6 0x26c0944055832a0152111c2230191073605281cc84fb00e408b420f841e0cea120c0d3048108d60de8340838f034c11a4143843a0aa204ac14305c5024e04a81c701250616124818504f908ee0e28252846f08ec11b81b68653040c12d4315834a063c12981c5067d0c3612d8171018a094a162c105045204cc15a82a783be06da0e2c1c5068e0ad2014c22f0019000601480010175093e0d3822d049d0a7e0d2824e852f047c19f408381ea020c029412b81f604aa144c12505910a0613181310046050409e427f8136024603b80230121097608d82c880ab041c02a42598326053a110c0a501aa088406440c180de03020abc21702ad07a60d981b503d10946081818f04a10806139830c82bb068c0ae40d18052034402c418183020b3a0f3c12303cd01c613980708267041412c407b80f604ca047c29f011d005e07a8052801306640cd82d2800b00240028016819f07cc068819e80fb06440674031808a00c403e81f2816f00c405b81f28173080405c425983c6083412c4241814a032608980c8817f085c05f4235814a02e2063c0ff037d022e04580c6839307241224229820a0d3a101c0d3045107e608280e8817303cc05c81f2814303f405081f8839b03cc0f9833d040504b60e6812c844f0a1c0f94109820a04220dfc191037d02e601880b88427064c1094215841e090a109c1e1041a095a104c19304ba096c0ee81e1054d033e107825680fb0a14144815904fe01f2020c2350082033a101c0310405081e109820703ad07ce0798187006201420cfc113033d02de144827f016d032601d819d01920a0402c40b9867a02e20ebc1f303ad04661208334813f046404f41178342045c02c4033822e00ca085c10b025107f607d8296829f040c128407380e60c5206dc19304ba07740a740878532036a012c025010d07960f28314810b009404241f9823604aa0f2c0710659053e0d481f9003103e608c809d025500a607c8028815b053c113820903f901ce0f2832a80e309c41944037842e00dc060404d8422060a01fc21500e2030201ec1cd048d00ae01f803c804f0134056802a8017009c005403580e600d4060411d858a009608e828a8017009400541fd815e07f211ec0af04120d0a048c263022a02420dec23d03790a9615280e884530ce409441f7835207dc00c41e584ee0ca20ebc1f5036d06f611c81b6826707cc099419f8076067402c4157806e055a0c4c229046606da09cc0f50271032e07a80ca82c3040c0cf40bb81f20582016c0bb0059060e0ca834a819706240de401180ea032a006c1a5023e094a000c011001a00020bcc131030605ba0aac17102f2085c0aa419f842209620b0c18b00a504be11682428213079412e405b833e094c127810903d604f402d40c584560582047c10b013601dc09480db018a023a016c02d03ad04b6096812e83ef07140fb40338342016a000c00100650d3e102825a869b0b6417082b181360b520e3c1cf038d06fe107825a826f06440818136837b00540294139828205fc00a8053056204e20a9c1bf037a054a0eac1d502f504e60bf81388697041c12d42b9832a0ae2162c0ed01360b12166c123059308b40d38252858b01dc04342c380ea030a15fc1a5057b048c19f4203840602e215dc1a7068901f603e80b68123024414c829e8573041c15a4139826204e2128c21104b506c612881b0856f063c08281a5023e0ad4129833f03be07e2159c105031e096a0aac03702a90a06134829483f307140fc415d8296057209ec28102790ac6150828a835304940d4825283f7069412941d783f602c205fc037017d04ce09981d6855300dc19d42a7840a06da152c07b036d0a8e16f803b05d10a0e0d281ae80030a0c0004137849a04da00dc14100350146022805080b7011c02d425584920952029c04500a50166023805884c3092c130429b85620a6a147c2b1051d094615d825085430b0c159427f858a0a8213ec2c904f9099e164826683630afc0d8416f857205ba13ec2b702dd036e15480da84cf0a9c06d400184fa0002128c27f00010536128814c84bb093412e4263833e0d2a0fec25103f9093e127826284a7093c1334055809201520ebc25303ad096e126825a84b3093412c4257849a095a02ec04b00b9097e126825e847f047c11f4019849e00620adc14b02b500f601e800a851b0a3406d82bd055105ce02b806a82b30b3415280da82af055c0b9815882c308940db415f839e07da068c2870525033e0af817902c1030e06780e301a1030606180df01810a761178340823b0b0c14e40cb823a032a134c2c5054505360a681fc838f071c0db4137843a096a00dc13102fe04da00cc1a9024a09a2001c0190006006a11fc24f034e08fc133434b808e0454011805a8693086410581b6868f073c0fc4345849e046c134425d832609720fcc24d04b609740fc81bd036d0d0e127822504ce05e40fe4341823e079a027c1ab00d5004e0278012852f0464095428185020a5a19fc24f04d10b0607e80a102550a0e1608282856b093412e428185020ad204fc09f02550cf615082c5051109960e6824483cf093c13240e7839e079a04bc0e7012d0a1e1648286805701e408080e8805301140c58050800f00a4003802a8677052c0aa42c785920b1a19cc2ab05230b341484299857a0a62165c2cd0595) (ReplayFast.packedGroup 6 0xa4c0b1826705ce028c05f401b800a0b72004c1c301850016004800504ad0026032802301fe027c0028023042a0b3c06382e7001202a416a4009800a008c10a8061018e0b9c0f9828505220024012820905ca092c00d40258046001410a82af018e0b9c0b182e904620722011c005016100660698044802f0624122400580a6008c01280050352006411281d703960834123400580a6005c0118025000a013a03ec2d5059e0b9409c81d902c601f417340258046014c012828905d202ac041402585a20094011801700a6020409880490105020616c826305220aac08680eb069a0b54094809101a607ac14e82de804b005c170402383f2005e03080a100ca014c12e82e9010e0b3c0c0802505aa03c4168805304ba0ba40cb82ef0492058c17380a705be0a8c0528113033e008c0688293058e005c040825503fe02d40648242814f081c029402580ca014c12e82e9004a021e063808382c60b9a012c2d905a2014c12e82e903020b3c16a8077022a03c40d582ef0492008c16f81ad000d008e0238086800f0b6416a82d1053a08bc00381eb004a008c041833704ca051a029c20500c2014c03282ce80a70b4402980c481170b9c05c82de80a703fc04f82d904c60a4c14381f305da0b9c0c882ad01590116075810a803703d40bf801500a60a2c150828f008a006c0bc40378246055c01b823d02aa070412f403b833e00ec02380eb0406034c052808a80e30c2c053807080db01b403840b781e602da059c07103c9012e02581cc808302cc020408b8222022a065c16302d20c8a056c16905d1021e0528087033d02ae00c81f7039e01f2035c04d00d5021609f812d0129005e1438181059e02ec00b82d680e703ec04f404185d2010404282d9015603e40568073016102b6056814300ca0b3c10a81610422076409c830302d600f418040ad815a0aea055c05f05a1021602082e50156021405840ab834e08ec039c25d0189010616c805f00e601040c6831304f20c9412c8161009a0c740ec82f5023a00b41824041819a02ac02081bd020e093c056c1eb03cd010606680ab022a02b412681030422053c0b08151008204bc0c1824702ee05f40ec81e9024e08ac0dc81b700ee074c07480a3019609cc07e83208197011c187831b05e6005412580f5051a014a055c1e30156032a066c0a704b2093c0f580cb019a09e407c82b101220c1a041c26305260a1c0418090819b029c12c80cb049e07ac07c834d01220bfa065c2f904f20bea055c211025d01ce0fe81ab00e604dc0b640a982c604c2000c0ab0001029e0de819300d902360a482e680bf018402f82e0810b064c0a7821480db053c0de405f83fa07c402f82dd00da08a202fc2d903e20b7402f82cf02060b5411480db02c20664172406d824a040200fc1a10496045403b80f101960a1414882cb02b2045c01980a30152029c01c80cd043e09840f781ed011a007a012c15f0366039a00fc07701e20094042803303b601b4010801f036101ee03d80d503ba078410581d7046901ee03d80d5029a08640fa823480ab084c02a4269852209f400840ed81da098a103c29d045e081c121402d82c208440ef802d0485054e0a5815284bf075c15e4223814a088a042c015010a032a04dc09b0659096e116829e820f041c18740ed867203b408682a88203040410881610266077c186425784520b820a9c19102a60382115c30904e60bfa114c27305e1078e17c827305f901c60d581e300e209ec19840258196005401241e783360a0209ec2cf01960b52039c1e700e504c607c82e880ff03d403f408f81da023a07ec11d05ed03e609880fd01f204f2104c20905b50856178826f05d9082613182d2827b04c403082c1023604f408480b0827b0b4416c82f1027a0b92098c131040b0b840fec27b05d904c60fc82e1021209cc17282f1034e0a24166822d05a20b640a0805b8262008c02d41f985c207c613c82ee83cf07c413d8279065d06f60f3827304f20cca0a8c0ad042206f411882428037054400d41f1862e09d418c41e7863609ac18c41e3863609bc18b416d862e05b418841438322050a0dec1bd02c1073603c81f8820b0414106825e832b034c0e6414182820b92083c279063d0176090805c818b0bbc13a82ec81630bc413582ee800b0654002405580fa08540ee8188809304140df402d82660312002c1e70246041c024824d009a078c0c182b9040a08340f481d7054a0a7401680b1000a01520f1c1070306084c104820503c5079e09982c50452078e0eb822b03cd075611281d6837b078c153418d862609cc1934145831a0514141409d813a07f20ccc1d90239022e149829504ce09a4045413d833205040988263004607c409e40e1834e052c0c8824d04ae0ad410c80dd01c20cac0ea833e829b06441a4825681ab064412d825701be07840ee81bd046a05340eb40b9814a035405c425f83c6097a064c21f0191039607280e106290cee0918314866b063c0d7411f823e0c5202ec00b00b908ee08d80ff032608ea04bc0e3012d0cb60f88090840703ac101411d802a047406541f9824207e2157c0ff041106ee0dd81b904ad083e0c8820e806303d4018408f855e023a195c1a7046e094a156c1a701fe046c11dc23b068907e612681f88407043c101819e80ff011415582ad02b20a1c03f80168553)) (q (ReplayFast.packedGroup 5 0x2400b400b80060bc413682e080070b840008005034a000c174800b05da00a4166822d00ce0b7c16780d3001e0034177802302b60b9a006c0050592037416682d9034a063c19a82b5020a04fc013400b80060ba41708001000a001c167827705de08fc009808a800700140d282e10002001c167800b05da09dc06c822102ce0bbc16f82e7031e0adc006829704720b54007807b03ae0b9400181bb002a0462007c2d505c203b416c400b800e0b3c00281a5000200a416f8241019e087c1738253001e037416c81bf00760924177400180020094170400180020bc401582dc80030004176800500d20b84010800505ba01a4170800b034a0004176818f02060cec15a821d0436047c16c82e705be059c06b82e9035e04fc01380ed05a9009e00281a50212077c172823700b5008613b82ee80170014005806905c1002e00282dd00160bbc000827705d9002e0c783288003001416e802500ce094417782cf008e0b84077818b04da0bc401482df004e0a4c14380bb005a0ba40ce803500a200bc14c810f049200fc00582d9018200f416a82e300ee023c0b282670042000201ac2c7000a094417781ff042e09541738149030a04d4172814502ca0b8a016c00504a20bbc03382cf0316009417080ef04da0bc401482df004e0a4c1438051005e0b3412d82c905b207ac07180dd017a01bc13f82d480570014136827105de09441764027804a0b840cf82e904ee0bb4166826305b1009603480048047065416f401b81be071404b40138296063c12681a301ca03840a9817b03a208dc0ad400b8016003e09181fa8017075415f400780ce001617581ab000a001c00781bd0166002c02682010615002e0078229000a006c003800f03c6017c09081bd049a06ac059830b00da08440b0817102ea008c099804b00f2009c01a80af00ba002c049802b0112004a011c007001e0bcc0028071061e06f40d580b3061605840ec81390455006e00380050356015c00781bd0166006c0358200803700140078007061606ac05981bd009a05ca007c023001e001c0fc801b009a0844016812f00fa0ba2011c00f000e006c12c81f8801f0814003c01b001e008c003804d059e027412c816105ca076409c82d48047001c00d80230081003e00d8073001d008e09b8082801f006c003813701960102003c0b1000e018416840078142031400d825d000e00dc04182e8800f031408d801b00ca0604095809904ba0ba40cd804705b20bbc16a80070492050404a8263012204ec007829b02de0214046400785b20454062801b00ca060412e82e9008e015c07d81ab05de0b541678007049203dc03b82df033e) (ReplayFast.packedGroup 3 0x82d100c60012000c00500d20b8400182f1000209c4176400180160bbc00382cf00060bc412582e1021e0004002800905be034c11182e9001a057417381c703fe003c15982d4801f034c05280b7030e00c403f8018801b002c177800100060bc400482df05c2034c11182e9000e0b3c0d0810f0072010c02c820f0526089c173400980160bbc00382cf00060bc4000804700120b9c0df804900aa037c06e82d505ca04f400f828504d20b62004c00500160bbc0c78007059e000c178800103e60a141488117006600e400e800905aa003416c82c300ea006c008400d80060bc404d82e080130b1408281b50466)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9482 : (runProg 5 (evenMask 217) (s9482,get4 s9482 0) p9482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u84 := (R (R (R (R (R Z4795 u8 8) u20 20) u56 56) u72 72) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s9482 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2962,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1105,Z3335,Z1105,Z1105⟩,⟨(R u93 Z1531 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2333 45)⟩,⟨⟨Z317,Z3009,Z317,Z317⟩,⟨(R u84 Z1238 84),Z3566,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u93 Z1593 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2398 45)⟩,⟨⟨(R u76 Z548 76),(R u64 (R u44 Z3069 44) 64),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1357 u92 92),Z3823,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u39 Z2032 39),(R u113 Z2558 113)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z3237,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2240 u99 99) u108 108),Z2777⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z3454,Z1137,Z1137⟩,⟨Z1553,(R (R Z5505 u56 56) u120 120),Z1553,Z1553⟩,(R u45 Z2338 45)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3029,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),Z3595,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1627 u16 16),(R (R Z5863 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u109 Z2424 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R u45 (R u29 Z3115 29) 45),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1383,Z3875,Z1383,Z1383⟩,(R u45 Z2084 45),(R u84 Z2663 84)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z3261 u128 128),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1499 93),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u44 Z2248 44),(R Z2783 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2985,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z3460,Z1172,Z1172⟩,⟨(R u29 Z1564 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2361 109)⟩,⟨⟨Z478,Z3033,Z478,Z478⟩,⟨(R Z1304 u81 81),Z3620,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5870 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R Z694 u16 16),(R u109 (R u93 Z3150 93) 109),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1411 u92 92),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u44 Z2138 44),(R u113 Z2713 113)⟩,⟨⟨(R u84 Z924 84),(R u64 Z3271 64),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2313 109),(R u39 Z2807 39)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z2989,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1201,Z3465,Z1201,Z1201⟩,⟨(R u93 Z1581 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2385 45)⟩,⟨⟨Z512,Z3038,Z512,Z512⟩,⟨Z1330,Z3741,Z1330,Z1330⟩,Z1948,(R u113 Z2549 113)⟩,⟨⟨(R Z747 u16 16),(R Z3206 u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),Z1426,Z1426⟩,(R Z2188 u108 108),Z2734⟩,⟨⟨(R u93 Z1070 93),(R u64 Z3280 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u29 Z1510 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2318 109),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2965,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z3417,Z1111,Z1111⟩,⟨(R u93 Z1533 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2334 45)⟩,⟨⟨(R u39 Z320 39),Z3018,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1254,Z3575,Z1254,Z1254⟩,⟨(R u93 Z1594 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2409 109)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z3101 u92 92) u108 108) u128 128),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1359 u92 92),Z3830,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u39 Z2035 39),(R u113 Z2605 113)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z3258 u128 128),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u44 Z2243 44),Z2778⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2978,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1149,Z3455,Z1149,Z1149⟩,⟨(R u29 Z1554 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2339 45)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3030,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1266 29),Z3614,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5864 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2435⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R u45 (R u29 Z3121 29) 45),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1407 u92 92),Z3880,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2110 109),(R u84 Z2669 84)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R u64 Z3267 64),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u44 Z2253 44),Z2787⟩⟩,⟨⟨⟨Z244,Z2986,Z244,Z244⟩,⟨Z1195,Z3462,Z1195,Z1195⟩,⟨(R u29 Z1565 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2363 109)⟩,⟨⟨(R Z483 u12 12),Z3034,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1307,Z3675,Z1307,Z1307⟩,⟨(R u109 Z1905 109),(R (R Z5871 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z695 u16 16),(R u109 (R u93 Z3151 93) 109),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1414,(R (R Z4783 u8 8) u72 72),Z1414,Z1414⟩,(R Z2183 u108 108),(R u113 Z2714 113)⟩,⟨⟨Z926,(R u64 Z3274 64),Z926,Z926⟩,⟨(R u29 Z1506 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2314 109),Z2828⟩⟩,⟨⟨⟨(R Z299 u72 72),Z2990,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1203,Z3467,Z1203,Z1203⟩,⟨(R u93 Z1583 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 Z2386 45)⟩,⟨⟨Z531,Z3042,Z531,Z531⟩,⟨Z1343,Z3756,Z1343,Z1343⟩,(R u39 Z1980 39),(R u113 Z2550 113)⟩,⟨⟨(R Z748 u16 16),(R Z3207 u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R Z2236 u99 99) u108 108),Z2753⟩,⟨⟨(R u93 Z1083 93),(R u64 Z3283 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u93 Z1527 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2328 109),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2973,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z3451,Z1116,Z1116⟩,⟨(R u93 Z1535 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2335 45)⟩,⟨⟨Z340,Z3026,Z340,Z340⟩,⟨(R u29 Z1255 29),Z3589,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u93 Z1595 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 Z2411 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z3103 u92 92) u108 108) u128 128),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1362,Z3861,Z1362,Z1362⟩,Z2067,(R u113 Z2612 113)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z3259 u128 128),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u44 Z2244 44),Z2780⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2983,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z3456,Z1158,Z1158⟩,⟨(R u29 Z1555 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2357 109)⟩,⟨⟨(R u65 Z440 65),Z3031,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z3615,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1749,(R (R Z5865 u56 56) u120 120),Z1749,Z1749⟩,(R u64 (R u44 Z2452 44) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1409 u92 92),Z3881,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2115 109),(R u84 Z2674 84)⟩,⟨⟨Z900,(R u64 Z3268 64),Z900,Z900⟩,⟨(R u29 Z1502 29),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u44 Z2254 44),Z2802⟩⟩,⟨⟨⟨Z267,Z2987,Z267,Z267⟩,⟨Z1198,Z3463,Z1198,Z1198⟩,⟨(R u29 Z1567 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2365 109)⟩,⟨⟨(R u76 Z499 76),Z3035,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1323,Z3684,Z1323,Z1323⟩,⟨Z1934,(R Z6986 u92 92),Z1934,Z1934⟩,(R u113 Z2511 113)⟩,⟨⟨Z722,Z3183,Z722,Z722⟩,⟨Z1417,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),Z1417,Z1417⟩,(R Z2185 u108 108),(R u113 Z2719 113)⟩,⟨⟨(R u84 Z967 84),(R u64 Z3276 64),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1508 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2315 109),Z2831⟩⟩,⟨⟨⟨Z300,Z2991,Z300,Z300⟩,⟨Z1229,Z3531,Z1229,Z1229⟩,⟨(R u93 Z1590 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2395 45)⟩,⟨⟨(R u76 Z539 76),Z3043,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1354 u92 92),Z3763,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u39 Z2001 39),(R u113 Z2553 113)⟩,⟨⟨Z776,(R Z3208 u128 128),Z776,Z776⟩,⟨(R u93 Z1484 93),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2237 u99 99) u108 108),Z2768⟩,⟨⟨Z1096,Z3323,Z1096,Z1096⟩,⟨(R u93 Z1528 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2329,Z2942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2975,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z3452,Z1119,Z1119⟩,⟨(R u93 Z1536 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2336 45)⟩,⟨⟨Z343,Z3028,Z343,Z343⟩,⟨(R u29 Z1260 29),Z3591,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1604,(R (R Z5859 u56 56) u120 120),Z1604,Z1604⟩,(R u109 Z2420 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z3104 u92 92) u108 108) u128 128),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1381,Z3874,Z1381,Z1381⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u113 Z2614 113)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z3260 u128 128),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u44 Z2245 44),(R Z2782 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z2984,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1169,Z3458,Z1169,Z1169⟩,⟨(R u29 Z1556 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2358 109)⟩,⟨⟨Z459,Z3032,Z459,Z459⟩,⟨(R u93 Z1287 93),Z3618,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1870 u108 108),(R (R Z5869 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1410 u92 92),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2121 109),(R u113 Z2708 113)⟩,⟨⟨(R u84 Z920 84),(R u64 Z3270 64),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2312 45),Z2805⟩⟩,⟨⟨⟨(R Z296 u72 72),Z2988,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1200,Z3464,Z1200,Z1200⟩,⟨(R u29 Z1569 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 Z2383 45)⟩,⟨⟨(R u76 Z501 76),Z3037,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1328,Z3735,Z1328,Z1328⟩,⟨Z1946,Z7147,Z1946,Z1946⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z724,(R Z3205 u128 128),Z724,Z724⟩,⟨Z1420,(R (R Z4811 u8 8) u72 72),Z1420,Z1420⟩,(R Z2186 u108 108),Z2731⟩,⟨⟨(R u29 Z1044 29),(R u64 Z3277 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u29 Z1509 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2317 109),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨⟨Z314,Z2999,Z314,Z314⟩,⟨(R u84 Z1232 84),Z3542,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u93 Z1592 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨(R u76 Z543 76),Z3044,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1356 u92 92),Z3773,(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2030,(R u113 Z2554 113)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z3209,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2239 u99 99) u108 108),Z2769⟩,⟨⟨Z1101,Z3325,Z1101,Z1101⟩,⟨(R u93 Z1530 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2331 45),Z2946⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9482 ok9482)
