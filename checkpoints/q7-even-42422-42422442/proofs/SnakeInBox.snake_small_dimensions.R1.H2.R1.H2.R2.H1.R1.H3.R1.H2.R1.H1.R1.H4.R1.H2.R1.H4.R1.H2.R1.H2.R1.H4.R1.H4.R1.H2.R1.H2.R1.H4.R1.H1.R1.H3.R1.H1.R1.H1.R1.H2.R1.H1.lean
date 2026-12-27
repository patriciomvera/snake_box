import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s13508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 127553416003606) (lf 57349) (lf 57349)) (lf 100617327796375) (lf 9298240007368015970476) (lf 16912449552)) (node (node (lf 13624270987) (lf 9003056044246666379320) (lf 13624270987) (lf 13624270987)) (lf 17114325175) (lf 69827109511223) (lf 983124)) (node (lf 1400995) (lf 62127843418129) (lf 3178789) (lf 138005085290612)) (node (lf 8707709976289488486540) (lf 16443547813) (lf 3408249) (lf 6789140486433576091660))) (node (node (node (lf 7158066364012550996100) (lf 8707691955289546227748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4362543157) (lf 16175194287) (lf 13690830888)) (node (lf 1215997189231337478) (lf 1613893) (lf 1693419988264484920) (lf 98964099989544)) (node (lf 88859811120682653817520134) (lf 12618104422856248672326) (lf 3350935) (lf 6789032397843495747592)) (node (lf 8781505959783715651750) (lf 16040911015) (lf 3539327) (lf 1044912086343876620))) (node (node (node (lf 11074183301) (lf 828759099599945766) (lf 11074183301) (lf 11074183301)) (lf 417835) (lf 132507192074417) (lf 131953073193006)) (node (lf 14161436819) (lf 1908933) (lf 14093884496544902529086) (lf 819754096281436212)) (node (lf 57728185999397) (lf 876645) (lf 3293511) (lf 6789140484234552836104)) (node (lf 16308936883) (lf 15906726091) (lf 983107) (lf 96766553358350))) (node (node (node (lf 13355786375) (lf 13288996934) (lf 13355786375) (lf 13355786375)) (lf 8389107765) (lf 64329148440629) (lf 139650191573046)) (node (lf 1543675913) (lf 100344827939109294114947084) (lf 3547567) (lf 1130538755527983112)) (node (lf 11068532865973856059404) (lf 8929278100447367282850) (lf 3195235) (lf 9002839845076273135624)) (node (lf 9002857885867424759972) (lf 132507057873069) (lf 13086933076) (lf 90170020102166)))) (node (node (node (node (lf 1138821) (lf 135249997512726) (lf 1138821) (lf 1138821)) (lf 7010591510958326464662) (lf 69826572574827) (lf 98961684070416)) (node (node (lf 42332338626571) (lf 130854232637496) (lf 42332338626571) (lf 42332338626571)) (lf 1441187619047702584) (lf 140204310421687) (lf 983126)) (node (lf 88255274378863047984037892) (lf 184725470322704) (lf 3162407) (lf 16845832248)) (node (lf 61026049777679) (lf 7047274567) (lf 3187075) (lf 8781388846397831544844))) (node (node (node (lf 4630585349) (lf 8560172045895129923620) (lf 4630585349) (lf 4630585349)) (lf 66524816023593) (lf 16040911023) (lf 983080)) (node (lf 9346855575561) (lf 11953940565910645915652) (lf 2072827) (lf 100063611633704)) (node (lf 819750800901554310) (lf 761931) (lf 3473729) (lf 76974940848136)) (node (lf 8781505959233624260750) (lf 1908841) (lf 11678277678) (lf 6051207674188580175886))) (node (node (node (lf 1006706695) (lf 101166210285606) (lf 1006706695) (lf 1006706695)) (lf 2056381) (lf 132507124990128) (lf 12080283700)) (node (lf 12147925139) (lf 1663051) (lf 140204511772910) (lf 1130480481410842632)) (node (lf 1400875) (lf 1925349) (lf 3211601) (lf 7305658325498614562824)) (node (lf 1482805) (lf 1941613) (lf 16913031292) (lf 9530114062))) (node (node (node (lf 11208417415) (lf 15973351534) (lf 11208417415) (lf 11208417415)) (lf 16980091061) (lf 68727329169461) (lf 16107044928)) (node (lf 153935386165268) (lf 130305886822541) (lf 3326217) (lf 1130533258372415502)) (node (lf 95119232770189) (lf 7047258181) (lf 3211625) (lf 107761266884616)) (node (lf 9002857885867424645268) (lf 132507057823949) (lf 138551552344150) (lf 11812388886)))) (node (node (node (node (lf 1204359) (lf 91270471270436) (lf 1204359) (lf 1204359)) (lf 1515577) (lf 140203907735787) (lf 1144014369366392848)) (node (node (lf 13758472331) (lf 13153992772) (lf 13758472331) (lf 13758472331)) (lf 175926223011896) (lf 139654554599606) (lf 138554572243056)) (node (lf 125906229502117) (lf 64327135043605) (lf 3457321) (lf 2056272)) (node (lf 105015240155303) (lf 7986798663) (lf 3416479) (lf 11812306956))) (node (node (node (lf 4630814725) (lf 8560181053094384680996) (lf 4630814725) (lf 4630814725)) (lf 12416630964) (lf 62129856946281) (lf 11543412780)) (node (lf 1224988445433233416) (lf 1026932878448541828) (lf 2072701) (lf 1144026463994478632)) (node (lf 8486322024707295297670) (lf 2056403) (lf 3178821) (lf 792714907404632072)) (node (lf 131953275027628) (lf 13282196226605860044900) (lf 548928) (lf 6789140487533087719438))) (node (node (node (lf 2617368583) (lf 135251071254566) (lf 2617368583) (lf 2617368583)) (lf 1466539) (lf 16577896691) (lf 138550545711156)) (node (lf 5838659603) (lf 1925323) (lf 3162371) (lf 138000521560072)) (node (lf 11745468587) (lf 1925351) (lf 3391829) (lf 882802293115224072)) (node (lf 101716973740197) (lf 62129722662989) (lf 95668450738216) (lf 8560027921910960783380))) (node (node (node (lf 1140924423) (lf 107764488110136) (lf 1140924423) (lf 1140924423)) (lf 1564735) (lf 138554908754148) (lf 13690896460)) (node (lf 1220749) (lf 129756131000460) (lf 3244303) (lf 138000521805862)) (node (lf 103915728511117) (lf 6778560549) (lf 3244397) (lf 129751499767816)) (node (lf 93696104703966975552176150) (lf 132507057627309) (lf 12080021520) (lf 8707691947592964833302)))) (node (node (node (node (lf 1335435) (lf 11812503588) (lf 1335435) (lf 1335435)) (lf 4362543159) (lf 16175194343) (lf 138546787581968)) (node (node (lf 918828891447050372) (lf 127556637229126) (lf 918828891447050372) (lf 918828891447050372)) (lf 1614019) (lf 66528440393833) (lf 139654889193596)) (node (lf 1026919682161262724) (lf 12544308434414017740820) (lf 3391797) (lf 1130537662727225452)) (node (lf 131404458762415) (lf 15638257863) (lf 3359103) (lf 101164465455116))) (node (node (node (lf 13221568645) (lf 11006509092) (lf 13221568645) (lf 13221568645)) (lf 499763) (lf 1657386792662171728) (lf 100067235512366)) (node (lf 10134659219) (lf 1630343) (lf 139105000128748) (lf 139646433148968)) (node (lf 31338833174537) (lf 8389369941) (lf 3342661) (lf 6789077433839769534472)) (node (lf 3557187603) (lf 16175145189) (lf 1335382) (lf 8781388847497343172622))) (node (node (node (lf 4765048839) (lf 1098979475960266808) (lf 4765048839) (lf 4765048839)) (lf 4362575925) (lf 16577880243) (lf 12214517814)) (node (lf 10134634630) (lf 44535388872717) (lf 3350935) (lf 1130531058946473992)) (node (lf 8633859947400709554314) (lf 1990891) (lf 3539287) (lf 1098975075229401096)) (node (lf 134702591025317) (lf 110016824881924623630630988) (lf 100066497855542) (lf 9932767252))) (node (node (node (lf 1006739467) (lf 1071957873766563896) (lf 1006739467) (lf 1006739467)) (lf 4228309039) (lf 138554908639412) (lf 138552156323916)) (node (lf 303139) (lf 15973564614) (lf 3162391) (lf 138001864065092)) (node (lf 130304812884109) (lf 16443613413) (lf 3482023) (lf 6789041407241773760524)) (node (lf 105015777091751) (lf 139104127393965) (lf 688144) (lf 101165136543766))))) (node (node (node (node (node (lf 286725) (lf 129752439291926) (lf 286725) (lf 286725)) (lf 135801968418983) (lf 9298226494919463764140) (lf 17046683664)) (node (node (lf 909820592747806859) (lf 127555697705016) (lf 909820592747806859) (lf 909820592747806859)) (lf 17114325167) (lf 66528440148023) (lf 16912449620)) (node (lf 1466531) (lf 184725470322764) (lf 3195173) (lf 138005219508342)) (node (lf 8707709974640019669132) (lf 15369543845) (lf 3424633) (lf 7305649320498383061004))) (node (node (node (lf 872488965) (lf 9002839860469435924516) (lf 872488965) (lf 872488965)) (lf 3825639465) (lf 17114718443) (lf 688168)) (node (lf 11745222795) (lf 46734412128261) (lf 1693419988130267192) (lf 1135006070465789992)) (node (lf 88859811120685952352403462) (lf 12618104419007622332438) (lf 3375425) (lf 7231754255613330292744)) (node (lf 8781442908838841073806) (lf 16577781959) (lf 1335312) (lf 9395896332))) (node (node (node (lf 13221666949) (lf 1044931881714122790) (lf 13221666949) (lf 13221666949)) (lf 1564861) (lf 132507057856689) (lf 11677925422)) (node (lf 945853788350218387) (lf 1613961) (lf 14093884496544902398014) (lf 98964100087860)) (node (lf 57727112224777) (lf 942187) (lf 3342663) (lf 90169080578056)) (node (lf 12282388627) (lf 15906726059) (lf 16912449571) (lf 11812323342))) (node (node (node (lf 10134610055) (lf 1441872) (lf 10134610055) (lf 10134610055)) (lf 8389107757) (lf 68727597867093) (lf 13690830912)) (node (lf 3825393685) (lf 100344827939109294114897932) (lf 3178761) (lf 16845438984)) (node (lf 11068532865973856010252) (lf 1876069) (lf 3228003) (lf 101164197019656)) (node (lf 9002857885867424759956) (lf 139104127639757) (lf 13087211604) (lf 7305658333195195957270)))) (node (node (node (node (lf 1204357) (lf 792724804888477732) (lf 1204357) (lf 1204357)) (lf 9076626847213796245654) (lf 69826572574823) (lf 98964099989520)) (node (node (lf 42334217707533) (lf 134152767569976) (lf 42334217707533) (lf 42334217707533)) (lf 1441187619047702584) (lf 140204310323383) (lf 16912449622)) (node (lf 88255274414891845003001860) (lf 5839167571) (lf 3211559) (lf 1130533261996294212)) (node (lf 11142328850567594852366) (lf 7047274535) (lf 3219847) (lf 90169349013516))) (node (node (node (lf 2483134469) (lf 8707745998485074772004) (lf 2483134469) (lf 2483134469)) (lf 8120705081) (lf 17114718383) (lf 16912449576)) (node (lf 44531361898509) (lf 15369609413) (lf 2089211) (lf 1144014369366392872)) (node (lf 1035927981531652258) (lf 778323) (lf 3506497) (lf 792711608869699592)) (node (lf 132503030849709) (lf 66528037642343) (lf 12215148598) (lf 6789077437138304417806))) (node (node (node (lf 1543577607) (lf 108862791794726) (lf 1543577607) (lf 1543577607)) (lf 1564851) (lf 132507124957360) (lf 12080300084)) (node (lf 12147925125) (lf 1679563) (lf 1148555360443678910) (lf 1130481580922486792)) (node (lf 3154485291) (lf 1990885) (lf 3244369) (lf 8560036922513145774088)) (node (lf 64324987297813) (lf 62129722712109) (lf 17046986878) (lf 82473304375316))) (node (node (node (lf 13355901063) (lf 882806687403638840) (lf 13355901063) (lf 13355901063)) (lf 1548461) (lf 112434676557187077582389300) (lf 983104)) (node (lf 153935386165256) (lf 129756131049668) (lf 3440907) (lf 1130533258775068692)) (node (lf 130303739125901) (lf 7047258149) (lf 3309929) (lf 1062924286098538504)) (node (lf 1499191) (lf 132507057823917) (lf 1144052856904466556) (lf 7231952421693516349462)))) (node (node (node (node (lf 1335431) (lf 828759099465728036) (lf 1335431) (lf 1335431)) (lf 35737953558581) (lf 16175194347) (lf 8053587984)) (node (node (lf 11610988677) (lf 8707908145663846449220) (lf 11610988677) (lf 11610988677)) (lf 565315) (lf 135805928259766) (lf 139654083887216)) (node (lf 810742502000967812) (lf 12544308438262509879364) (lf 3391789) (lf 1130533264412213352)) (node (lf 97318524477583) (lf 6912794663) (lf 3441021) (lf 7231952416195958210572))) (node (node (node (lf 9463472261) (lf 8707755005684329529380) (lf 9463472261) (lf 9463472261)) (lf 1515702) (lf 62129856946257) (lf 11543429164)) (node (lf 1225023080250834952) (lf 1630279) (lf 14020088513050675347548) (lf 8053751848)) (node (lf 31338833174565) (lf 2056395) (lf 3195205) (lf 81372987424776)) (node (lf 16107577518) (lf 13282160193960349040680) (lf 13691543628) (lf 7231862345302922264590))) (node (node (node (lf 4764852231) (lf 101166881570872) (lf 4764852231) (lf 4764852231)) (lf 2056371) (lf 16443662547) (lf 139650057355316)) (node (lf 5838921751) (lf 1663115) (lf 3187075) (lf 1130504670667014152)) (node (lf 15772000427) (lf 1990887) (lf 3424597) (lf 891809492369981448)) (node (lf 134702591025331) (lf 68727060930637) (lf 112155286634531) (lf 11812372500))) (node (node (node (lf 2751602697) (lf 108863999754296) (lf 2751602697) (lf 2751602697)) (lf 4362592311) (lf 138554908754100) (lf 13690912844)) (node (lf 1548437) (lf 13624729743) (lf 3440913) (lf 1130533259983028262)) (node (lf 130304007577741) (lf 15906709733) (lf 3244399) (lf 130851011411976)) (node (lf 93696104730989123407757334) (lf 139104127590605) (lf 12214255632) (lf 8781478923887937257494)))) (node (node (node (node (lf 1597579) (lf 7231952429390097743908) (lf 1597579) (lf 1597579)) (lf 66524816023607) (lf 132507192058031) (lf 139646433427472)) (node (node (lf 1171471) (lf 1062977062656868432) (lf 1171471) (lf 1171471)) (lf 1630403) (lf 66528440295481) (lf 918828887084204072)) (node (lf 30239724216359) (lf 12544308438262509764628) (lf 3424565) (lf 16846323828)) (node (lf 131403519221903) (lf 15638257831) (lf 3383707) (lf 8560172032700990390284))) (node (node (node (lf 10000375941) (lf 8707908128071660404772) (lf 10000375941) (lf 10000375941)) (lf 499755) (lf 1657386792527921232) (lf 11677466670)) (node (lf 12013707411) (lf 1630405) (lf 139105000128700) (lf 138546787581992)) (node (lf 57728185999399) (lf 8389369933) (lf 3162439) (lf 7305586267904576503816)) (node (lf 7717953587) (lf 131957033582820) (lf 704579) (lf 9076536752677232869390))) (node (node (node (lf 9597689991) (lf 1107986675215024184) (lf 9597689991) (lf 9597689991)) (lf 4362575917) (lf 2007157) (lf 131953610063926)) (node (lf 12215050386) (lf 59928820162573) (lf 3449251) (lf 1130533257969762312)) (node (lf 1417261) (lf 1925283) (lf 3318163) (lf 1107982274484158472)) (node (lf 134702591025301) (lf 110016382146554406048989228) (lf 112161125400640) (lf 129752305074196))) (node (node (node (lf 80396297311661228071944203) (lf 12348686392) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8523341879) (lf 2023543) (lf 139651667968076)) (node (lf 319523) (lf 13557612686) (lf 3408153) (lf 138004279984232)) (node (lf 6936768500368374268044) (lf 15906676933) (lf 3195253) (lf 78074720927756)) (node (lf 135802505339063) (lf 9298240007368016167116) (lf 704528) (lf 107762206408726))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 130851950936086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 135802505322663) (lf 9298240007367613317292) (lf 4295294992)) (node (node (lf 1155085) (lf 8781713129760258621496) (lf 1155085) (lf 1155085)) (lf 139650796011694) (lf 69826975260759) (lf 17046683732)) (node (lf 1351717) (lf 184723389906960) (lf 3309861) (lf 2056368)) (node (lf 8707709976289488437388) (lf 7449944167) (lf 3449251) (lf 8560027917512914272268))) (node (node (node (lf 1409359877) (lf 101166076067876) (lf 1409359877) (lf 1409359877)) (lf 8120639541) (lf 16040943791) (lf 704552)) (node (lf 11745222791) (lf 11953940565911115702338) (lf 1024123) (lf 100059853537320)) (node (lf 100617059360903) (lf 778333) (lf 3408193) (lf 630578719991365640)) (node (lf 8781505959783715651726) (lf 16577781927) (lf 1335336) (lf 8707908114877520871436))) (node (node (node (lf 13221798021) (lf 11812519974) (lf 13221798021) (lf 13221798021)) (lf 1548467) (lf 132507124990184) (lf 12080119860)) (node (lf 1220629) (lf 1908873) (lf 14093884496544365527102) (lf 98964100268084)) (node (lf 57728185999369) (lf 106994141370981130044981282) (lf 3391821) (lf 792724803009429512)) (node (lf 16308953267) (lf 16040943787) (lf 16912769148) (lf 828740402130911246))) (node (node (node (lf 11208351879) (lf 15570698344) (lf 11208351879) (lf 11208351879)) (lf 12685058221) (lf 68727597867061) (lf 688192)) (node (lf 3825393673) (lf 112713566560397) (lf 3211529) (lf 138000521592844)) (node (lf 97318390292621) (lf 7315726437) (lf 3342691) (lf 882780299124572168)) (node (lf 9002839869819446395028) (lf 139104127639725) (lf 139651063988308) (lf 91269531746326)))) (node (node (node (node (lf 1335429) (lf 6789149506826970382372) (lf 1335429) (lf 1335429)) (lf 9076653869361651826838) (lf 69826572574767) (lf 1135006070465789968)) (node (node (lf 9887797105876965343236) (lf 108864805060676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 175926223028284) (lf 139654554599654) (lf 17046683734)) (node (lf 88255274414894044026257412) (lf 16309182611) (lf 3309863) (lf 16845930564)) (node (lf 97318524510375) (lf 7449927751) (lf 3375485) (lf 828759097855115276))) (node (node (node (lf 4630618117) (lf 8781532974780047196196) (lf 4630618117) (lf 4630618117)) (lf 8120639529) (lf 9372026984762366017710) (lf 17046683688)) (node (lf 44531361898505) (lf 13758931077) (lf 2056435) (lf 8053588008)) (node (lf 1035923583015338118) (lf 778315) (lf 3522881) (lf 6789041405042750504968)) (node (lf 11879694508) (lf 66528037642341) (lf 12214362166) (lf 82472901722126))) (node (node (node (lf 2617319431) (lf 11140726822) (lf 2617319431) (lf 2617319431)) (lf 1564843) (lf 132506990739632) (lf 131953475846196)) (node (lf 98966046916740) (lf 15772262603) (lf 140204511772862) (lf 1130484879457419272)) (node (lf 3020251147) (lf 1876163) (lf 3293521) (lf 91268592222216)) (node (lf 93091568025198314593337364) (lf 68726792478797) (lf 17046683715) (lf 6789140490831622602772))) (node (node (node (lf 13356032135) (lf 8707746009480191049784) (lf 13356032135) (lf 13356032135)) (lf 16980091053) (lf 139104664576181) (lf 16912449600)) (node (lf 153935386148872) (lf 112713499443340) (lf 3195149) (lf 16845553686)) (node (lf 97318390243469) (lf 7315693637) (lf 3342697) (lf 9127460872)) (node (lf 31339772698647) (lf 139104396091597) (lf 327696) (lf 7305739397988488773654)))) (node (node (node (node (lf 1597575) (lf 891809494249029668) (lf 1597575) (lf 1597575)) (lf 3825655861) (lf 132507192090799) (lf 8053751824)) (node (node (lf 13758472325) (lf 134153572876356) (lf 13758472325) (lf 13758472325)) (lf 581699) (lf 139654554501302) (lf 16912449656)) (node (lf 1026919682631049378) (lf 12544200348022960848916) (lf 3457325) (lf 16846225512)) (node (lf 131403519221927) (lf 16040927463) (lf 3473789) (lf 828739302619283468))) (node (node (node (lf 10000343173) (lf 8781541981979301953572) (lf 10000343173) (lf 10000343173)) (lf 1515700) (lf 62129856913489) (lf 131952938975276)) (node (lf 1204243) (lf 1468229558381068294) (lf 14020088513050675216444) (lf 138546787287080)) (node (lf 22542605918217) (lf 16778936522) (lf 3227973) (lf 6124994647185017716744)) (node (lf 16107577516) (lf 13282196222757368004648) (lf 13691805772) (lf 7305649321597894688782))) (node (node (node (lf 2617434119) (lf 1044936280431722552) (lf 2617434119) (lf 2617434119)) (lf 2056363) (lf 16443662515) (lf 12214337590)) (node (lf 10256777044238822162438) (lf 1679437) (lf 3195139) (lf 1130511267736879112)) (node (lf 11745452171) (lf 1892547) (lf 3490133) (lf 96766150705160)) (node (lf 103916265447589) (lf 62129722466349) (lf 819749701120606252) (lf 101165002326036))) (node (node (node (lf 9740061023700435124228) (lf 1044936275599687736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4362592303) (lf 134706416615604) (lf 131955086458956)) (node (lf 1548429) (lf 16040681615) (lf 3457297) (lf 16845684774)) (node (lf 103915460010125) (lf 16443580645) (lf 3375473) (lf 6051171644292049518604)) (node (lf 101717107957927) (lf 139104127590573) (lf 524304) (lf 9002839852772854530070)))) (node (node (node (node (lf 1335443) (lf 7305739405685070168100) (lf 1335443) (lf 1335443)) (lf 3825655849) (lf 17114734831) (lf 11677319208)) (node (node (lf 25839664226315) (lf 135255500439656) (lf 25839664226315) (lf 25839664226315)) (lf 1663171) (lf 66528306077753) (lf 98960341893160)) (node (lf 88859811120685952419553314) (lf 52232641372183) (lf 3424567) (lf 16846340214)) (node (lf 131403384938639) (lf 16577847527) (lf 3441023) (lf 8707754992490189996044))) (node (node (node (lf 11074117765) (lf 127554355527716) (lf 11074117765) (lf 11074117765)) (lf 516147) (lf 132507192107241) (lf 11677630510)) (node (lf 14161191059) (lf 1908935) (lf 139105000063164) (lf 139646433427496)) (node (lf 57727112241161) (lf 8523604055) (lf 3211591) (lf 82472499068936)) (node (lf 12282405043) (lf 7449976939) (lf 16107462768) (lf 90169483231246))) (node (node (node (lf 10134560903) (lf 12349472824) (lf 10134560903) (lf 10134560903)) (lf 8389140541) (lf 68727597867123) (lf 12214796342)) (node (lf 100065692762246) (lf 59928551661581) (lf 3482023) (lf 1130534357481406472)) (node (lf 59926403915789) (lf 1990851) (lf 3514795) (lf 11812274184)) (node (lf 134702322458773) (lf 139104396091627) (lf 131952334995520) (lf 7305649325995941199894))) (node (node (node (lf 9597722763) (lf 8707908139066776682552) (lf 9597722763) (lf 9597722763)) (lf 8523341871) (lf 69827109511283) (lf 704596)) (node (lf 1351843) (lf 15973564558) (lf 3424537) (lf 138004548419692)) (node (lf 8707709976289488486564) (lf 15906676901) (lf 3252619) (lf 6789077436038792790028)) (node (lf 101717107859607) (lf 9298240007368016167084) (lf 16107044880) (lf 108861718052886))))) (node (node (node (node (node (lf 1106053) (lf 134150485868566) (lf 1106053) (lf 1106053)) (lf 135801968320663) (lf 1957999) (lf 8053391376)) (node (node (lf 24740152582155) (lf 129754720993336) (lf 24740152582155) (lf 24740152582155)) (lf 1441187619047702584) (lf 69826975031351) (lf 16107044950)) (node (lf 88255274414894044227608610) (lf 1513271052884082704) (lf 3326245) (lf 1130533261190987832)) (node (lf 1433647) (lf 7986815079) (lf 3539321) (lf 8707601870102859120652))) (node (node (node (lf 2483101701) (lf 7305793448880598712356) (lf 2483101701) (lf 2483101701)) (lf 4362543145) (lf 17114718439) (lf 16107044904)) (node (lf 95667109314694) (lf 11953940561512599404548) (lf 1040507) (lf 100061329932328)) (node (lf 127005875364007) (lf 761939) (lf 3440961) (lf 8707493781512778776584)) (node (lf 8781505959783715618958) (lf 15503777959) (lf 11544059948) (lf 135249326424076))) (node (node (node (lf 1105927) (lf 9002839861568947552294) (lf 1105927) (lf 1105927)) (lf 1548459) (lf 1085498367919587504) (lf 112162266251316)) (node (lf 5704687637) (lf 127556637982856) (lf 140204310388927) (lf 100063611715638)) (node (lf 10920940896786378424328) (lf 1892581) (lf 3178833) (lf 6789149491433807593480)) (node (lf 8929043885775664726162) (lf 9224444023324234301610) (lf 16912449603) (lf 101164599672846))) (node (node (node (lf 13355835527) (lf 15839133804) (lf 13355835527) (lf 13355835527)) (lf 1548469) (lf 66528305913909) (lf 704576)) (node (lf 3825377289) (lf 130305886871693) (lf 3293449) (lf 1130533258238197772)) (node (lf 130304007577771) (lf 7852597349) (lf 3178857) (lf 8707745983091911983112)) (node (lf 9002857884217955877012) (lf 139104396091621) (lf 13087211606) (lf 828759098526203926)))) (node (node (node (node (lf 1138823) (lf 7305658340891777351716) (lf 1138823) (lf 1138823)) (lf 9076653868811560468630) (lf 13503521126143666995246) (lf 100063611633680)) (node (node (lf 11610988683) (lf 1044942872669454404) (lf 11610988683) (lf 11610988683)) (lf 175926223028280) (lf 1144050111280365750) (lf 16107110512)) (node (lf 99517413499013) (lf 133055068520594) (lf 3326247) (lf 16845946950)) (node (lf 97318524510351) (lf 7449927719) (lf 3391869) (lf 96766419140620))) (node (node (node (lf 4630683653) (lf 107763145932836) (lf 4630683653) (lf 4630683653)) (lf 12416630964) (lf 1974385) (lf 112161729380396)) (node (lf 44531361882121) (lf 15369543813) (lf 2056427) (lf 1080976068271767592)) (node (lf 1035927981061849222) (lf 1728715) (lf 3547567) (lf 78074452492296)) (node (lf 131953275027628) (lf 66528037642281) (lf 1335360) (lf 792723703900438542))) (node (node (node (lf 4764803079) (lf 127554489745446) (lf 4764803079) (lf 4764803079)) (lf 2056383) (lf 1990771) (lf 12080578612)) (node (lf 1237015) (lf 13758980235) (lf 140204511707326) (lf 1130494775062216712)) (node (lf 7181017131) (lf 1876131) (lf 3375445) (lf 828759097586679816)) (node (lf 93091568025198314593222676) (lf 68726792478765) (lf 94560953106467) (lf 7305649324896429572116))) (node (node (node (lf 1122313) (lf 9002893914660080746552) (lf 1122313) (lf 1122313)) (lf 2072765) (lf 139104664461493) (lf 17046683712)) (node (lf 221195) (lf 129756131049612) (lf 3162383) (lf 16845668388)) (node (lf 130304007577765) (lf 7852564549) (lf 3195245) (lf 127552476479496)) (node (lf 93696104730989123407855638) (lf 139104396091565) (lf 11543085072) (lf 828744800177422358)))) (node (node (node (node (lf 1204363) (lf 1044931881579905060) (lf 1204363) (lf 1204363)) (lf 35737953558569) (lf 140203907735783) (lf 138546787287056)) (node (node (lf 13758734477) (lf 13288210502) (lf 13758734477) (lf 13758734477)) (lf 680003) (lf 1144050111280365750) (lf 17046683768)) (node (lf 1026915284114751620) (lf 12544308438262509879316) (lf 3359023) (lf 1130534364192292972)) (node (lf 105015240155279) (lf 16577798375) (lf 3539325) (lf 8707691942095406694412))) (node (node (node (lf 11074084997) (lf 108862657576996) (lf 11074084997) (lf 11074084997)) (lf 516157) (lf 62129722695761) (lf 11543707692)) (node (lf 1543675923) (lf 1892551) (lf 14020088513050138345532) (lf 8053768232)) (node (lf 57727112241189) (lf 6241820749) (lf 3293509) (lf 792716006916276232)) (node (lf 3691421747) (lf 16175145191) (lf 688195) (lf 8560027918612425900046))) (node (node (node (lf 4764917767) (lf 1062950678941237304) (lf 4764917767) (lf 4764917767)) (lf 1126004373065187498) (lf 16577880275) (lf 12214501430)) (node (lf 100065692762246) (lf 59928820162629) (lf 3219847) (lf 1130512367248523272)) (node (lf 15772016811) (lf 1892515) (lf 3490135) (lf 1044931879700856840)) (node (lf 101716973625493) (lf 68726792233005) (lf 918834390481076278) (lf 107762072190996))) (node (node (node (lf 9195012228) (lf 1062950674377605176) (lf 9195012228) (lf 9195012228)) (lf 8523358271) (lf 1135041812513980596) (lf 13691191372)) (node (lf 12617678988) (lf 16040648847) (lf 3490065) (lf 138001058758712)) (node (lf 130303739076749) (lf 15638241445) (lf 3457393) (lf 792711609138135052)) (node (lf 135802102669491) (lf 130307497500845) (lf 13690830864) (lf 9076626829067826954262)))) (node (node (node (node (lf 1597587) (lf 8560118002699601379364) (lf 1597587) (lf 1597587)) (lf 8120639543) (lf 140203907735727) (lf 524328)) (node (node (lf 1215980696489771014) (lf 135255768875116) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1728707) (lf 1693419988264583224) (lf 98961684070440)) (node (lf 88859811084653856798556166) (lf 65426780905495) (lf 3522871) (lf 792710509358055432)) (node (lf 7010555477762724118670) (lf 16040911047) (lf 3506559) (lf 108861046964236))) (node (node (node (lf 13221601413) (lf 129753378816036) (lf 13221601413) (lf 13221601413)) (lf 516139) (lf 132507192107185) (lf 11677646894)) (node (lf 14161207443) (lf 1630345) (lf 1139548161054703804) (lf 819754092523339828)) (node (lf 31338833158153) (lf 843877) (lf 3227975) (lf 6125057697579801018376)) (node (lf 12148170899) (lf 16040960235) (lf 1335416) (lf 828759097989333006))) (node (node (node (lf 11208302727) (lf 13154779204) (lf 11208302727) (lf 11208302727)) (lf 4094074925) (lf 68727329415253) (lf 138550679928886)) (node (lf 12215050374) (lf 100344827885064449117683724) (lf 3514795) (lf 1130537656016338952)) (node (lf 11068532857727317475340) (lf 1990819) (lf 3162467) (lf 828737103596027912)) (node (lf 6936804533563976614036) (lf 132507057873101) (lf 138549404860480) (lf 8560027923010472411158))) (node (node (node (lf 11476770955) (lf 8781695115361749106744) (lf 11476770955) (lf 11476770955)) (lf 12819292335) (lf 69827109511255) (lf 16107044948)) (node (lf 1368227) (lf 15973531790) (lf 3473689) (lf 138004682637422)) (node (lf 8707655931444491223180) (lf 16443547845) (lf 3375481) (lf 82472767504396)) (node (lf 135802102669479) (lf 8855504637150434525356) (lf 983056) (lf 10066984982))))))
set_option maxRecDepth 524288 in
private def p13508 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa9c01788e2813f20440ac88cf0ace14fc2b988b911b2027c0508369076210bc0da8173107d02864158173036a06b4217843f030e0ec44168341081d027e055878a811b027c41e407980f200b416c808c813f20dc0ac88cf0ace14fc27888b900a6236404f80a1030e06240d981af085e0da41d8409f813e028403c818703121e1c3c4843f036523c60f58232830b01440c240b5816a1e0a0d7c82b105a05cc21f81ae90670b5416b80df02e620ca30bc29300a203ec30b48eb80ba01da471c0f10fa123661b284370761061603c81850af102d614980790af200b405a8530904305cc41040b5800a02d406c45918b2201da413c2c3104d1e0615a843511c5150622b830e8a1b14342a08159106d185e03c802d0c2d14ee40f87810a76206a24ec367093a0ed22bcc02d0af1232e1b782a891730e2c1c988308abb157440946178c2e15e229dc02d0af20e2429d487980be156a40bc4eb0a69202e16c82a6867f0cfc1534617800a14c20c2c185013d164600580d88b1722e41b483b28b1305642bec8eb0c2d15e616c84d68ac70cbc17d455d902e04ec405455b832a15561d0812c8a9722ac486426384c621e2297c04511b1130602d8076840b0dcc10244a581f2232a171c4a505c5041e07c8106821b03e4086410b81f2042a152c2930549048e07d8122823f03ec08f411d81f60472253c4a70981130e25384c2896b129425a44b7894a12da262c4a70989147e297851e8a8b15742aa45418ab61502288c5790a2113d62bc84f489db16442a244eb8afa152a268c58b09d900162c48004868b158c1a2407b89d601ea002c4d10009237e02e89028c2f016447844cf8956237a0acc0590c2d04060808158899312ac26444cd89561332158c4ab099d04b607f812c825703fc095411981fa046208ac0fd0229045e07e8116825303fc094429985320ac21e3c4af078d12ee25484ba897312a425c41c78206071a187c29f061d044e07e8112897f12a425f420780d2081a277c06511f904c60368130830b13bc298417f82fe091c0c2417982f2095a454c05f00ed148613f88a88a1f1484287490182762402489c1f504ad230616582ee91430efc450420781fe081c46048e391c60eca488c0ff03fe0e94095490f85960be2097c0ff025e04b40fa818c91eb03fc47a45518b221542486c329066a02fc18742a985260aa2090c0fb0241240607d838b1201242e1c482b49213028c01048e58712239247ac3a511e915b60b5825689d313a42b683b28acb143c1a285210ac915be2c5856e920f0b2c19a44ef8b1213ba2b9c57d0ae52416228848c867f0cfc15a455781fe155a47cc03500ed14ce299858b00b223e2481c03300ed13e62c484f8920307b409048ff85960bf20fdc3bd07b507de0fb81fb02e123f60c988c691d723ac2a0440f871a103a22ac45504ad081622183ba8407080c10282568ac3162c2b0834491f703fc09748f98a7a185a47bc3bf07fd23d60ff812e91e70a4c01482a891ab235429948f181f60e4c090417182e2059412b48ef917614f2476c1db019923ae2ad850c8a7714ec29848e986b210b2473c3b511cb0ad4471c8cf0acd139e1ac8470841b156c273420b8416092c10648e1806612520e0c47103821002278c57d09e1035e005800701ad07a600380d883cb07a412281e48aaf01b42ab48df883a1322215c2830855037e0198077001e026206dc0df0022036a23cc0fd007a044a239c22d044e1b0a202c2cb05f5100623c834b08e50d262028349080121e6252833b01160b8c1eb81610b2a14562bc851481030bfc17c8081014d21d61a38349085910c643a8879086221da2b6c5210ad914ee2c4853b0569237605c80cc91b70efc201458580fa029a24ac07d013112462488353092914762c2851c91b30a641c182b08af7162c2bd4599809e166246bc01306c1185e1c982b5852a0ad2306c1bd04ad138e28484e28c13185c30684630c11185e23284670c2d140e03a850311ab162c272454d8ab615322cdc8cf0a8d166614a82b500ea14ec2c484e28a9f16642cd854e86270c4c469c5930aa716142a948d1872a0eea2c1c2750511136e26d8582854f0a4c15348cf8b1214ea084c0f9021112ce25284b2865312b419448cd83a6095a26bc29306d20a9a194c45306690b8e13183d7096d0b7e16f832905c512f625484bb097a11441bc836089ab001426b84d489fb161427e44cb8506132a465c36b0211232614084ca918f03fc1cd812c918b071412b45078b16140a26cc0bb04ad064626c8506831b06440c6825691870b2c17648c1874a04ba0d2c151034910ae255842b099d04c607f83a7026115c62be8570917f114423848bd895212f245dc58b0a65155e1d3812e8a27164428945378aba155a282c5370ab61412265c4ab099522e6299858b0ad122de1df83fc8aeb15d421c451b8a3616142c941a182a206822bac5990b3615d22bbc43909bb13742bb458d914a163245ac1010206095a459c151030122c6254826d07f212fa27bc8a70511137e26f84f6915f0734456c5250a33164428c48ab853a0a7c19a48a9837a05441328256914f163c292455f8a0214262c485088a5b168414484e189c214b2269c4d30abe0d1228bc59b0a2d163e2c8858e914b166c2cc42918b32166c291428f852208dc14748a3859a0baa450c2d105f1) (ReplayFast.packedGroup 6 0x1cc3ae40d781ae23aa48dc09302f52456140891882530e840944131812e2302094c13102520bfa416c743026e1dba139c2731059069e0d3825b0a2624520abc157078d246620e82b0922f0fb445e49158a4a0a32486c103037d21ae16e886a9213025c07b4163814a2422065c0cb02c516162c2800709292406034812c91fb11c40f142478192032c01042178236085c420418584a2091c0c248f783c2078c245c041022d0f1e16883c6837f06fc01044898916122226fc4df0a550b3e16682cf0201061645a818504ad23c601e832e91d3019447d48e780760262471c34b068e124a46fc45706c107460e88256891312241b04263883a11120c0c26b012e060211fc25d05c6098c2cb823f09c20a3246bc8331197165c27088348f770f4c3dd48b9844e0a3a22fc45f0ac120ee0bf818302a206ca20dc41308320d8220ac41508360d82416c219050d15d613e857490370e2c40d449b874e126a3c3c27d0f0d0d9e1b3882c89d3013c15a44d1828613a2077c06301b100ae01584d080f703bc03d459f84f6167a271c03109c5098619c82608a8f00bc2a3420587360812418c37f106105ae022816a8b3f0cf42cf4839867a09dc23f8291106920de12d8286906b08ac147473584ca1cd40f0483384ba185a033c06705f907ce1fc88bc80cf161403382f883e307cc11e81f081bb013406e483180860a62417c0d30cb920b61c38499076920ae45d84d69053016c17d482780620dc4084455f802a235a252c55f094902861bd803f01410aa645d85070552031c0854821807a20823e6c0450f9920861be8177022d207e01b87cd82de1f3240ec55f0211140e281810890370d9409e83b2867f01b419f45158a2a14a240ac359080513a602784e8901f0d4420144d589aa0a9a103c3a700da081a1efc3df07d20d8228ec28b0a3a149a405c3e707ba0d823f1c46d08de0d8211dc353068e11d20b1c09501ed057e0b1823b02bd1f7e13784ba8fbb0c2c18b41c18382077a0d3c25b0f6d068e0d3824d0345107e20f83a585060ac2144c28905230a4426142e1810a0b82095c3a5025504a603281288fa3155c17f47a98f52164a3e7c3af10c9020e16980828f9b0df408b47bd86a623a23ddc33b096d1ee624f859d098504561be8114894f103425347b7829605823dac26f11790b8e19d82e28f63144c28c87b08f6708f40e647b182c209040e647af86f223da3d4c553062d0f861f583e106c11dd619e87748f1709dc2614789860210e2130c26108d212d22a7c30b08fe0c5c2a784c28f0309b414088bd099a0ac41f2878087df09b41f74787881a13123c2c2890f07229c25b451b84c2146c25a43a1874204aa3c0c39d0979161e27085868eeb11fc261474982f60df408c473b875e10ea2bac40d0ae9015e1a5805687df0fbc45e45758aea131228dc51b03991cd6128817c8c2f0ce423184b48b3b136c2ce459f890e130a0f7c0d303dd16461cd812a8a6f14dc2cf405786b20fea02ac0410225012e025805500b2015c39a405580961d2402a873a8097012c026804f0fc5162e01b8116817702ec0e3438386020e0a2a3c31111950276032809c8a6700f408b43838a660a9a103c383008a081a2a1c0410702077408c453f86fe0a62274c389004e0dac274453b85021332274c4e900e9143e1c2878085e70bcc19a450d83ae0462271c371054d13461b8880a893701b4097440f871e0134056818900ea138c08f433f874e04b2197c377022d081e47d812d0232148408b419d870604620b5c383022d03761c5813d023d02760ce855480a3162c2bc4039813a00e415f87b480730274028805f107201dc005803900661ecc3ba87af0ab61ee406e82c50f6d03761c6843506d215e429888bb119e15a415a83b100ae1ea410380dd0f7607f424d87b080ff05ac1e1807e85d300b416c83070a92151c45d88cf067d02861748298813b206404e82b300a2017c2ad82fe813b0afc050840f00a220e440a805f0ab6240c41a8783086a02ac04e418582ae0d820acc32f05f9048e1c4836911cd02d61a883fa80ff01fc08040a1857e0b14418409d8af20b6426a405180a22062046c39506e610f41dd407986e60eea028c7bd058a023402888111072056429e853f11761344275809d058620a403c8785014220ec0b980df05aa0c0c21781b4813b20e40ac85430a1e0e4c029809d046607ac2c48123075e061c0d682c3016a05cc417818505ae20fa0c2c53f09d60c0a05bc173088902d60ac853d09a21644417409d868205642a1850f0a7a22ec02987e112020b0c29d881b013a135c01780f10f99027616a82d71042037a028c8111072023405a8051057e20c2028c40f057e1f74286881d11e201443e780f1030a1e0a028c38b0526014407d80b7005e185c3c1883309ae14c429a8509000a13ac0908123075e0274183450d80a2143448041858156061205ac8df0169164603c878a8ae7018403b44f185ae135a26ac817060d02d605a82bf101d02d6207805d01f6014415f80b51061103e15f8826811b0b140464079815601e21a0c05d0b2107b61ba8397077506be16582ea811b02343de409f8502095a046c2bf10720b0c41b829500a6204407d88b902b2023429e85430156143c04f88290f0a237c3ef80f10fa200bc05b84d5013a048c0f581ed0466207a050c2d706da)) (q (ReplayFast.packedGroup 6 0x1c4417588210806094416c86e484a30bac183403785d60d0c1e6839905d60ba40018029079a0bac255836909ae14c445d85090ad200dc358825112460d9421788de84a30da401b83cd00060acc379838b009a094409081eb09020e8c44f42b386d200dc1e680fd0ade0e0438c836712ba227a01bc3cd00061c441758037028a04f420187070de611dc4ae806d0ab61c6444f8717070e126421a83b0806f0f341cc800301fa1bec37e813d06fa15bc37840038566000c1cc803680070acc00180378dae00dc03b83331051000e1758003057e1b6c20186d086cb0a6c17584af095a03f41be84030dfe0d821a1c70b060f100c37c42e98e26100c37d4003879e000a152c55b00a3064c303400380a20f2414d871105d612bc25680fd0db21b7436a8365086e0e7c14982d706c20e0436f830707b21b2422e88d90ad2159c45d857b09e2151c15280030d9a117c1a183d70d9e1b440b684790392075c23586d302760ba222ec6d907160e1c36786e100da156c47a86f7089a1aba1ecc43706ca15e445d856907620e2c36783d780da156c36843078932257437040518e220ef421983cf0db21b541b2838505ae1b441eb86c900a215e42988535117615c4275856907b2236418386cb08ba1b3c0c9833e88bb1b5414980fb0276134c369845d08ee1b7a183c433060d0f5e20382eb12b2181a1e7c0370ae50f36159870e85d30ba434d85cf079a134a174c3cf07ae174c26942b38e221c3417582b3095e0ccc25684ab01fa203c1748377072a0d843e68941085a0bec0cd86fd05ae16d24a0c4410e091f3625784a9087a0fea174c2b3058e00dc26087cc80a7014c05582e8924712bc2548940901f0acc40747cd85660ccc17d430785b602ac1834403895e12a41be816f08051436029890a817302e4077449780821432175c33305da208417542ef86661f3449182ee873303f41bb8398874712b425583a3092d181601484f08adf12bc256829b0c09117e2b7845f07b1257625684ab07461232479c36911e511de25684a903b211da4adc47f0e390e6625784ad05360e624acc03d02da1252011c023015e01d237fc39f0dfd255e16b836d09a924be1a5830e84a30e2c1da419f84a2067a39ac735027204cc3a1492382da05aa490c16d11e10436018810c852309dc19e82910e951e2e2c6878a8f63109c17c47a984c211a43d4442580ca231a0aac0a302a9055e21281568a9f0cf42a7425f84be1ec2486c267048e24340f3411186ea0442303c33305f918161d38360878f1814115860682a70d840a983c690d7092c12181e0902b005c0058098901f0ccc17c474b84ba1d2a3b2c72b0929139e1bc84e7080515161ba837703c114ae2a2852a8e4b1c943b582dd0ec9203613487e3097d1d061a5881483c7099c48681e303c203f412340a7868e203a004c009000e029a0eac86b10ed070613281c083a307540e8409f895606f404f473f924624843a0813702861cfa3a0c741027a203247ec37f08e1237e1c283b29087237c4208843028a1d1246fc8df0eae04ec3a748df827a04e442a41bf84ce22d40df825687e30fc409844f79066097427b445183c6114449788fc8f5f1f7c3d787b4916f08a442e47a386e622da2cec2810561157e43d8799015e1d8a00dc93f00360d8223bc38108ed02a605487a288b3005c00880a6841f22ac46f83348037157c00d80a68207040c00e801301b2083a0e3c459038d12862ce84a0921309ac4844955827a21124a9c23510b9254611d84ba928f23e401a8946839b0624422414d84b20732043c14d010e05822b2c04102f5047607d85650239253e0b981b0929b096414644b784ba12da4a5c03f0929252606387dc83030fc40c04947802203324a2c009002e03324a1c09301ed07ce13681f292830df41fd493f8032004c053493d88ce1f72262c2770989146e3ae8791015e218a27cc4690672031c28d40d589f203520cac2cb032a0bf21ccc39906c108060cd81b0833f08040cf493b807a04661bb81189273050c42a48e9873623a20cec14311050116022819c801f003c08047c58016004403b403b807a00ec0ef475f8f2a1d7c05487c4924f1e3449387be926f0edc15b82c6926b108447f47d182761d32296c3790805068e3e881a287fb0de41fe44c58a5a13120aac1550105057642b881302ba1e3208bc1df125e045a499c37d07f91e3e212842906c11cae01d803d03c91c7e38f872b015202b43c740cb84ce032a29bc8f9120603da0f7c48303dd0c8629b83209263096c146492f83be0e040f1492d85a2100a47bc1e106fa23da167c2cf04ad24ae1be88b68e9709dc146427d845a01cc076418b84fa10340c547478282210a39fc7470e7e05043a5472d815e1cb2195c32b0aa20c5a030c06105fd24a602d805f033d15de2bb8528924f02a43a7491b8902127a0eec26503ba05dc07b41d3895209943ef81d30f6915b648187d283a7076c0e9856d01ed1f4e3ae8845026a2062087c265021e246a3e0c39b077512ce19c84b28eef0adc17f43c787c20f1c1b047558eba1f4c07087e88e571cac3bb80af0f811bde36886f7028a1bea38fc72b0e3e02ac3aa482d905a1d321edc3bd0ae20f6a492c05b00ee002405349239106248639a813b02721dba39ac8490e9a04fc408411182221cd248fc55109f51e1e19e8786923b) (q (ReplayFast.packedGroup 6 0x9140e1817d03fa00f400c436787c6008210ac21504321b0a1b2c75d0272211208cc0410231040e1e9810286c70de41e08020801b00341f642ad801a0ab2090c00d02410bb600682ec86c300341e74153801a054a1afc00d0799083e006820e848f0034123435d801a0d721adc00d07610d5e00683a282c700340b14355801a0e621a7c00d070d0b8e0068380856700341b3418b801a0d9207fc00d06c503f60068360804300341aa4019801a0082009c455097500362d2801901fe003400980fd0931052e0a5818a85231cd44248825026a1d8a109c133109d06264418849026e2092081c33b07bd006e159882d102204f441e40198b5e084c00d8189003206ac14881030b950a4612e8415051a14942c785b305c6169a081c0190e96148c45281890036108447f81970b720a442cf847b020616aa00cc0190b89084e215801a831306d410985a506ae062400c801b06b60d3c07e839f04fe065c1af85dd0bbe23fc1fd85db07a620fa1afc0fd044e08cc412435786ae0d3c07f800d002603f403b83bb0565084e07f800d0026084c37a85a5026a0e8200dc01b0365062613588b48037168c1af834f06b60d5c00d800d002601dc2d485a500e603fc07e882d0e9a1cbc22081890ee50e8603b86e284cb099404f40198032168a095c3a1025613221dfc44b077e11321fcc47f09421dd21acc35907fd07f60d588b283eb0dd41b984b882eb05d40b48202818707f40fa80c2833f092c0cf4255887a1e8a086c3710219061612681848427000c37741538746054a0cac193032907be10f81ee82230dcc08841d1800607420c2c2550309073613788b107f2025c4848543107506060a88180820703fc08141b78506095a0d3c845026e219200ec213036e053200cc013081e09bc00e83ef003203dc0d3827f127e06b447c871e834f09bc00e891707de006407b85af08f2069c20f893f035a004c47c8488834f0d5c1af848f0b96069c2df85a70b66120404587a6834f11e42eb85d5011608cc3cc401d8b5e103c00e82830b9609fc23c828f0a4622941388476803b16f420d87b5079216bc207828108f224fc3ef827104de0a3c29484dd039a101c21c83010b52007405585b3034e07cc2d3401d801a00743e187c7129e23b407b41cd88f224fc07f84270462076c07b894f039a16a2213c0ff109222243e381890b51106e2d7840f04e216fc11585bd051e148c452841b08f616a425385ca8837103c14280ff084e106c105442786b60d5c216893f0fbe09bc00984270366076c07b890301fe03f40e687d30ba1109e21387de897b05cc3da449d897222f41348474893301dc3e944898466249a23cc22b0432176223bc5bf0eea16e2130c261047a13e2235c49f0b0e0a3a22fc26701ed117607a8256884f0d3c1af84748847204c3a781351081106e009801d01b1105613b85ca84c310541304019801a00641f78917013110562cb84e11299103e254826f1169100e121820887db0e6446443e188ce153a1efc25d0f060a32041c151011e028c04143d989be02ca1ebc26909750bb626682ed05610486213842306a901360138135009a2074090439f833206ca1bfc3030b36242a176c39d117a0efc1ae42ad877e0e7c1aa4095855a0254176401f84ba185c453801e85a30b4421182fc83c700fc050829906fe12fa00ac01503c50f3e00a890c82a700540a943cd802a20320dfc015037d091e00a8246876300543c743a3802a106a0b1c01502c5061600a8184873300542444387802a0f821c0c01508290d9e00a880a86cb00541ef4363802a1f8a1b0c0150f010d7600a84bc86ab00541b04021802a00821a6c17309290146056859880570e4c02c838311ca0142011c02b11aa008a1a1c4ad095223f2183c05f068e04b2177c34709190bae175822504421ab2175c69d04561a820f4c00b03d10ba623183390a9d07363e181cd10d10ace41681350286213a152c14502821d0a0ffc55d054a04cc3a3401583fe12c41a6835d08e2005214ec3390616031c3d441ff853a172200ac01503fd0a96420813710a90a7e16c87a4853b12a4455429b84ba1eea08bc1bd022d09ce1f687b484a303b427e8527051508362c384a2840f09bc07b401f84ba09ca00ac8ab095212ac1aa835d040e123438e801508c617ac23f85e8802b12ac1ae8355091a1c7414d870f003e00542f3831f01b21bb2103c5e3095617941aa835d0bc212344ad41ff853a0a7c38d833483f31634419404986d200a415388d50091044e0fc891280eb0d1c1a883fe80930124056807480db013c013850280a30dac1d94037840e000e001870505de14ba001c3cd00a20cfc03682a5079a0e6437d80fd079a01442b7838106c6155c01b8399000601bc38884370df2181445d85690e02044c37b81ff0e060e1c24c83b082270d9c4ae870280a30f341cc87150e1a000c01b8711086e181445d856910361bd201bc3cd07320a6c001871105d612bc25680fd006e0944385871300520b64373803d00a21c5c1cf836107021c6415986f3071604f402686fd12b205b43748113015a01d4272820d117615ac2a3849d0dd6075c38342b384a20f34028871700da156c37e405184a21bf412883cd05661bcc19f840700a10ace1288711006e1c2c16c86e7079a0e64389800300520bac09e840f0dd2256437e4251806e) (ReplayFast.packedGroup 6 0xef623184670d45035606a8694873309dc3ba434f9066234c0aa4321877a0e620e2c453061d05f6190857f0b02229428c87b30985020e1358083084206ac0a8827f0782068409381c5069e05f21f4c40f00390f76210844a873311cc30d41a1835606820d1c27f0345055619c815485db09ac176435187d20e62006c3510019004e256801286af226c44782dd0f410ab60ac82ad0ac50a963da83dd01fd06760ce83570ec50676152819d10490a9609f82a51079042e013810a88ef11fc355435d913a226418f8800837f21941ae875c81c7032407140e7819606fa072c4ab120d032606480e701ca1f2a071c73d0ec6038c399425184a21ab2239c4830c21115e10f891a877b11fc243860e859f0ccc16741ef877a07ba22ac86512aa1d72032c33f025a019417f442980d60362201c25908520a2a122c245080510e603a807885c313b41708206885b0884457894c86cb096c1b24155861605520fcc27703f21dd21b2c7b70a2a0d921aac3550a7510a645681ce884f08d41f282328837217c3c882d910c5105e438879905b221ea10cc26b036d046e10c851d023500361a384170019105612380f6881f034c32a440d81a6197a1fdc0d30be50fd62338948819b136406643ed81a620bc23f866087cb09fc30643e3843219721efc2770d2d0bae3da807501fd071600181c484470bac11184728237087408d406d86d601b20a6c22b029905d60018174855b1ef415643cd80b6240a1d8c2750c850e0613a864081ff09a407f84ba86cb096c2c1414b8066052a156c875055907160a881c486bf0d9442e435d82862062176c4a905da1ed21abc2a50edd0bb600983ce84271f643ff80e10ed900260048298838b049412b81c5024e0bb20c4c4670d0505164228865026e206209dc189042604ec0a08810827304e40a28763027a2122109c2131079032606487f8816b0d1c05a434588b20024066429790c61f0c056875c8437182410d8614838f071c0dbc4ab02a206da12fc01f0be5060614b818104be1b1a06ac0d50d010a5e0c08296862f087c32a429784560884360425f844a1afa128c21f0d49086e30c84690c1508562fc85f50bfe20cc3004181843e08520a2c1450271055e45f886a82ab118c18b40a98eda02a43e4404d86e201320a5c035040d04760c081cc811f023c1ef40e984d6054413f83c10fbe1ed41fa847481ab11a4231864e8023004400380cc819303843ea401d8262007413980c8805700c41b8802a8193199c00e813107de1f7c3da83e707ba032407485fb0fbe1ed41a283b108b60f2431988370a4a19cc32580d50cf903260f180c881d31ed41ee826f07de107c20e84cf06ba0e5c0d6844a81ab022c063825e819311b407f8357126e1ddc15b88e100b60be410382d3048d00763438667026204741cf81f30d1217ec41a863304b6149c27e85250a32144c11583b105aa19f40a580c90c96053414b80c708ce00740e781b909c60944074853100e20352064c21b0192055c1af40c981920244042821b05960254254833507920fcc1f1815f01fe0084082830d07020d820a5c11d0cce04c40f9839f0d12055441a85230c66145c31f814b0136101447f82b7085a0f8c15d88a282ab0474098839f0d190326065820702aa0324123838182c60e021cfc2cb0fbe1ed419483f307c6008415b87b084370adc214890e823b1a1c098821b0cce17ec33987df08b61ed41e4826f0472061c254830103c61a24115846b10c62244147887b0a5213d426e83cd073e10ec21c83ab080e1ae423e848108120474426819309360bfa10dc6870ce617ec1808667026209bc45e83c904361a2431f840d0aee20d210dc1310cce17ec346868904de0c6c18088bd079212ec22d865904360a3c29484dd0872101c264847b08d50a5e11080c7052d0f7e049801882c3022c1ea816087a3115c05f830e879f0fd41f28020879b01cc39d82dd0165053623380c702990e7e1d683d1087507ee35386b709021ae20f7c1ef03f505160a287d082631a2c333839f026210ac31983b1126214942c7825d0d12185c33e43458456088436241318cce0e7c1a2842b02610f0625688c482630ec412e813105190d16333839f08560d1421585fb0ce610841d8825d051a14a4288826b0356054419d83df079205f4223810507521a24115862500e6051a1a2c673068a0ec613b868c868b097414685250b1e1eec34341ef8ae20d12098c5250b1e04c41e484b7067219f208ec1ef023900160f78004868b07bc1a243a383de15821d0c1ef09a50e7e333839f0d1208ac27b867c873f09d431f4381857210120c0c1ab03010bb61a7838084db09b4176439987721132130c22104c10a5e12c8467052e0a2a190c47f06410c8e22d87de83c709bc0f18207008620c414c837b097107c6076891f0629046e08d81f0852b031c14a4321844a127a14bc52b06310a5623383188527031c128423985060bb20f7c2930b620a5c14a83210b8217342dd85c7045609bc18d82ed0b5a09c4069848306461564270851f050e08e40f743218b8216c413b85bb052e0a5419e847f06421dd2149c5b10b6e0a4c2e0432784de0bb2189c22b09ed0a4e149829708c60ce4189883286370a04176431986320c9c18d41d181e21594066416982d207421c3c1bd0a66079a09cc8830ede04e4427438182a2)))) (q (q (ReplayFast.packedGroup 6 0x56c0c38027000601140b7816d05e203dc0ea8011128a010433a801907ee066426c402788021cfc1a588230ec222044238027094a037202dc077006a09ac0ad822f0f8a035c29b82bf05860b14023805b003a251c20080f701d205b401c80b5038e124205ac187027602d2074c26b128e01dc200801d0a6e016c02382c505860afc01a80d7045e05440ad8187125203a4141803903fe124405a40e98462060413580f702ee11343f382f3091d02d61ae84990716047c2858507104e041c3eb81cb112901de05a8035029608c40c0826b047200740748077002212f407b40e98922216c06d83ed0fcd02d608e80b503c6059c16340b584d6254405a40cd86420fec3fb40b584d608e401a8491057a08c40c080b5108607ec42d40b5806a0af4118818102a21ed4176817302de065c39f81f50bd900d6074826b006a03dc2538235044610ac0a8827f07821f54384884904ae070c05a88eb085203bc3b18873033e1f1c012816d104a04d41c9805110f502d613f820b01c6123426081a8812718841808626809b04dc24c403582a209fc13583c103d6056c0668093008200d402181a10306230c2008235016a088c03c873f0696211c411886f0ec222041c5804c83530e740d440cd846a09fc13580cd11ba094c10441fd82a21d2445941a183420b8c1f581fc842f085c29a41339032108c099813f0e890aa602f855482d705ac19f82a9058e0cbc00388c685530c1c2c5429f904223c42264293867e109417f429181a620bc330865f02aa195a08dc11b0569041e1b58106851301641ec42218f5e0d22082c259018e088413b833d129a13142018289020a1494204840b01f2009c24285510fba0c6419b8371074214c415342878f1a214c05587be805f00bc15485688503224c14f889a8453128411a407586a60d1c03a849c83f708a40fd41d5893e075423f409f84ce027a066c15104fe14840664265857e0af439f416382c6241c148890e84bb0d54208859c845311dc35484870d79085e2758304828f051c15a41cd886e0dfa0a3c59b061104ae26b88170605046e2cd8304820b096414940cf85b20b743b5406b85ae1c8a030c925057e0bfa006c105001a046c006840702561a0c332825d0c46089c0e6400d8cca188c2fc822702561a0c00686710676033c342827700d60f240398061020a11143b682d705821da2030c14700c204ac341800d0ce20cec08286230cca033c113868504ee01ac1e48448828f1994095868304ba051c31140618cca04ac341825d0c4601840a3c407044e051c34281cd898a0cf433e4147883a041208dc41d0d09033e082859d0cae132423d841f0c7a1994095868304ba188c08d80d300390186006867102561a0c08285f90cca08fc318826b035614dc4928060801b19940958683001a1a1413b874b0a46229434087750cf9003633286230bf2089c039812b0d060974082841f0c7a09d4143852709fa03b407580c5019e1a0420f8909035a22dc3aa8233046a0b140de82810a7600341338351077e0b3c107412b820a04ac1398670825704141f786310bf2022c31186650d0208a43da83c906ca18f420f8685107219f2082c5f90c46199433f842d0c6209ac0398227117214a428884dd02561a0c0e686710d020c041d783bb0e76051c04283c9020a20ea095c12b0cca17e4311867f0d0a22e429384fd04ee089c039842d0c62040c21c412b885a18c413586650c46119413680fd0472093432b812b0c7a06cc132821688cb199431185f9044e01cc21686310cfe1a0c12e88b90a4a149c2c784fd0f7610e63388909018a03b2216c15b036a19fc31186810bf2247416287ce87b315f415a43bb87b20a3a1adc30107a61cea106c22904190ce6014895680db050c03642498492122213cc2590859046e13c811a805704dc015420f88ca083a179c85310ae10dc42a42e986ee122a0aac2e902aa118c19c82370aa6164c25a4291861a0d6a11dc2c705ee112a0fac75f096e1cb43bc41678fbe1ed413781f509520b14179816683db105c2fb4167803a23441dd81ed08721f0411d84c903ba0e9c3e982910366059c21343a78c3e18b441c862885e71ed422183b7054a088c4a942ad874e0e6c16341c5838a0bca0acc2ad06b605620eac2db03a9094606d80e280030c0c1bf8549000220aa10ec21d04a112de05680ab0e4112c613b841488ff127c3c982d70f29105619e847f0f710cae133841482fb089423f833d02f90c9613d821f0902115c3dc8581064a0caa234c3d50f110ef6093807f022506960d581a486970ef423486ba85df0d2c177446989620ef435984690d4100b601682d9015e1352253c26b128510ce14788ad02990d9e1f98366886309d430e43f788620fdc442843710fd0fde21883f7086a21f21fbc43308610f8e1fb82ab05e109461f182508943079c0de823284cb08cc132823487f3199c33583f90cdd11de2418476843b089c116821d0d8d127e436887705b21e5a1f1c22b07c5126e16d82d70f350a2613b8288841b0ebc10688b881ab062406a449990961f9418f8850891f034c32d448984a6000c0ef447d802611d2188c73106221d42011c135004511e619e857480d709743c2405d80d601741634465895a12bc0104189831219242318650831311940c444738e9e214c057878c877b0ef435a84650d3d) (q (ReplayFast.packedGroup 6 0x7420c806f041624140f0800d020a03b427d858f042a0a1c40f81d5009719dc07786628087106c2fb403f803a10bc119821d0522014a01bc45f006e08cc05b403781ee117c11a8244806712b41868906805b01fc0bc402b82d223c2014c35709360a02012c2d70f39008e44b879f05b22232005c7ff0046002c3fd402380460b5401282a10dda00ac39e8029057a1ff40168805072a06bc165890706e62284010820f08a62024403839106de13a447782a6805b013c01182d5004a0e3402d84e9015e14f43f4877f1176248427187e080570b14012c0230542230c0158801004a10bc21b843510061fa44028173005a0804202402d85ee0afc3d680ad0e7900ae016802b004900b615088c28057200421b8803085e10d440287e902e6088416a802b12561f8410b84e28057200421b8803085e10d440287e902e6088417386ed0fbe0fcc4838329040204840ac40259002008c16a80250e7a00a4095402580460b5440082bf00021ff2011c00b0ff6008c16282bf10021ff4012800105ae0b64401877f00661fa40b9834d01320b4c17d40258ffa0e242178437086a200c3f488051142207c43c87e10fca04dc01580590512048c2fd81eb090620241ce84930922238c02b84c701b9008e00587fb0e7a008c15e82b9056e2004012842f086e10d440187e9100a0bdc3d680ad0bee0b643bf8173044100961b4873d005a1dfc07887cb01921fa41b4802d0efe009405680730f5a0bdc4ac88050fc20e1401783b2804b0da4016877f0dda0ce418485fd1006153421f856b100a0e1407a83b3025e04f43f240238e7a002c3fe82c700461fa401287ad05fe02b422085fc804b008c02784ef0fca0e4c0a380af00e61dfc14480f103d608cc0644023885e1fa4011880300160af416287fb0ffa1cf416b836d005217dc1c180ad0fca13bc3d6402386e6002c15e82c5040a1fec450873d00961f941ff817302de1dfc01187e080170b0c39e82bb0ffa013c3ff82c11002002c16a8025015e1dfc05081cd1005009600582bb05860b0416a873d0ffa013c046400b85861cf402187cb004a0aec3fe804f058220041c487ff0dda14bc3f0814306d6014428787ad100a0bd419a803f006e1344036800b055e10bc21b815b061e0d64401403f8e7a02bc3bf8755007e066c14c8459125d010e3ff82bb0ffa0b044008043011e027401b408f8ffe023c04ec0af01e21dfa047c2d505761ff402782c1011b20041c4811b0ffd00de29782990fc20dec2688437100500460668133006e042c1cd843d013a10840948901025a001c008810b037a099c04681df053203c403c871f011d033609980370216112415e829305fe0be447483730106059c496400f801e231a046c1bd04ce151203ec00d0cda0554337404580fa101401b8045011a23040d783cd05821152046c07d008a243c01b808d019a0b0c22a40cd880a230c1e682c6808b01f402281ad07e206ca03ec0370572047c15d81af118603340b982b704ca06d40d68233046a062c13f8935095a063c03e80e6823f0aec15c8037118603342b641198576230a01bc119057a0afc01b811f037d00de08c80370199042e0858819027e05043ab411f8232065419f410b8216206208cc405013a243a085c9390e9d03763da826d07fd03561b5810a819b06bc41088c280f305fc0ae8078816f088c4a3820708020354445406188020d2c4454027819a009c48a8230804f107406682230232107c158859d0486037422181ad016e0fbc00e802700c207d41a280f681bb01dc066c4cf083e2454119821d019a037408e80db123204643f381ad02de0fbc0ab40dd922a0374115831681bb107420f8061122a08cc26780cd1232090c125811901ba09cc15281e3126d037645f845103c223dc078816f08e6037208ec82f0d11046613183b904ba087413183b904ba036c20f842f023208cc3f887ef05820b143f5873906da00a416b87e7054e11040d685350fe6056c1ed4119803a098c1dc825d083e041e069840f105e003431c827509ee1ed432f40538fd61df43f787ed00a61eaa082c1050456089c31441058cd608b430f40ab815202ac056872881df19ec0fc867881d317d42ff81f90bf1037600686010bea097c2ff40d78bea1e2c10a40cd85de2454471406b85b601aa008c01101c5030e2718505021902de05b81b281770a5c1e340b5878e023e11682270c2501e60ea862e80ef088c42e40698fb60384401405f90be0b643c8405b871a046a022c4050336243a020c4af095214b2001c15104d6000c02f8537008203dc48484a7011e016c13f81c304ae0cc4061804480b723ec1a382990559010602d823500be09ac29b801d00060544020827f024e080c26c808f00ee156c0d584cb05da088c2af85fd043617c40068603020a17d2020c05b00be09ac001815111f60d4c05d818d01e205ec02081fc80b709ac129824f00b5017e008800300be01a4092822f01c501de135815103a1016e11a815104ae01161118708806b198c1e986688007016c01a800304620942001c03504620604001805b00ee007401380f108e5009e20080db04360fec3fa40038006009c08c8027006a06ac00180db003a0604117805b04d603c40a88183011a01e41d283970abe0332013c03501b608bc02d80e2800700d40c0822f0356016c03b826b02a2) (ReplayFast.packedGroup 6 0x18e28d801280c30584009405f84fa004a02dc08700250166003893280af001c1fe4055847e004a029c08b002501461808012809f02cc009404d80e2004a025c073002501260038690808f001c3494045800e196a021c0070cd10106003864c807f001c31a403d800e06c201dc0070ce900e6003868e806f036c1f4800a802f011431440138bea17fc00380130bee005c2fe40218a42000a00bc021002d008e11584b0802f18042f680070bfa0c8c10640138bf6004c2fa80230c0617fc074822b073218042d081f309c220dc2f7401389560b2c21580e50026150400b8459018202f416888ff05f6242408084c708ba0462009c0e5006e17ec29d8012806f036c1e8853a801f003c2ff402f86e200ba019c163080900b60038092805702fc06c402982860352013c0070369009600381b2804717d413b8602801f003c335402191960a6a00dc23702f900660ed83d6802b036c005401387f6002a008c8fd05ca0ca2004c021015602a4057872e800f001c2108009126a243c16580a3014a025415d82b7003206bc019818a8013001c2108011035600240d181a48013001c00880a3014a004c003815103560fbc2108083000608cc0888247021e005422481dd0011004e003801103560f72008c0070036029405180110046004c1958223004a015400380a511f21084225844501e6065c0c781930e7e01841f3847d0fbd009600380a501460cac210820700c2112c2228193022a02dc39f40138046001c00d80a300220f3424a894b11ce00f4163802504460adc1e680070842112c22280f5032e063c0c9873f00c2004c1594025902a09240e287648047001c00d80a50146108400882350656091c13384950896111401e818f04520104213402181561dea00dc00708420bfc15d82bf05720bf4169801b065608d411181f503d9006e003842105fe0adc008844505720bf416980f101ea205404c882101b2006c15284e704521caa00dc00708420bfc15f823501c50046003842100220af417f4011800e059c05280a3058a10bc00d8011016a21ec3b182c1076e21c40108339110d006e0038167014a028c2108233046a09fc0de824704ce0cac01581e706ea139c2388449031e0f02008c011044608740de824704ce0cac01d811680230b142af876301e212540f480c8801f1a5411f8676801307042004007801e0fc4014802d000e006c011841d0012003c0148025004e1644480833f084a00fc008813100721c7c0ba8036807f0cfc4888131007200de03980370e6d009e00d80250fa6003c00d8023083a001c01480250a5e04c401380f112760d7c0ec803f00e600e201fc00d06221d62013c37704d603dc24b835e800f006c0148025000e1154016401b801e008c01480250882001c016826b0272006c11a816d03ae03da003c00f04d6008c20e80090052009419f812d058e001c150852f0a7e04c4016819d042208a4062800d0072012c185833700e607c2011c029005a009400480650046112c007844502de006a011c0290262009c0118039801a180430185f503f217fa011c029005a008c012891c806f1d4c18f875a8047003c15e82ff004609ac042808100c6026c00483b902a60b041d480290262009c012844302ca00b40788037007202c427984f509fa14a408280eb020e0f0413888b907f100e62fb82130ee20b5c3b44037888610bc039800b042601a407083390fad008e15e82ff0102018c004800f0772054c22782c1052600a4098802702b6009401b8443005a00e403985f70016008c18e831f01ae180a01cc42f00721dc43b4874d0ee60db407d838f03dd00e6392806b0e4e033c3b34037804a0b0428d8042801310641a380250eee002449b400f8052003c20c81ad006e029c1db8446806f003c20c82b7121d003e014800f008a00b6006862b0c52187c2188312801f06b40148025005a08d41338039001e112c22688db09ce0dec114823b01e21c7c021400f835a00b411a8267007208cc0148025058200842248413006e06b43e98705001e044a01bc86310ce217c16b8620805b06b40148025005a099c01b8039007e0084023885d0b0a02ea023c2c100f2146c1e340218e820dcc01082bd114100fe016844b089a236c273837b03ca1d74431886510be08ec07887c300be012201cc29f01ee0ba4245837d089900de008829f02d603dc1748842805b100411188590e9e0d2c039821a80530fbc014802d054a06b403b402d84e610641f7802c805309cc1f78029005b06b40b3844a8053104c20c80ff0469009649282bf080a0bfc20c802507de0a9406f8235016d0096492801d057e0bfc1548405004e009406f8029074e0b1409d816d10421132014c027124a0afc2028341003a0b1417f82fb0552009406f826b066608441198235037a03c4016816d03ee05c401c822904e2116c014804d06b900b611a8233037a084406f801d004e1134410802d045209c422d8145005318b420a8628804b24941a0801d057e0bfc15482fb0592101416182c5004e01bc01b80c511f2251c0798047039200fc10881d70072002c07684ff09ea13ec2c7855109fa034400682150616012c19b83150546106c07c843f035a056c0c181490052043428088cf000a022403d80b30a1a009201fc92506820afc17f82a90586101401b8947004e031401f81bd01e6))) (q (ReplayFast.packedGroup 5 0x74008803701b60d3c206800a8023000c0008097001e0f8c00e8909018a0034008807d10720d3c34c40118b3a027c1e283548013000c0248043003e0112000c00f003a002400580d30002009c03180f10ea9000606582d5058a0b0c15f8003004e22a4430884510c6217c4328589075e0002004c34104ce036c00982ab002203dc05c80088023099c0788011070d004e00a80cb11860174048802b002606bc00b805906c1005616082bd035e0954487400f8006003400a801b001e1ed43ef83c908b60064010802500521984011801c8053000c11587df08b611ac241801c804b000c33180430cde0cdc0288655043e120413d832508ae1ee40628581065a0b82010c7df08da1ed41bc826909520f940108073030900663da83c9002a003c00c8663008618ec337805108f2007200cc00300361f7c236845b0f6a005400781e304d212a4115828f0a4e136c25183a9005e00640ee83cf00520934012886310ba05ec40c83bd034e00b200cc7df08da1ed401e806b00e621741b1801900ce081a017c7df0f6a078c13484a9050a00a401e806910ba0f0c46640298fbe1ed40e4815b03ba074c412887110ba030c0b98416802b000c00d8269001e1f7c18d823908b611b42378029045611ac23d80148053000c3da866300861954028821f10f6218c01e81730032081a00dc003003608ac007826f005e191c020828f00a2148c452801d073200a4329402f8006006c115800f001a00bc019823d086500ce001846704b208ac14585250aa200741fa8023066e19ea017c003003608ac137831b047208c4012885c8037000c137800f0cc6010c3228051044a006c014c31b046221ea00dc003001a191423380c7001e198c19b866f003a006c1f0400f873e003a00bc2cb0a9612a4257834300ae06ba00ac1210991003e254890705961f7c3da8379065211d4036836701960adc187803308b1000e00b8003023a0052001c66b0072000c0de867700521a5400781030c6e0ec410c83de805319dc0018267007219ac254831b07be1a5c01486370a42190c029866b0a4622e43144003805e19ac01c86770c9e096401a869501fa0f7c34b828d0006148c3218053914a1e1c00e40358cd600e40818003076100be33586770c6e0154014869504e20c9c1ef402980720144335825b12620f5402985250a52144c27684f509ba057c03082df009e01bc21d80f90482053c1b48143070a0ed42b4802f1176141c1d188f30052118413c4013895e0b3419a40098012004a003c007006900b6016801280e7001c03a407186b6004a037c469002501b6003815880d7001c3d74069800e0baa032c0070701) (q (ReplayFast.packedGroup 3 0x8ac14785250a52163c27a88330cf2099c028800b018a03dc042804f009618aa005c00304560a3c29384fd00be18aa003c00300020034007866d0cc6010c00384630966165426e80710c3d0016001800d001e062400580030456001419b80110ca20a3c06385250aa224f400e401191ae000a000c003001e00040c482d5001a0044002c005009209840204005800608ac147820d0a4a149c28985190aa2163c27e84db1066128c2e1865107560eb40638295029a09640e780ed037206ec2718031009a14c429c80050742064408483cb00b500460078001001a002e3368645053a0072000c00300022424062800d001e) (ReplayFast.packedGroup 1 0x6003c0068001000a001c005804900760024133831300aa06f413b8065007e06dc023400b8006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13508 : (runProg 6 (evenMask 217) (s13508,get4 s13508 0) p13508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h96 h100 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80) u96 96)
  have u112 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u96 96)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u112 (R u103 (R u100 Z2061 100) 103) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u108 := (R (R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112) u128 128)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have good : Claims4 f s13508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7387 u64 64) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1400,Z2784,(R (R (R Z4782 u15 15) u72 72) u79 79)⟩,⟨⟨(R u65 Z233 65),Z7720,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1592 93),Z3006,(R (R (R (R Z5295 u15 15) u79 79) u106 106) u124 124)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2046,Z3488,(R Z6484 u24 24)⟩,⟨Z1145,(R u113 Z2557 113),Z3859,Z6948⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7517,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u12 Z1425 12),(R u103 Z2823 103),(R (R (R Z5199 u15 15) u79 79) u84 84)⟩,⟨(R (R Z325 u15 15) u39 39),Z1712,(R (R Z3077 u44 44) u64 64),(R (R Z5349 u84 84) u124 124)⟩,⟨Z960,(R Z2210 u44 44),Z3613,Z6720⟩,⟨Z1196,(R u113 Z2614 113),Z3886,(R Z7010 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7567 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1477 29),Z2873,(R (R Z5231 u15 15) u79 79)⟩,⟨(R u65 Z452 65),(R u108 (R u100 Z1858 100) 108),(R Z3233 u64 64),(R Z5595 u124 124)⟩,⟨Z1004,(R u49 Z2491 49),Z3649,Z6795⟩,⟨(R u93 Z1287 93),(R u113 Z2713 113),(R (R (R Z4243 u15 15) u79 79) u124 124),(R (R Z7110 u24 24) u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1507 29),Z2956,(R (R Z5257 u15 15) u79 79)⟩,⟨(R u12 Z567 12),Z1948,Z3339,Z6024⟩,⟨(R Z1119 u24 24),(R u113 Z2521 113),Z3767,Z6836⟩,⟨Z1355,Z2764,(R (R Z4652 u106 106) u107 107),(R (R Z7319 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7397 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1407,Z2789,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z251,(R (R Z7729 u64 64) u128 128),Z251,Z251⟩,(R (R Z1628 u24 24) u64 64),Z3038,(R (R (R (R Z5300 u15 15) u79 79) u107 107) u124 124)⟩,⟨Z906,(R (R (R Z2055 u36 36) u39 39) u48 48),Z3498,(R (R Z6532 u64 64) u128 128)⟩,⟨Z1167,(R u49 Z2578 49),Z3866,Z6955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7525,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1431,(R u103 Z2832 103),(R (R (R (R Z5205 u15 15) u79 79) u84 84) u124 124)⟩,⟨Z354,(R Z1736 u36 36),(R u109 (R u93 Z3141 93) 109),(R (R Z5360 u84 84) u124 124)⟩,⟨(R Z983 u84 84),(R u45 Z2299 45),Z3617,(R (R Z6730 u64 64) u128 128)⟩,⟨Z1200,Z2628,(R (R Z4198 u15 15) u79 79),Z7054⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7587 u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1488 93),(R (R Z2890 u104 104) u128 128),(R (R (R Z5240 u15 15) u79 79) u106 106)⟩,⟨(R u78 Z491 78),Z1871,(R (R Z3258 u111 111) u128 128),Z5956⟩,⟨Z1042,(R u113 Z2507 113),Z3690,Z6809⟩,⟨Z1307,Z2734,(R (R Z4248 u15 15) u79 79),(R (R (R Z7151 u64 64) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1533 93),Z2965,(R (R (R Z5264 u15 15) u79 79) u96 96)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z1969,Z3359,Z6152⟩,⟨Z1127,(R u49 Z2525 49),Z3794,(R (R Z6847 u64 64) u128 128)⟩,⟨Z1359,Z2772,(R Z4688 u107 107),(R (R (R Z7342 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7500 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1413,Z2815,(R Z4848 u72 72)⟩,⟨⟨(R u78 Z282 78),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u78 Z282 78),(R u78 Z282 78)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z3048 u107 107) u124 124),(R (R Z5308 u15 15) u79 79)⟩,⟨Z927,Z2156,Z3512,(R (R (R Z6628 u64 64) u104 104) u128 128)⟩,⟨Z1179,(R u49 Z2589 49),Z3875,(R (R (R Z6981 u24 24) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7533,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1462 u76 76) u96 96) u124 124),Z2841,(R (R (R Z5215 u15 15) u79 79) u106 106)⟩,⟨(R (R Z374 u16 16) u24 24),(R Z1763 u106 106),Z3158,(R Z5389 u84 84)⟩,⟨Z988,(R u109 Z2323 109),Z3632,(R Z6752 u24 24)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z2649 u36 36),(R (R (R Z4211 u15 15) u79 79) u96 96),Z7084⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7632 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1493 93),(R u113 Z2921 113),(R (R Z5245 u15 15) u79 79)⟩,⟨(R u12 Z516 12),(R u109 (R u103 Z1911 103) 109),Z3317,(R Z5984 u24 24)⟩,⟨(R u93 Z1070 93),(R u113 Z2511 113),Z3708,(R Z6819 u24 24)⟩,⟨Z1335,Z2746,(R Z4258 u84 84),Z7209⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z7696 u64 64) u128 128),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1553,(R (R Z2993 u106 106) u124 124),(R (R (R Z5278 u15 15) u79 79) u106 106)⟩,⟨(R u80 (R u78 Z708 78) 80),(R (R Z1976 u104 104) u110 110),Z3385,(R Z6404 u24 24)⟩,⟨Z1135,(R u49 Z2532 49),Z3813,(R (R Z6877 u64 64) u128 128)⟩,⟨Z1384,Z2776,(R (R (R Z4771 u15 15) u72 72) u79 79),Z7348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u12 Z1419 12),(R u103 Z2819 103),(R (R Z4901 u72 72) u124 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z7786 u64 64) u128 128),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u113 (R u65 Z1695 65) 113),Z3054,(R (R Z5312 u15 15) u79 79)⟩,⟨(R Z933 u84 84),(R Z2160 u44 44),Z3564,Z6680⟩,⟨Z1183,(R u113 Z2604 113),Z3880,(R (R Z6991 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1469 29),(R (R Z2864 u24 24) u64 64),(R (R Z5223 u15 15) u79 79)⟩,⟨(R u65 Z434 65),(R u103 (R u100 Z1798 100) 103),(R (R Z3205 u110 110) u128 128),(R (R Z5407 u84 84) u107 107)⟩,⟨Z997,(R u45 Z2335 45),Z3641,Z6768⟩,⟨(R u29 Z1260 29),(R u100 Z2666 100),(R (R (R Z4230 u15 15) u79 79) u107 107),Z7091⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7640 u24 24),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1501 29),(R u113 Z2934 113),(R (R (R Z5252 u15 15) u79 79) u107 107)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1937,Z3328,Z6008⟩,⟨Z1091,(R u113 Z2515 113),Z3724,(R Z6826 u24 24)⟩,⟨Z1348,Z2755,(R Z4502 u124 124),(R (R (R Z7271 u64 64) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7708 u104 104),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1564 29),(R (R Z2998 u106 106) u124 124),(R (R Z5283 u15 15) u79 79)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R u103 Z2024 103) u104 104) u111 111),Z3422,(R Z6456 u24 24)⟩,⟨Z1141,(R u113 Z2553 113),Z3830,Z6890⟩,⟨Z1391,Z2780,(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),(R (R Z7352 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7391 u64 64) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1401,Z2785,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨(R Z244 u77 77),(R (R Z7722 u64 64) u128 128),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1594 93),Z3009,(R (R (R Z5296 u15 15) u79 79) u106 106)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z2051 u36 36) u39 39) u48 48),Z3489,(R Z6488 u24 24)⟩,⟨Z1146,(R u113 Z2558 113),Z3860,Z6950⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7519,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u12 Z1427 12),(R u103 Z2827 103),(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106)⟩,⟨(R u103 Z342 103),Z1730,(R (R Z3078 u44 44) u64 64),(R Z5350 u84 84)⟩,⟨Z962,(R Z2213 u44 44),Z3614,Z6721⟩,⟨Z1197,(R u113 Z2615 113),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R (R Z7015 u64 64) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7572 u24 24),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1484 93),Z2879,(R (R (R Z5232 u15 15) u79 79) u124 124)⟩,⟨(R Z455 u77 77),(R u108 (R u100 Z1859 100) 108),(R Z3234 u64 64),(R (R Z5605 u96 96) u124 124)⟩,⟨Z1005,(R u49 Z2499 49),Z3651,(R (R Z6805 u64 64) u128 128)⟩,⟨(R u93 Z1292 93),(R u113 Z2714 113),(R (R Z4245 u15 15) u79 79),(R (R (R Z7117 u24 24) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1509 29),Z2958,(R (R (R Z5259 u15 15) u79 79) u96 96)⟩,⟨(R u12 Z568 12),Z1950,Z3351,(R (R Z6028 u64 64) u128 128)⟩,⟨(R Z1121 u24 24),Z2522,Z3769,(R (R Z6838 u64 64) u128 128)⟩,⟨Z1356,Z2768,(R (R Z4664 u106 106) u124 124),Z7323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7489 u24 24),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1410,Z2792,(R (R Z4835 u72 72) u124 124)⟩,⟨⟨Z263,(R (R Z7731 u64 64) u128 128),Z263,Z263⟩,(R (R Z1629 u16 16) u64 64),Z3043,(R (R (R Z5301 u15 15) u79 79) u107 107)⟩,⟨Z907,(R u45 Z2084 45),Z3500,Z6552⟩,⟨(R Z1172 u24 24),(R u49 Z2579 49),Z3868,(R (R Z6958 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7526,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u12 Z1432 12),(R u103 Z2833 103),(R (R (R Z5206 u15 15) u79 79) u84 84)⟩,⟨Z357,(R u100 Z1750 100),(R u109 (R u93 Z3147 93) 109),(R Z5362 u84 84)⟩,⟨(R Z984 u84 84),(R u45 Z2302 45),Z3618,(R Z6736 u24 24)⟩,⟨Z1231,Z2633,(R (R Z4206 u15 15) u79 79),Z7057⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7604 u64 64) u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1489 93),(R (R Z2891 u104 104) u128 128),(R (R (R Z5241 u15 15) u79 79) u107 107)⟩,⟨(R u78 Z502 78),(R u109 (R u103 Z1899 103) 109),(R Z3259 u128 128),Z5960⟩,⟨(R u29 Z1044 29),(R u113 Z2508 113),Z3691,Z6812⟩,⟨Z1327,Z2738,(R (R Z4250 u15 15) u79 79),(R (R Z7187 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7689 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 (R u78 Z1534 78) 93),Z2968,(R (R (R (R Z5265 u15 15) u79 79) u96 96) u124 124)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z1971 u104 104) u110 110),Z3365,Z6216⟩,⟨Z1131,(R u49 Z2526 49),Z3799,(R Z6858 u104 104)⟩,⟨Z1360,Z2773,Z4732,Z7343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7501 u24 24),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1414,(R u103 Z2816 103),(R (R (R Z4856 u72 72) u96 96) u124 124)⟩,⟨⟨(R u78 Z290 78),Z7754,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3049 u107 107) u124 124),(R (R Z5309 u15 15) u79 79)⟩,⟨(R Z930 u84 84),(R Z2157 u44 44),Z3528,Z6656⟩,⟨Z1180,(R u49 Z2591 49),Z3876,Z6982⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7534,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),Z2843,(R (R (R Z5216 u15 15) u79 79) u107 107)⟩,⟨(R (R Z379 u16 16) u24 24),Z1765,(R Z3179 u64 64),(R (R (R Z5400 u84 84) u106 106) u124 124)⟩,⟨Z991,(R u109 Z2325 109),Z3633,(R (R Z6763 u64 64) u128 128)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z2651 u36 36),(R (R Z4218 u15 15) u79 79),Z7085⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7635 u24 24) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1495 93),(R u113 Z2927 113),(R (R Z5246 u15 15) u79 79)⟩,⟨(R u12 Z522 12),(R u109 (R u103 Z1912 103) 109),Z3318,Z5988⟩,⟨(R u93 Z1077 93),(R u113 Z2512 113),Z3710,(R Z6820 u24 24)⟩,⟨Z1337,Z2748,(R Z4277 u84 84),(R (R (R Z7237 u24 24) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z7704 u64 64) u128 128),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u29 Z1554 29),(R (R Z2995 u106 106) u124 124),(R (R (R Z5279 u15 15) u79 79) u107 107)⟩,⟨(R u80 (R u78 Z709 78) 80),(R u103 Z2016 103),Z3394,Z6432⟩,⟨Z1137,(R u113 Z2549 113),Z3821,(R (R Z6880 u64 64) u128 128)⟩,⟨Z1385,Z2777,(R (R (R Z4772 u15 15) u72 72) u79 79),Z7349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7512,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1420,Z2820,(R (R Z4902 u72 72) u124 124)⟩,⟨⟨Z300,(R Z7803 u104 104),Z300,Z300⟩,(R u113 (R u65 Z1701 65) 113),Z3061,(R Z5318 u84 84)⟩,⟨Z941,(R Z2162 u44 44),Z3566,(R (R Z6708 u64 64) u128 128)⟩,⟨Z1184,(R u113 Z2605 113),Z3881,Z6995⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7552,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1470 29),(R (R Z2866 u24 24) u64 64),(R (R (R Z5224 u15 15) u79 79) u96 96)⟩,⟨(R u65 Z440 65),(R u108 (R u100 Z1846 100) 108),(R (R Z3207 u110 110) u128 128),(R (R Z5415 u84 84) u124 124)⟩,⟨Z998,(R u45 Z2337 45),Z3642,Z6770⟩,⟨(R u29 Z1261 29),(R (R Z2676 u84 84) u124 124),(R (R (R Z4231 u15 15) u79 79) u107 107),Z7093⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7641 u24 24),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1502 29),Z2946,(R (R Z5254 u15 15) u79 79)⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1940,Z3333,Z6012⟩,⟨Z1095,(R u113 Z2517 113),Z3756,(R Z6827 u24 24)⟩,⟨Z1349,Z2757,(R Z4518 u96 96),(R (R Z7286 u64 64) u128 128)⟩⟩,⟨⟨⟨Z218,(R (R (R Z7711 u64 64) u104 104) u128 128),Z218,Z218⟩,(R u29 Z1566 29),Z2999,(R (R Z5284 u15 15) u79 79)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R u103 Z2025 103) u104 104) u111 111),Z3433,(R Z6472 u24 24)⟩,⟨Z1142,(R u113 Z2554 113),Z3843,(R (R Z6900 u64 64) u128 128)⟩,⟨Z1393,Z2781,(R (R (R (R Z4778 u15 15) u72 72) u79 79) u107 107),(R (R Z7361 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7394 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1404,Z2786,(R (R (R Z4788 u72 72) u84 84) u96 96)⟩,⟨⟨Z247,Z7723,Z247,Z247⟩,(R (R Z1604 u79 79) u96 96),Z3011,(R (R (R Z5297 u15 15) u79 79) u106 106)⟩,⟨Z883,(R (R (R Z2052 u36 36) u39 39) u48 48),Z3495,(R (R (R Z6492 u24 24) u64 64) u128 128)⟩,⟨Z1147,(R u49 Z2576 49),Z3861,Z6953⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7521 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u12 Z1429 12),(R u103 Z2829 103),(R (R (R (R Z5202 u15 15) u79 79) u84 84) u107 107)⟩,⟨(R u103 Z345 103),(R Z1733 u36 36),(R u45 (R u29 Z3115 29) 45),(R (R Z5352 u84 84) u96 96)⟩,⟨Z979,(R u45 Z2297 45),Z3615,(R Z6723 u104 104)⟩,⟨Z1198,(R u113 Z2616 113),(R (R (R Z4190 u15 15) u79 79) u84 84),Z7022⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1485 93),(R (R Z2887 u104 104) u128 128),(R (R (R Z5236 u15 15) u79 79) u96 96)⟩,⟨Z459,(R u108 (R u100 Z1864 100) 108),(R Z3235 u64 64),(R (R Z5640 u107 107) u124 124)⟩,⟨Z1009,(R u49 Z2505 49),Z3672,(R Z6806 u24 24)⟩,⟨(R u93 Z1293 93),(R u113 Z2720 113),(R (R Z4246 u15 15) u79 79),(R Z7120 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1531 93),Z2959,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106)⟩,⟨(R u12 Z573 12),Z1957,Z3352,(R Z6056 u24 24)⟩,⟨Z1124,(R u49 Z2523 49),Z3774,(R Z6840 u104 104)⟩,⟨Z1357,Z2769,(R Z4672 u106 106),(R (R Z7331 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7490,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1411,Z2796,(R Z4836 u72 72)⟩,⟨⟨(R Z269 u14 14),(R (R Z7740 u64 64) u128 128),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z3046 u107 107) u124 124),(R (R (R Z5302 u15 15) u79 79) u107 107)⟩,⟨Z908,(R u109 Z2128 109),Z3505,(R (R Z6568 u64 64) u128 128)⟩,⟨Z1175,(R u49 Z2587 49),Z3873,(R Z6971 u24 24)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7527,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u12 Z1433 12),Z2835,(R (R (R Z5207 u15 15) u79 79) u84 84)⟩,⟨Z360,(R u100 Z1751 100),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5370 u84 84) u96 96) u124 124)⟩,⟨(R Z985 u84 84),(R u45 Z2303 45),Z3619,Z6737⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z2639,(R (R Z4207 u15 15) u79 79),(R (R Z7067 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1490 93),(R (R Z2892 u104 104) u128 128),(R (R Z5243 u15 15) u79 79)⟩,⟨(R (R Z509 u76 76) u106 106),(R u109 Z1905 109),(R (R Z3260 u111 111) u128 128),Z5964⟩,⟨(R u29 Z1050 29),(R u113 Z2509 113),Z3694,(R (R Z6817 u64 64) u128 128)⟩,⟨Z1330,Z2742,(R (R Z4251 u15 15) u79 79),Z7204⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7692,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1535 93),Z2979,(R (R (R Z5266 u15 15) u79 79) u96 96)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z1972 u104 104) u110 110),Z3373,(R (R Z6292 u64 64) u128 128)⟩,⟨Z1133,(R u49 Z2528 49),Z3800,(R (R (R Z6862 u64 64) u104 104) u128 128)⟩,⟨Z1368,Z2774,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z7344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7503 u24 24),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u12 Z1416 12),Z2817,(R (R (R Z4886 u72 72) u106 106) u124 124)⟩,⟨⟨(R u78 Z291 78),(R (R Z7767 u64 64) u128 128),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3050 u107 107) u124 124),(R (R (R Z5310 u15 15) u79 79) u124 124)⟩,⟨(R Z931 u84 84),(R Z2158 u44 44),Z3531,(R (R Z6672 u64 64) u128 128)⟩,⟨Z1181,(R u113 Z2602 113),Z3877,(R Z6984 u104 104)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7535,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),Z2846,(R (R Z5218 u15 15) u79 79)⟩,⟨Z406,(R (R Z1788 u36 36) u39 39),(R Z3181 u64 64),(R (R Z5401 u84 84) u106 106)⟩,⟨Z992,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3635,Z6766⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z2652 u36 36),(R (R Z4220 u15 15) u79 79),Z7086⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7637 u24 24),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1497 93),(R u113 Z2928 113),(R (R (R Z5247 u15 15) u79 79) u96 96)⟩,⟨(R Z538 u15 15),Z1924,Z3319,Z5992⟩,⟨(R u93 Z1082 93),(R u113 Z2513 113),Z3713,(R (R Z6821 u24 24) u104 104)⟩,⟨Z1344,Z2750,Z4322,(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7706 u104 104),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u29 Z1555 29),(R (R Z2996 u106 106) u124 124),(R (R Z5281 u15 15) u79 79)⟩,⟨(R u80 (R u78 Z711 78) 80),(R u103 Z2019 103),Z3395,(R (R Z6448 u64 64) u128 128)⟩,⟨Z1138,(R u113 Z2550 113),Z3826,Z6887⟩,⟨Z1388,Z2778,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),Z7350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7513,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u12 Z1421 12),(R u103 Z2821 103),(R (R (R Z5194 u15 15) u79 79) u84 84)⟩,⟨⟨Z303,(R (R Z7842 u64 64) u128 128),Z303,Z303⟩,(R u113 (R u65 Z1704 65) 113),Z3067,(R (R Z5341 u84 84) u96 96)⟩,⟨Z958,Z2207,Z3575,(R (R Z6712 u64 64) u128 128)⟩,⟨Z1193,(R u113 Z2612 113),Z3883,Z7004⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7556 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1473 29),Z2867,(R (R (R Z5228 u15 15) u79 79) u106 106)⟩,⟨(R u65 Z441 65),(R u108 (R u100 Z1852 100) 108),(R (R Z3208 u110 110) u128 128),(R (R Z5416 u84 84) u124 124)⟩,⟨Z999,(R u45 Z2394 45),Z3644,(R (R Z6778 u64 64) u128 128)⟩,⟨(R u93 Z1281 93),(R u49 Z2682 49),(R (R Z4238 u15 15) u79 79),(R (R Z7094 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1504 29),Z2947,(R (R (R Z5255 u15 15) u79 79) u124 124)⟩,⟨(R (R Z562 u76 76) u107 107),Z1943,Z3335,Z6016⟩,⟨Z1114,(R u113 Z2518 113),Z3763,(R (R (R Z6828 u24 24) u64 64) u128 128)⟩,⟨Z1353,Z2762,(R Z4538 u96 96),Z7311⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7718,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1568 29),Z3000,(R (R (R (R Z5292 u15 15) u79 79) u106 106) u107 107)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R u103 Z2027 103) u104 104) u111 111),Z3434,(R Z6476 u24 24)⟩,⟨Z1143,(R u113 Z2555 113),Z3854,Z6921⟩,⟨Z1394,Z2782,(R (R (R Z4780 u15 15) u72 72) u79 79),(R (R Z7369 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7396 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1406,Z2787,(R (R (R Z4796 u72 72) u84 84) u124 124)⟩,⟨⟨Z250,(R (R Z7726 u64 64) u128 128),Z250,Z250⟩,(R (R Z1627 u16 16) u24 24),Z3018,(R (R (R Z5299 u15 15) u79 79) u107 107)⟩,⟨Z905,(R (R Z2053 u36 36) u39 39),Z3496,Z6516⟩,⟨Z1148,(R u49 Z2577 49),Z3864,Z6954⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7522,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u12 Z1430 12),(R u103 Z2830 103),(R (R (R Z5204 u15 15) u79 79) u84 84)⟩,⟨(R (R Z347 u72 72) u79 79),(R Z1735 u36 36),(R u45 (R u29 Z3121 29) 45),(R (R Z5357 u84 84) u107 107)⟩,⟨Z980,(R u45 Z2298 45),Z3616,Z6726⟩,⟨Z1199,(R u113 Z2617 113),(R (R Z4194 u15 15) u79 79),(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨⟨Z88,Z7585,Z88,Z88⟩,(R u93 Z1486 93),(R Z2889 u104 104),(R (R Z5238 u15 15) u79 79)⟩,⟨(R u12 Z475 12),(R (R u100 Z1867 100) u104 104),Z3255,(R (R Z5660 u96 96) u124 124)⟩,⟨(R Z1015 u24 24),(R u113 Z2506 113),Z3689,Z6807⟩,⟨Z1304,Z2731,(R (R Z4247 u15 15) u79 79),(R (R Z7127 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 (R u78 Z1532 78) 93),Z2962,(R (R (R (R Z5262 u15 15) u79 79) u96 96) u107 107)⟩,⟨(R u12 Z579 12),Z1960,Z3357,Z6084⟩,⟨Z1125,(R u49 Z2524 49),Z3793,Z6843⟩,⟨Z1358,Z2771,(R (R Z4684 u107 107) u124 124),(R Z7332 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7492,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1412,(R Z2810 u39 39),(R (R Z4846 u72 72) u124 124)⟩,⟨⟨(R u78 Z281 78),(R Z7742 u104 104),(R u78 Z281 78),(R u78 Z281 78)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z3047 u124 124),(R (R (R Z5307 u15 15) u79 79) u124 124)⟩,⟨Z926,(R (R Z2133 u106 106) u107 107),Z3506,(R (R Z6600 u64 64) u128 128)⟩,⟨Z1177,(R u49 Z2588 49),Z3874,(R (R Z6974 u24 24) u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7530 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1460 u76 76) u84 84) u96 96),Z2840,(R (R Z5213 u15 15) u79 79)⟩,⟨Z366,(R u100 Z1754 100),(R u109 (R u93 Z3151 93) 109),(R Z5386 u84 84)⟩,⟨(R Z986 u84 84),(R u109 Z2322 109),Z3620,(R (R Z6747 u64 64) u128 128)⟩,⟨(R (R Z1250 u72 72) u84 84),Z2646,(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z7083 u24 24)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7622 u64 64) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1492 93),Z2893,(R (R (R Z5244 u15 15) u79 79) u124 124)⟩,⟨Z512,(R u109 Z1906 109),(R (R Z3261 u111 111) u128 128),Z5980⟩,⟨(R u29 Z1051 29),(R u113 Z2510 113),Z3707,(R Z6818 u24 24)⟩,⟨Z1333,Z2743,(R Z4253 u84 84),Z7206⟩⟩,⟨⟨⟨Z141,Z7694,Z141,Z141⟩,(R u93 (R u78 Z1536 78) 93),Z2990,(R (R (R Z5267 u15 15) u79 79) u96 96)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z1974 u104 104) u110 110),Z3382,(R (R Z6400 u64 64) u128 128)⟩,⟨Z1134,(R u49 Z2530 49),Z3811,(R (R Z6873 u64 64) u128 128)⟩,⟨Z1383,Z2775,(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z7345 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7506 u24 24),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1418,Z2818,(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R u78 Z293 78),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3051 u107 107),(R (R (R Z5311 u15 15) u79 79) u124 124)⟩,⟨(R Z932 u84 84),(R Z2159 u44 44),Z3536,Z6676⟩,⟨Z1182,(R u113 Z2603 113),Z3879,Z6987⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7538 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1468 29),Z2852,(R (R (R Z5219 u15 15) u79 79) u124 124)⟩,⟨(R u1 Z408 1),(R u103 (R u100 Z1797 100) 103),(R Z3182 u64 64),(R (R (R Z5405 u84 84) u107 107) u124 124)⟩,⟨Z993,(R u45 Z2334 45),Z3639,(R Z6767 u24 24)⟩,⟨(R u29 Z1255 29),(R u100 Z2660 100),(R (R (R Z4227 u15 15) u79 79) u106 106),Z7089⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7638 u24 24),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 (R Z1499 u77 77) 93),(R u113 Z2933 113),(R (R (R Z5251 u15 15) u79 79) u106 106)⟩,⟨(R (R Z559 u76 76) u79 79),Z1936,Z3320,Z5996⟩,⟨(R u93 Z1083 93),(R u113 Z2514 113),Z3722,(R Z6823 u24 24)⟩,⟨Z1347,Z2754,Z4478,(R (R Z7256 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z7707 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u29 Z1557 29),(R Z2997 u106 106),(R (R (R Z5282 u15 15) u79 79) u124 124)⟩,⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R u103 Z2022 103),Z3397,(R Z6452 u24 24)⟩,⟨Z1140,(R u113 Z2552 113),Z3829,(R Z6889 u24 24)⟩,⟨Z1390,Z2779,(R (R (R Z4775 u15 15) u72 72) u79 79),Z7351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7516,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u12 Z1423 12),Z2822,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96)⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z7848 u64 64) u128 128),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z3075 u44 44) u64 64),(R (R Z5345 u84 84) u106 106)⟩,⟨Z959,Z2209,Z3579,(R Z6719 u24 24)⟩,⟨Z1195,(R u113 Z2613 113),Z3885,(R (R Z7008 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7560 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1474 29),Z2870,(R (R (R Z5229 u15 15) u79 79) u107 107)⟩,⟨(R u65 Z447 65),(R u108 (R u100 Z1853 100) 108),(R Z3209 u110 110),(R Z5587 u96 96)⟩,⟨Z1003,(R u49 Z2490 49),Z3645,Z6793⟩,⟨(R u93 Z1286 93),(R u113 Z2708 113),(R (R (R Z4242 u15 15) u79 79) u124 124),(R Z7107 u24 24)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1505 29),Z2952,(R (R Z5256 u15 15) u79 79)⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1947,Z3337,Z6020⟩,⟨(R Z1118 u24 24),(R u113 Z2519 113),Z3765,(R Z6831 u104 104)⟩,⟨Z1354,Z2763,(R Z4546 u96 96),Z7314⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7719,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1590 93),Z3005,(R (R (R Z5294 u15 15) u79 79) u106 106)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R u103 Z2028 103) u104 104) u111 111),Z3436,(R Z6480 u24 24)⟩,⟨Z1144,(R u113 Z2556 113),Z3858,(R (R Z6931 u64 64) u128 128)⟩,⟨Z1395,Z2783,(R (R (R (R Z4781 u15 15) u72 72) u79 79) u124 124),(R (R (R Z7376 u64 64) u104 104) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13508 ok13508)
